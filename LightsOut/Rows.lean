import LightsOut.Neighbours

/-!
# Lights Out: rows encoded as integers

A row of the `n × n` grid is an integer whose bits `1, …, n` are the cells; bits `0` and `n + 1`
stay zero. If two consecutive rows `p`, `q` of a configuration are known and `A + 1` sends it to
zero on row `q`, the next row is `bm n q ^^^ p`. The Lean kernel can run this computation over
thousands of rows.
-/

namespace LightsOut

open Matrix

/-- A bit seen in `ZMod 2`. -/
def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

lemma toZ_xor (a b : Bool) : toZ (a ^^ b) = toZ a + toZ b := by
  cases a <;> cases b <;> decide

/-- The bits `1, …, n`. -/
def rowMask (n : ℕ) : ℕ := (2 ^ n - 1) <<< 1

/-- Cellwise sum of a row and of its left and right shifts. -/
def bm (n s : ℕ) : ℕ := (s ^^^ (s <<< 1) ^^^ (s >>> 1)) &&& rowMask n

/-- Only the bits `1, …, n` of `s` may be one. -/
def IsRow (n s : ℕ) : Prop := ∀ b, s.testBit b = true → 0 < b ∧ b ≤ n

lemma testBit_rowMask (n b : ℕ) : (rowMask n).testBit b = true ↔ 0 < b ∧ b ≤ n := by
  simp only [rowMask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

lemma isRow_zero (n : ℕ) : IsRow n 0 := by
  intro b h
  simp at h

lemma isRow_xor {n s t : ℕ} (hs : IsRow n s) (ht : IsRow n t) : IsRow n (s ^^^ t) := by
  intro b h
  rw [Nat.testBit_xor] at h
  cases hsb : s.testBit b
  · rw [hsb, Bool.false_xor] at h
    exact ht b h
  · exact hs b hsb

lemma isRow_of_and {n v : ℕ} (h : v &&& rowMask n = v) : IsRow n v := by
  intro b hb
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hb
  exact (testBit_rowMask n b).mp hb.2

lemma isRow_bm (n s : ℕ) : IsRow n (bm n s) := by
  intro b hb
  rw [bm, Nat.testBit_and, Bool.and_eq_true] at hb
  exact (testBit_rowMask n b).mp hb.2

lemma isRow_two_pow {n j : ℕ} (hj : j < n) : IsRow n (2 ^ (j + 1)) := by
  intro b hb
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
  omega

lemma testBit_bm {n b : ℕ} (s : ℕ) (h0 : 0 < b) (hn : b ≤ n) :
    (bm n s).testBit b = (s.testBit b ^^ s.testBit (b - 1) ^^ s.testBit (b + 1)) := by
  have hm : (rowMask n).testBit b = true := (testBit_rowMask n b).mpr ⟨h0, hn⟩
  rw [bm, Nat.testBit_and, hm, Bool.and_true, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, add_comm 1 b]
  simp [show 1 ≤ b by omega]

/-- The successive rows, starting from two consecutive rows `p`, `q`. -/
def rowSeq (n p q : ℕ) : ℕ → ℕ
  | 0 => p
  | 1 => q
  | a + 2 => bm n (rowSeq n p q (a + 1)) ^^^ rowSeq n p q a

lemma rowSeq_succ_succ (n p q a : ℕ) :
    rowSeq n p q (a + 2) = bm n (rowSeq n p q (a + 1)) ^^^ rowSeq n p q a := rfl

lemma rowSeq_shift (n p q : ℕ) : ∀ a, rowSeq n p q (a + 1) = rowSeq n q (bm n q ^^^ p) a := by
  intro a
  induction a using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more a ih1 ih2 => rw [rowSeq_succ_succ, ih2, ih1, ← rowSeq_succ_succ]

lemma isRow_rowSeq {n p q : ℕ} (hp : IsRow n p) (hq : IsRow n q) :
    ∀ a, IsRow n (rowSeq n p q a) := by
  intro a
  induction a using Nat.twoStepInduction with
  | zero => exact hp
  | one => exact hq
  | more a ih1 _ => exact isRow_xor (isRow_bm n _) ih1

/-- Forces the Lean kernel to evaluate `x` before going on. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | y + 1 => k (y + 1)

lemma force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by
  cases x <;> rfl

/-- `run n k p q`: the row reached `k` steps after `q`, starting from the rows `p`, `q`.
Same value as `rowSeq n p q (k + 1)`, in a form the kernel evaluates fast. -/
def run (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, cur => cur
  | k + 1, prev, cur => force (bm n cur ^^^ prev) fun nxt => run n k cur nxt

lemma run_eq (n : ℕ) : ∀ k p q, run n k p q = rowSeq n p q (k + 1) := by
  intro k
  induction k with
  | zero => intro p q; rfl
  | succ k ih =>
    intro p q
    rw [run, force_eq, ih, rowSeq_shift n p q (k + 1)]

/-- The configuration whose row `a` is the integer `S a`. -/
def config (S : ℕ → ℕ) : ℕ → ℕ → ZMod 2 := fun a b => toZ ((S a).testBit b)

lemma zeroBorder_config {n : ℕ} {S : ℕ → ℕ} (h0 : S 0 = 0) (hn : S (n + 1) = 0)
    (hS : ∀ a, IsRow n (S a)) : ZeroBorder n (config S) := by
  have hout : ∀ a b, ¬(0 < b ∧ b ≤ n) → config S a b = 0 := by
    intro a b hb
    cases h : (S a).testBit b
    · simp [config, h, toZ]
    · exact absurd (hS a b h) hb
  refine ⟨fun b => ?_, fun b => ?_, fun a => hout a 0 (by omega),
    fun a => hout a (n + 1) (by omega)⟩
  · simp [config, h0, toZ]
  · simp [config, hn, toZ]

/-- What `A + 1` does to a configuration given by its rows. -/
theorem toggle_config {n : ℕ} {S : ℕ → ℕ} (h0 : S 0 = 0) (hn : S (n + 1) = 0)
    (hS : ∀ a, IsRow n (S a)) (i j : Fin n) :
    (toggle n *ᵥ toGrid n (config S)) (i, j)
      = toZ ((bm n (S (i + 1)) ^^^ S i ^^^ S (i + 2)).testBit (j + 1)) := by
  have hj := j.isLt
  rw [toggle_mulVec_toGrid (zeroBorder_config h0 hn hS), Nat.testBit_xor, Nat.testBit_xor,
    testBit_bm _ (by omega : 0 < (j : ℕ) + 1) (by omega), toZ_xor, toZ_xor, toZ_xor, toZ_xor]
  simp only [config, Nat.add_sub_cancel, add_assoc, Nat.reduceAdd]
  ring

end LightsOut

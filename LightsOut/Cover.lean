import LightsOut.Solvable

/-!
# Lights Out: no single lit cell is solvable, a computable criterion

To show `A1 n = 0`, it is enough to have vectors in the kernel of `A + 1` whose supports cover
the whole grid (`not_solvable_of_kernel`). We propagate `m` kernel vectors at once: one row of
each is packed into a single integer, vector `t` using the bits
`t * (n + 2), …, t * (n + 2) + n + 1`. Since bits `0` and `n + 1` of each block stay zero
(mask `M`), one-bit shifts never spill from one block into the next.
-/

namespace LightsOut

open Matrix

/-- Like `bm`, with an arbitrary mask. -/
def bmG (M s : ℕ) : ℕ := (s ^^^ (s <<< 1) ^^^ (s >>> 1)) &&& M

/-- The successive rows, starting from the zero row and the row `q`. -/
def rowSeqG (M q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => q
  | a + 2 => bmG M (rowSeqG M q (a + 1)) ^^^ rowSeqG M q a

/-- The bitwise "or" of the first `m` blocks of width `w` of `x`. -/
def foldBlocks (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x => force (x >>> w) fun y => x ||| foldBlocks w t y

lemma testBit_foldBlocks (w b : ℕ) : ∀ m x,
    (foldBlocks w m x).testBit b = true ↔ ∃ t < m, x.testBit (t * w + b) = true := by
  intro m
  induction m with
  | zero => intro x; simp [foldBlocks]
  | succ m ih =>
    intro x
    rw [foldBlocks, force_eq, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · refine ⟨t + 1, by omega, ?_⟩
        rw [Nat.testBit_shiftRight] at h
        rwa [show (t + 1) * w + b = w + (t * w + b) by ring]
    · rintro ⟨t, ht, h⟩
      rcases t with _ | t
      · exact Or.inl (by simpa using h)
      · refine Or.inr ⟨t, by omega, ?_⟩
        rw [Nat.testBit_shiftRight]
        rwa [show (t + 1) * w + b = w + (t * w + b) by ring] at h

/-- `covers n M m k prev cur`: on the `k` rows starting at `cur`, every cell is lit in one of
the `m` blocks, and the next row is zero. -/
def covers (n M m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, cur => cur == 0
  | k + 1, prev, cur =>
    (foldBlocks (n + 2) m cur &&& rowMask n == rowMask n) &&
      force (bmG M cur ^^^ prev) fun nxt => covers n M m k cur nxt

lemma covers_spec (n M m q : ℕ) : ∀ k a,
    covers n M m k (rowSeqG M q a) (rowSeqG M q (a + 1)) = true →
      (∀ c < k, foldBlocks (n + 2) m (rowSeqG M q (a + 1 + c)) &&& rowMask n = rowMask n) ∧
        rowSeqG M q (a + 1 + k) = 0 := by
  intro k
  induction k with
  | zero =>
    intro a h
    exact ⟨fun c hc => absurd hc (Nat.not_lt_zero c), by simpa [covers] using h⟩
  | succ k ih =>
    intro a h
    rw [covers, force_eq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h0, h1⟩ := h
    obtain ⟨hc, hlast⟩ := ih (a + 1) h1
    refine ⟨fun c hck => ?_, by rw [← hlast]; congr 1; omega⟩
    rcases c with _ | c
    · exact h0
    · have := hc c (by omega)
      rwa [show a + 1 + 1 + c = a + 1 + (c + 1) by omega] at this

lemma testBit_bmG {M c : ℕ} (s : ℕ) (h0 : 0 < c) (hM : M.testBit c = true) :
    (bmG M s).testBit c = (s.testBit c ^^ s.testBit (c - 1) ^^ s.testBit (c + 1)) := by
  rw [bmG, Nat.testBit_and, hM, Bool.and_true, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, add_comm 1 c]
  simp [show 1 ≤ c by omega]

/-- Certificate for `A1 n = 0`: `V` packs the first rows of `m` kernel vectors, `M` is the mask
of the grid cells in each block. -/
theorem A1_eq_zero_of_cover (n m M V : ℕ)
    (hM : ∀ t < m, ∀ b < n + 2, M.testBit (t * (n + 2) + b) = decide (0 < b ∧ b ≤ n))
    (hV : V &&& M = V) (h : covers n M m n 0 V = true) : A1 n = 0 := by
  have hXM : ∀ a c, (rowSeqG M V a).testBit c = true → M.testBit c = true := by
    intro a
    induction a using Nat.twoStepInduction with
    | zero => intro c hc; simp [rowSeqG] at hc
    | one =>
      intro c hc
      have : (V &&& M).testBit c = true := by rw [hV]; exact hc
      rw [Nat.testBit_and, Bool.and_eq_true] at this
      exact this.2
    | more a ih1 _ =>
      intro c hc
      change (bmG M (rowSeqG M V (a + 1)) ^^^ rowSeqG M V a).testBit c = true at hc
      rw [Nat.testBit_xor] at hc
      cases hb : (rowSeqG M V a).testBit c
      · rw [hb, Bool.xor_false, bmG, Nat.testBit_and, Bool.and_eq_true] at hc
        exact hc.2
      · exact ih1 c hb
  obtain ⟨hc, hlast⟩ := covers_spec n M m V n 0 h
  rw [A1_eq_zero_iff]
  rintro ⟨i, j⟩
  have hi := i.isLt
  have hj := j.isLt
  have hrow := hc i hi
  have hbit : (foldBlocks (n + 2) m (rowSeqG M V (0 + 1 + i))).testBit (j + 1) = true := by
    have := congrArg (fun x => x.testBit (j + 1)) hrow
    simp only [Nat.testBit_and] at this
    rw [(testBit_rowMask n (j + 1)).mpr ⟨by omega, by omega⟩, Bool.and_true] at this
    exact this
  obtain ⟨t, ht, hbt⟩ := (testBit_foldBlocks _ _ _ _).mp hbit
  set o := t * (n + 2) with ho
  have hMo : ∀ b < n + 2, M.testBit (o + b) = decide (0 < b ∧ b ≤ n) := hM t ht
  let E : ℕ → ℕ → ZMod 2 := fun a b => toZ ((rowSeqG M V a).testBit (o + b))
  have outside : ∀ a b, b < n + 2 → ¬(0 < b ∧ b ≤ n) → E a b = 0 := by
    intro a b hb hnb
    cases hx : (rowSeqG M V a).testBit (o + b)
    · simp [E, hx, toZ]
    · have := hXM a _ hx
      rw [hMo b hb] at this
      exact absurd (of_decide_eq_true this) hnb
  have hE : ZeroBorder n E := by
    refine ⟨fun b => by simp [E, rowSeqG, toZ], fun b => ?_,
      fun a => outside a 0 (by omega) (by omega), fun a => outside a (n + 1) (by omega) (by omega)⟩
    have : rowSeqG M V (n + 1) = 0 := by rw [← hlast]; congr 1; omega
    simp [E, this, toZ]
  refine not_solvable_of_kernel (u := toGrid n E) ?_ ?_
  · funext ⟨a, b⟩
    have hb := b.isLt
    have hMc : M.testBit (o + ((b : ℕ) + 1)) = true := by
      rw [hMo _ (by omega)]
      exact decide_eq_true ⟨by omega, by omega⟩
    have key : ∀ p q r s : ZMod 2, p + q + (p + r + s + q) + r + s = 0 := by decide
    rw [toggle_mulVec_toGrid hE]
    have hrec : E ((a : ℕ) + 2) (b + 1) = E (a + 1) (b + 1) + E (a + 1) b + E (a + 1) (b + 2)
        + E a (b + 1) := by
      change toZ ((bmG M (rowSeqG M V (a + 1)) ^^^ rowSeqG M V a).testBit (o + ((b : ℕ) + 1))) = _
      rw [Nat.testBit_xor, testBit_bmG _ (by omega) hMc, toZ_xor, toZ_xor, toZ_xor]
      simp only [E]
      rw [show o + ((b : ℕ) + 1) - 1 = o + b by omega,
        show o + ((b : ℕ) + 1) + 1 = o + (b + 2) by omega]
    rw [hrec]
    exact key _ _ _ _
  · change toZ ((rowSeqG M V ((i : ℕ) + 1)).testBit (o + ((j : ℕ) + 1))) ≠ 0
    rw [show (i : ℕ) + 1 = 0 + 1 + i by omega,
      show o + ((j : ℕ) + 1) = t * (n + 2) + (j + 1) from rfl, hbt]
    simp [toZ]

end LightsOut

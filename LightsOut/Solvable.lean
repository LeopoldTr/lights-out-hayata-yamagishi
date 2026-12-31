import LightsOut.Kernel

/-!
# Lights Out: solvable configurations with a single lit cell

Y. Hayata, M. Yamagishi, *On weight-one solvable configurations of the Lights Out puzzle*,
Involve 12:4 (2019) 713–720. A configuration of the `n × n` grid is solvable if it is in the
image of `A + 1` (written `Δ_n` in the paper); `A1 n` (written `A_1(n)`) is the number of cells
`(i, j)` such that the configuration where only `(i, j)` is lit is solvable.

The paper numbers cells from `1` to `n`; here `Fin n` numbers them from `0` to `n - 1`.

This file also gives two computable criteria:
* `solvable_of_source`: an explicit solution, given by its first row;
* `not_solvable_of_witness`: a kernel vector that is nonzero on the cell (`A + 1` is symmetric,
  so every solvable configuration is orthogonal to the kernel).
-/

namespace LightsOut

open Matrix

/-- The configuration `c` is solvable: it is the image under `A + 1` of a set of presses. -/
def Solvable (n : ℕ) (c : Fin n × Fin n → ZMod 2) : Prop :=
  c ∈ LinearMap.range (toggle n).mulVecLin

/-- `A_1(n)` of the paper (section 4): the number of cells `p` of the `n × n` grid such that
the configuration where only `p` is lit is solvable. -/
noncomputable def A1 (n : ℕ) : ℕ :=
  Nat.card {p : Fin n × Fin n // Solvable n (Pi.single p 1)}

lemma A1_eq_zero_iff {n : ℕ} : A1 n = 0 ↔ ∀ p, ¬ Solvable n (Pi.single p 1) := by
  rw [A1, Nat.card_eq_zero, or_iff_left (not_infinite_iff_finite.mpr inferInstance)]
  exact isEmpty_subtype _

lemma A1_ne_zero {n : ℕ} {p : Fin n × Fin n} (h : Solvable n (Pi.single p 1)) : A1 n ≠ 0 :=
  fun h0 => A1_eq_zero_iff.mp h0 p h

/-- If the kernel of `A + 1` is not zero, `A + 1` is not bijective. -/
lemma not_bijective_of_d_ne_zero {n : ℕ} (h : d n ≠ 0) :
    ¬ Function.Bijective (toggle n).mulVecLin := by
  intro hb
  refine h ((d_eq_zero_iff n).mpr fun x hx => hb.1 ?_)
  rw [map_zero]
  exact hx

/-- A solvable configuration is orthogonal to the kernel. -/
lemma not_solvable_of_kernel {n : ℕ} {u : Fin n × Fin n → ZMod 2} (hu : toggle n *ᵥ u = 0)
    {p : Fin n × Fin n} (hp : u p ≠ 0) : ¬ Solvable n (Pi.single p 1) := by
  rintro ⟨y, hy⟩
  have hsym : u ᵥ* toggle n = 0 := by
    rw [← toggle_transpose, vecMul_transpose, hu]
  have h0 : u ⬝ᵥ (toggle n *ᵥ y) = 0 := by
    rw [dotProduct_mulVec, hsym, zero_dotProduct]
  have hy' : toggle n *ᵥ y = Pi.single p 1 := hy
  rw [hy', dotProduct_single, mul_one] at h0
  exact hp h0

/-- A witness: the propagation of the first row `v` vanishes on row `n + 1` and is one on the
cell `(i, j)`. Then this cell, lit alone, is not solvable. -/
theorem not_solvable_of_witness (n v : ℕ) (i j : Fin n) (hm : v &&& rowMask n = v)
    (h : run n n 0 v = 0) (hb : (run n i 0 v).testBit (j + 1) = true) :
    ¬ Solvable n (Pi.single (i, j) 1) := by
  refine not_solvable_of_kernel (toggle_witness hm h) ?_
  simp [toGrid, config, ← run_eq, hb, toZ]

/-! ### Explicit solution for one cell -/

/-- The successive rows of a configuration `y` such that `(A + 1) y` is `e` on row `i`
(numbered from `1`) and zero elsewhere. -/
def rowSeqS (n i e q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => q
  | a + 2 => bm n (rowSeqS n i e q (a + 1)) ^^^ rowSeqS n i e q a ^^^ (if a + 1 = i then e else 0)

/-- `runS n i e k a prev cur`: the row `a + k`, knowing the rows `a - 1` and `a`. -/
def runS (n i e : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, cur => cur
  | k + 1, a, prev, cur =>
    force (bm n cur ^^^ prev ^^^ (if a = i then e else 0)) fun nxt => runS n i e k (a + 1) cur nxt

lemma runS_eq (n i e q : ℕ) : ∀ k a,
    runS n i e k (a + 1) (rowSeqS n i e q a) (rowSeqS n i e q (a + 1)) =
      rowSeqS n i e q (a + 1 + k) := by
  intro k
  induction k with
  | zero => intro a; rfl
  | succ k ih =>
    intro a
    rw [runS, force_eq, show a + 1 + (k + 1) = a + 1 + 1 + k by omega, ← ih (a + 1)]
    rfl

lemma isRow_rowSeqS {n i e q : ℕ} (he : IsRow n e) (hq : IsRow n q) :
    ∀ a, IsRow n (rowSeqS n i e q a) := by
  intro a
  induction a using Nat.twoStepInduction with
  | zero => exact isRow_zero n
  | one => exact hq
  | more a ih1 _ =>
    refine isRow_xor (isRow_xor (isRow_bm n _) ih1) ?_
    split_ifs
    · exact he
    · exact isRow_zero n

/-- An explicit solution: the configuration with first row `w`, propagated with the cell
`(i, j)` as a source, vanishes on row `n + 1`. -/
theorem solvable_of_source (n w : ℕ) (i j : Fin n) (hw : w &&& rowMask n = w)
    (h : runS n (i + 1) (2 ^ ((j : ℕ) + 1)) n 1 0 w = 0) : Solvable n (Pi.single (i, j) 1) := by
  set e := 2 ^ ((j : ℕ) + 1) with he
  have hS : ∀ a, IsRow n (rowSeqS n (i + 1) e w a) :=
    isRow_rowSeqS (isRow_two_pow j.isLt) (isRow_of_and hw)
  have hlast : rowSeqS n (i + 1) e w (n + 1) = 0 := by
    have := runS_eq n (i + 1) e w n 0
    rw [show 0 + 1 + n = n + 1 by omega] at this
    rw [← this]
    exact h
  refine ⟨toGrid n (config (rowSeqS n (i + 1) e w)), ?_⟩
  funext ⟨a, b⟩
  change (toggle n *ᵥ toGrid n (config (rowSeqS n (i + 1) e w))) (a, b) = _
  rw [toggle_config rfl hlast hS]
  have hrec : rowSeqS n (i + 1) e w (a + 2) = bm n (rowSeqS n (i + 1) e w (a + 1))
      ^^^ rowSeqS n (i + 1) e w a ^^^ (if (a : ℕ) + 1 = i + 1 then e else 0) := rfl
  rw [hrec, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  by_cases hai : a = i
  · subst hai
    by_cases hbj : b = j
    · subst hbj
      simp [he, toZ]
    · have : (b : ℕ) ≠ j := fun h => hbj (Fin.ext h)
      simp [he, toZ, hbj, Ne.symm this]
  · have : (a : ℕ) ≠ i := fun h => hai (Fin.ext h)
    simp [toZ, hai, this]

end LightsOut

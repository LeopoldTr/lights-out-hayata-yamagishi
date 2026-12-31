import LightsOut.Solvable
import LightsOut.Data46

/-!
# Lights Out: Conjecture 4.6 of Hayata–Yamagishi is false

Y. Hayata, M. Yamagishi, *On weight-one solvable configurations of the Lights Out puzzle*,
Involve 12:4 (2019) 713–720, Conjecture 4.6: "Let `n` be even. Then `Δ_n` is not bijective if
and only if there exists a (necessarily odd) divisor `d > 1` of `n + 1` such that
`A_1(d − 1) = 0`."

Counterexample: `n = 170`. `Δ_170` has a nonzero kernel, but for every divisor `d > 1` of `171`
(namely `3, 9, 19, 57, 171`), the `(d − 1) × (d − 1)` grid has a solvable single lit cell.

The hypothesis `1 ≤ n`, implicit in the paper, is not used by the counterexample. Since `d > 1`,
the truncated subtraction in `d - 1` changes nothing.
-/

namespace LightsOut

/-- Conjecture 4.6 of Hayata–Yamagishi. -/
def Conjecture46 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n →
    (¬ Function.Bijective (toggle n).mulVecLin ↔ ∃ d : ℕ, 1 < d ∧ d ∣ n + 1 ∧ A1 (d - 1) = 0)

/-- The equivalence of Conjecture 4.6 for a single `n × n` grid: `Conjecture46` says
`Equivalence46 n` for every even `n ≥ 1`. -/
def Equivalence46 (n : ℕ) : Prop :=
  ¬ Function.Bijective (toggle n).mulVecLin ↔ ∃ d : ℕ, 1 < d ∧ d ∣ n + 1 ∧ A1 (d - 1) = 0

/-- `Δ_170` is not bijective. -/
theorem not_bijective_170 : ¬ Function.Bijective (toggle 170).mulVecLin :=
  not_bijective_of_d_ne_zero (d_ne_zero_of_witness 170 witness170 (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

theorem A1_2 : A1 2 ≠ 0 :=
  A1_ne_zero (solvable_of_source 2 solution2 ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide +kernel)
    (by decide +kernel))

theorem A1_8 : A1 8 ≠ 0 :=
  A1_ne_zero (solvable_of_source 8 solution8 ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide +kernel)
    (by decide +kernel))

theorem A1_18 : A1 18 ≠ 0 :=
  A1_ne_zero (solvable_of_source 18 solution18 ⟨0, by decide⟩ ⟨0, by decide⟩
    (by decide +kernel) (by decide +kernel))

theorem A1_56 : A1 56 ≠ 0 :=
  A1_ne_zero (solvable_of_source 56 solution56 ⟨0, by decide⟩ ⟨0, by decide⟩
    (by decide +kernel) (by decide +kernel))

/-- The cell `(57, 57)` of the paper, lit alone, is solvable on the `170 × 170` grid. -/
theorem A1_170 : A1 170 ≠ 0 :=
  A1_ne_zero (solvable_of_source 170 solution170 ⟨56, by decide⟩ ⟨56, by decide⟩
    (by decide +kernel) (by decide +kernel))

/-- The divisors of `171`. -/
theorem divisors_171 {d : ℕ} (h : d ∣ 170 + 1) : d ∈ ({1, 3, 9, 19, 57, 171} : Finset ℕ) := by
  have h1 : d ∈ Nat.divisors 171 := Nat.mem_divisors.mpr ⟨h, by decide⟩
  have h2 : Nat.divisors 171 = {1, 3, 9, 19, 57, 171} := by decide +kernel
  rwa [h2] at h1

/-- The equivalence of Conjecture 4.6 is false for `n = 170`. -/
theorem equivalence46_false_170 : ¬ Equivalence46 170 := by
  intro h
  obtain ⟨d, hd, hdvd, hA⟩ := h.mp not_bijective_170
  have hmem := divisors_171 hdvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact A1_2 hA
  · exact A1_8 hA
  · exact A1_18 hA
  · exact A1_56 hA
  · exact A1_170 hA

/-- Conjecture 4.6 of Hayata–Yamagishi is false: its equivalence fails at `n = 170`. -/
theorem conjecture46_false : ¬ Conjecture46 :=
  fun h => equivalence46_false_170 (h 170 (by decide) (by decide))

end LightsOut

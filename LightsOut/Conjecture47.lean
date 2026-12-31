import LightsOut.Conjecture46
import LightsOut.Cover
import LightsOut.Data47

/-!
# Lights Out: the conclusion of Conjecture 4.7 of Hayata–Yamagishi fails for `n = 340`

Y. Hayata, M. Yamagishi, *On weight-one solvable configurations of the Lights Out puzzle*,
Involve 12:4 (2019) 713–720, Conjecture 4.7: "Suppose `n` is even and `Δ_n` is not bijective.
Assume Conjecture 4.6, and let `d_k` (`1 ≤ k ≤ t`) be the divisors of `n + 1` such that `d_k > 1`
and `A_1(d_k − 1) = 0`. Then for `1 ≤ i, j ≤ n`, we have `e_{i,j} ∈ C_n` if and only if
`i ≡ 0 (mod d_k)` or `j ≡ 0 (mod d_k)` for `k = 1, 2, …, t`."

**What is shown, and what is not.** The paper assumes Conjecture 4.6, which is false
(`LightsOut/Conjecture46.lean`): read literally, 4.7 holds vacuously, and we do not claim to
refute it. We show `conjecture47_at_340`: for `n = 340`, `n` is even, `Δ_n` is not bijective,
the equivalence of 4.6 holds for this `n` (`Equivalence46 340`), and yet the conclusion of 4.7
(`Conclusion47 340`) is false.

Details: `341 = 11 · 31`, with divisors `> 1` equal to `11, 31, 341`; `A_1(10) ≠ 0`,
`A_1(30) = 0`, `A_1(340) ≠ 0`, so `t = 1` and `d_1 = 31`. The conclusion declares the cell
`(31, 1)` of the paper solvable, and it is not.

The cells `(i, j)` of `Fin n × Fin n` correspond to the cells `(i + 1, j + 1)` of the paper,
hence `d ∣ i + 1` and `d ∣ j + 1`.
-/

namespace LightsOut

/-- The conclusion of Conjecture 4.7 for the `n × n` grid: the cell `(i + 1, j + 1)` of the
paper is solvable if and only if every divisor `d > 1` of `n + 1` with `A_1(d − 1) = 0` divides
`i + 1` or `j + 1`. -/
def Conclusion47 (n : ℕ) : Prop :=
  ∀ i j : Fin n, Solvable n (Pi.single (i, j) 1) ↔
    ∀ d : ℕ, 1 < d → d ∣ n + 1 → A1 (d - 1) = 0 → d ∣ (i : ℕ) + 1 ∨ d ∣ (j : ℕ) + 1

/-- No single lit cell of the `30 × 30` grid is solvable. -/
theorem A1_30 : A1 30 = 0 :=
  A1_eq_zero_of_cover 30 blocks30 mask30 kernel30 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem A1_10 : A1 10 ≠ 0 :=
  A1_ne_zero (solvable_of_source 10 solution10 ⟨0, by decide⟩ ⟨0, by decide⟩
    (by decide +kernel) (by decide +kernel))

/-- The cell `(31, 31)` of the paper, lit alone, is solvable on the `340 × 340` grid. -/
theorem A1_340 : A1 340 ≠ 0 :=
  A1_ne_zero (solvable_of_source 340 solution340 ⟨30, by decide⟩ ⟨30, by decide⟩
    (by decide +kernel) (by decide +kernel))

/-- `Δ_340` is not bijective. -/
theorem not_bijective_340 : ¬ Function.Bijective (toggle 340).mulVecLin :=
  not_bijective_of_d_ne_zero (d_ne_zero_of_witness 340 witness340 (by decide +kernel)
    (by decide +kernel) (by decide +kernel))

/-- The cell `(31, 1)` of the paper, lit alone, is not solvable on the `340 × 340` grid. -/
theorem not_solvable_340 :
    ¬ Solvable 340 (Pi.single ((⟨30, by decide⟩, ⟨0, by decide⟩) : Fin 340 × Fin 340) 1) :=
  not_solvable_of_witness 340 witness340 _ _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The divisors of `341`. -/
theorem divisors_341 {d : ℕ} (h : d ∣ 340 + 1) : d ∈ ({1, 11, 31, 341} : Finset ℕ) := by
  have h1 : d ∈ Nat.divisors 341 := Nat.mem_divisors.mpr ⟨h, by decide⟩
  have h2 : Nat.divisors 341 = {1, 11, 31, 341} := by decide +kernel
  rwa [h2] at h1

/-- The equivalence of Conjecture 4.6 holds for `n = 340`. -/
theorem equivalence46_340 : Equivalence46 340 :=
  ⟨fun _ => ⟨31, by decide, by decide, A1_30⟩, fun _ => not_bijective_340⟩

/-- The conclusion of Conjecture 4.7 is false for `n = 340`. -/
theorem conclusion47_false_340 : ¬ Conclusion47 340 := by
  intro h
  refine not_solvable_340 ((h ⟨30, by decide⟩ ⟨0, by decide⟩).mpr fun d hd hdvd hA => ?_)
  have hmem := divisors_341 hdvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · omega
  · exact absurd hA A1_10
  · exact Or.inl (by decide)
  · exact absurd hA A1_340

/-- Conjecture 4.7 of the paper at `n = 340`: its hypotheses hold (`n` even, `Δ_n` not
bijective), the equivalence of Conjecture 4.6 holds too, and the conclusion is false. -/
theorem conjecture47_at_340 :
    Even 340 ∧ ¬ Function.Bijective (toggle 340).mulVecLin ∧ Equivalence46 340 ∧
      ¬ Conclusion47 340 :=
  ⟨by decide, not_bijective_340, equivalence46_340, conclusion47_false_340⟩

end LightsOut

import LightsOut.HayataYamagishi
import LightsOut.DataCheck

/-!
# Lights Out: checks of the results on the Hayata–Yamagishi conjectures

Two checks, gathered here.

* An entry of Table 1 of the paper: `A_1(4) = 0` and `A_1(9) = 1`. The first is checked by a
  computation in the Lean kernel, independent of the polynomial criterion; the second follows by
  `conjecture44_true` (`9 + 1 = 2 · 5`), and then `A_1(19) = 1` by `conjecture42_true`.
* The axioms of the five final results and of this check: `propext`, `Classical.choice` and
  `Quot.sound`, nothing else.
-/

namespace LightsOut

/-- Table 1 of the paper: `A_1(4) = 0`, by a cover certificate. -/
theorem A1_4 : A1 4 = 0 :=
  A1_eq_zero_of_cover 4 blocks4 mask4 kernel4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Table 1 of the paper: `A_1(9) = 1`, by Conjecture 4.4. -/
theorem A1_9 : A1 9 = 1 := by
  refine (conjecture44_true 9 (by norm_num) (by decide) 5 (by decide) (by norm_num) ?_).mpr
    ⟨by norm_num, A1_4⟩
  intro e he hdvd
  have h10 : e ∈ Nat.divisors 10 := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
  have hdiv : Nat.divisors 10 = {1, 2, 5, 10} := by decide +kernel
  rw [hdiv] at h10
  simp only [Finset.mem_insert, Finset.mem_singleton] at h10
  rcases h10 with rfl | rfl | rfl | rfl
  · norm_num
  · exact absurd he (by decide)
  · norm_num
  · exact absurd he (by decide)

/-- Table 1 of the paper: `A_1(19) = 1`, by Conjecture 4.2. -/
theorem A1_19 : A1 19 = 1 := by
  have h : A1 19 ≤ 1 := (conjecture42_true 9 (by norm_num)).mp (by rw [A1_9])
  have := one_le_A1_of_odd (n := 19) (by decide)
  omega

end LightsOut

#print axioms LightsOut.conjecture41_false
#print axioms LightsOut.conjecture42_true
#print axioms LightsOut.conjecture44_true
#print axioms LightsOut.conjecture46_false
#print axioms LightsOut.conjecture47_at_340
#print axioms LightsOut.A1_9
#print axioms LightsOut.A1_19

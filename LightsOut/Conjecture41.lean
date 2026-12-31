import LightsOut.Cover
import LightsOut.Data41

/-!
# Lights Out: Conjecture 4.1 of Hayata–Yamagishi is false

Y. Hayata, M. Yamagishi, *On weight-one solvable configurations of the Lights Out puzzle*,
Involve 12:4 (2019) 713–720, Conjecture 4.1: "If `A_1(n) = 0`, then `n + 1 = 2^l ± 1` for some
`l ≥ 2`."

Counterexample: `n = 204`. No single lit cell of the `204 × 204` grid is solvable, and
`205 = 5 · 41` is not of the form `2^l ± 1`.

The paper does not state `n ≥ 1`, which is implicit for a grid; the hypothesis is written here
so that the empty grid (`A1 0 = 0`) does not refute the statement on its own. Since `l ≥ 2`, the
truncated subtraction in `2 ^ l - 1` changes nothing.
-/

namespace LightsOut

/-- Conjecture 4.1 of Hayata–Yamagishi. -/
def Conjecture41 : Prop :=
  ∀ n : ℕ, 1 ≤ n → A1 n = 0 → ∃ l : ℕ, 2 ≤ l ∧ (n + 1 = 2 ^ l + 1 ∨ n + 1 = 2 ^ l - 1)

/-- No single lit cell of the `204 × 204` grid is solvable. -/
theorem A1_204 : A1 204 = 0 :=
  A1_eq_zero_of_cover 204 blocks204 mask204 kernel204 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `205` is not of the form `2 ^ l ± 1`. -/
theorem not_two_pow_205 (l : ℕ) : ¬ (204 + 1 = 2 ^ l + 1 ∨ 204 + 1 = 2 ^ l - 1) := by
  rcases le_or_gt l 7 with h | h
  · interval_cases l <;> decide
  · have : 2 ^ 8 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) h
    omega

/-- Conjecture 4.1 of Hayata–Yamagishi is false: `A_1(204) = 0` and `205` is not of the form
`2 ^ l ± 1`. -/
theorem conjecture41_false : ¬ Conjecture41 := by
  intro h
  obtain ⟨l, -, hl⟩ := h 204 (by decide) A1_204
  exact not_two_pow_205 l hl

end LightsOut

import LightsOut.Solvable
import LightsOut.Fibonacci

/-!
# Lights Out: from a polynomial identity to a solution

Converse of `criterion_of_solvable`. The operator `nbrSum n` replaces each cell of a row by the
sum of its two neighbours. Applied to the row `base 1` (only cell `1` lit), the polynomial
`fib X b` gives the row `base b`, and `fib X (n + 1)` gives zero. A polynomial identity then
provides the rows of an explicit solution.
-/

namespace LightsOut

open Polynomial Matrix

/-- Replaces each cell `1, …, n` of a row by the sum of its two neighbours. -/
def nbrSum (n : ℕ) : (ℕ → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) where
  toFun r b := if 0 < b ∧ b ≤ n then r (b - 1) + r (b + 1) else 0
  map_add' r s := by
    funext b
    simp only [Pi.add_apply]
    split_ifs
    · ring
    · simp
  map_smul' c r := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · ring
    · simp

lemma nbrSum_apply (n : ℕ) (r : ℕ → ZMod 2) (b : ℕ) :
    nbrSum n r b = if 0 < b ∧ b ≤ n then r (b - 1) + r (b + 1) else 0 := rfl

/-- The row where only the cell `b` is lit. -/
def base (b : ℕ) : ℕ → ZMod 2 := Pi.single b 1

lemma base_apply (b c : ℕ) : base b c = if c = b then 1 else 0 := by
  simp [base, Pi.single_apply]

/-- `fib X b` sends the row `base 1` to `base b`, and `fib X (n + 1)` sends it to zero. -/
lemma aeval_fib_base {n : ℕ} (hn : 1 ≤ n) : ∀ b ≤ n + 1,
    aeval (nbrSum n) (fib (X : (ZMod 2)[X]) b) (base 1) = if 1 ≤ b ∧ b ≤ n then base b else 0 := by
  intro b
  induction b using Nat.twoStepInduction with
  | zero => intro _; simp
  | one => intro _; simp [hn]
  | more b ih0 ih1 =>
    intro hb
    rw [fib_add_two, map_add, map_mul, aeval_X, LinearMap.add_apply, mul_apply_eq_comp,
      ih0 (by omega), ih1 (by omega)]
    funext c
    have hb1 : 1 ≤ b + 1 ∧ b + 1 ≤ n := ⟨by omega, by omega⟩
    have e1 : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases h1 : 1 ≤ b ∧ b ≤ n <;> by_cases h2 : 1 ≤ b + 2 ∧ b + 2 ≤ n <;>
      simp only [hb1, h1, h2, and_self, ↓reduceIte, Pi.add_apply, Pi.zero_apply, nbrSum_apply,
        base_apply, add_zero] <;>
      split_ifs <;> first | omega | simp [e1]

/-- Rows obtained from a row that is zero outside the grid are zero outside the grid too. -/
lemma aeval_outside (n : ℕ) (f : (ZMod 2)[X]) (v : ℕ → ZMod 2)
    (hv : ∀ b, ¬(0 < b ∧ b ≤ n) → v b = 0) (b : ℕ) (hb : ¬(0 < b ∧ b ≤ n)) :
    aeval (nbrSum n) f v b = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, add_zero]
  | monomial k a =>
    rw [aeval_monomial, mul_apply_eq_comp]
    rcases k with _ | k
    · simp [Module.algebraMap_end_apply, hv b hb]
    · rw [pow_succ', mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.smul_apply,
        nbrSum_apply, ite_eq_right hb, smul_zero]

/-- From an identity between polynomials to a solution for the cell `(i, j)`. -/
theorem solvable_of_criterion {n : ℕ} (i j : Fin n) (c t : (ZMod 2)[X])
    (h : fib (X + 1) (n + 1) * c + fib (X + 1) (n - i) * fib X (j + 1) = fib X (n + 1) * t) :
    Solvable n (Pi.single (i, j) 1) := by
  have hi := i.isLt
  have hj := j.isLt
  have hn : 1 ≤ n := by omega
  set q : ℕ → (ZMod 2)[X] := fun a => fib (X + 1) a * c
    + (if (i : ℕ) + 1 < a then fib (X + 1) (a - (i + 1)) * fib X (j + 1) else 0) with hq
  have hq0 : q 0 = 0 := by simp [hq]
  have hqN : q (n + 1) = t * fib X (n + 1) := by
    simp only [hq, show (i : ℕ) + 1 < n + 1 by omega, ite_true,
      show n + 1 - ((i : ℕ) + 1) = n - i by omega]
    rw [h, mul_comm]
  have hrec : ∀ a, q (a + 1) + q a + q (a + 2) + X * q (a + 1)
      = if a = i then fib X (j + 1) else 0 := by
    intro a
    simp only [hq]
    rcases lt_trichotomy a (i : ℕ) with ha | ha | ha
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), fib_add_two]
      linear_combination CharTwo.add_self_eq_zero
        (fib (X + 1) a * c + (X + 1) * fib (X + 1) (a + 1) * c)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left ha,
        show a + 2 - ((i : ℕ) + 1) = 1 by omega, fib_one, fib_add_two]
      linear_combination CharTwo.add_self_eq_zero
        (fib (X + 1) a * c + (X + 1) * fib (X + 1) (a + 1) * c)
    · obtain ⟨k, rfl⟩ : ∃ k, a = (i : ℕ) + 1 + k := ⟨a - (i + 1), by omega⟩
      have e0 : (if (i : ℕ) + 1 < i + 1 + k then
          fib (X + 1) (i + 1 + k - (i + 1)) * fib (X : (ZMod 2)[X]) (j + 1) else 0)
          = fib (X + 1) k * fib X (j + 1) := by
        split_ifs with hk
        · rw [show (i : ℕ) + 1 + k - (i + 1) = k by omega]
        · rw [show k = 0 by omega]
          simp
      rw [e0, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        show (i : ℕ) + 1 + k + 1 - (i + 1) = k + 1 by omega,
        show (i : ℕ) + 1 + k + 2 - (i + 1) = k + 2 by omega, fib_add_two, fib_add_two]
      linear_combination CharTwo.add_self_eq_zero (fib (X + 1) (i + 1 + k) * c
        + (X + 1) * fib (X + 1) (i + 1 + k + 1) * c
        + fib (X + 1) k * fib X (j + 1) + (X + 1) * fib (X + 1) (k + 1) * fib X (j + 1))
  let E : ℕ → ℕ → ZMod 2 := fun a => aeval (nbrSum n) (q a) (base 1)
  have hbase : ∀ b, ¬(0 < b ∧ b ≤ n) → base 1 b = 0 := by
    intro b hb
    rw [base_apply, ite_eq_right (by omega)]
  have hE : ZeroBorder n E := by
    refine ⟨fun b => ?_, fun b => ?_, fun a => aeval_outside n _ _ hbase 0 (by omega),
      fun a => aeval_outside n _ _ hbase (n + 1) (by omega)⟩
    · simp [E, hq0]
    · have := aeval_fib_base hn (n + 1) le_rfl
      simp only [E, hqN, map_mul, mul_apply_eq_comp]
      rw [this, ite_eq_right (by omega), map_zero]
      rfl
  refine ⟨toGrid n E, ?_⟩
  funext ⟨a, b⟩
  have ha := a.isLt
  have hb := b.isLt
  change (toggle n *ᵥ toGrid n E) (a, b) = _
  rw [toggle_mulVec_toGrid hE]
  have hT : E (a + 1) b + E (a + 1) (b + 2)
      = aeval (nbrSum n) (X * q (a + 1)) (base 1) (b + 1) := by
    rw [map_mul, aeval_X, mul_apply_eq_comp, nbrSum_apply,
      ite_eq_left ⟨by omega, by omega⟩]
    rfl
  have hsum : E (a + 1) (b + 1) + E a (b + 1) + E (a + 2) (b + 1) + E (a + 1) b
      + E (a + 1) (b + 2)
      = aeval (nbrSum n) (q (a + 1) + q a + q (a + 2) + X * q (a + 1)) (base 1) (b + 1) := by
    rw [add_assoc, hT]
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, E]
  rw [hsum, hrec]
  by_cases hai : a = i
  · have hai' : (a : ℕ) = i := congrArg _ hai
    rw [ite_eq_left hai', aeval_fib_base hn _ (by omega), ite_eq_left ⟨by omega, by omega⟩,
      base_apply, Pi.single_apply]
    by_cases hbj : b = j
    · rw [ite_eq_left (by rw [hbj]), ite_eq_left (by rw [hai, hbj])]
    · rw [ite_eq_right fun h => hbj (Fin.ext (by omega)),
        ite_eq_right fun h => hbj (congrArg Prod.snd h)]
  · rw [ite_eq_right fun h => hai (Fin.ext h), Pi.single_apply,
      ite_eq_right fun h => hai (congrArg Prod.fst h)]
    simp

end LightsOut

import LightsOut.Fibonacci

/-!
# Arithmetic of Fibonacci polynomials over `ZMod 2`

* In a unique factorization domain: `dvd_of_sq_dvd_squarefree_mul` (if `g²` divides `s * c²`
  with `s` squarefree, then `g` divides `c`), and two lemmas on a power of a squarefree element
  dividing `A ^ α * B ^ β` (`dvd_of_pow_dvd`, `le_of_pow_dvd`).
* In `(ZMod 2)[X]`: `sqrtFib x m = fib x (m + 1) + fib x m`, the square root of
  `fib x (2 * m + 1)`, is squarefree (`squarefree_sqrtFib`); `a * b` lies in the ideal generated
  by `X * a²` and `(X + 1) * b²` (`mul_mem_span_centre`).
-/

namespace LightsOut

section UFD

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- If `g²` divides `s * c²` and `s` is squarefree, then `g` divides `c`. -/
lemma dvd_of_sq_dvd_squarefree_mul {s : R} (hs : Squarefree s) :
    ∀ g c : R, g ^ 2 ∣ s * c ^ 2 → g ∣ c := by
  intro g
  induction g using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro c h
    have h0 : s * c ^ 2 = 0 := by simpa using h
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hs.ne_zero
    · simp [pow_eq_zero_iff (two_ne_zero) |>.mp h]
  | h₂ x hx => intro c _; exact hx.dvd
  | h₃ a p _ hp ih =>
    intro c h
    have hpc : p ∣ c := by
      by_contra hpc
      have h1 : p ^ 2 ∣ s * c ^ 2 := dvd_trans (by rw [mul_pow]; exact dvd_mul_right _ _) h
      have h2 : p ^ 2 ∣ s :=
        hp.pow_dvd_of_dvd_mul_right 2 (fun h => hpc (hp.dvd_of_dvd_pow h)) h1
      exact hp.not_isUnit (hs p (by rwa [sq] at h2))
    obtain ⟨c1, rfl⟩ := hpc
    refine mul_dvd_mul_left p (ih c1 ?_)
    have h3 : p ^ 2 * a ^ 2 ∣ p ^ 2 * (s * c1 ^ 2) := by
      convert h using 1 <;> ring
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp h3

omit [UniqueFactorizationMonoid R] in
/-- Exponent of a prime element in `A ^ α * B ^ β`, for squarefree `A` and `B`. -/
lemma pow_dvd_bound {p A B : R} (hp : Prime p) (hA : Squarefree A) (hB : Squarefree B)
    {n α β : ℕ} (h : p ^ n ∣ A ^ α * B ^ β) :
    n ≤ α + β ∧ (¬p ∣ A → n ≤ β) ∧ (¬p ∣ B → n ≤ α) := by
  have h1 := pow_dvd_iff_le_emultiplicity.mp h
  rw [emultiplicity_mul hp, emultiplicity_pow hp, emultiplicity_pow hp] at h1
  have eA : emultiplicity p A ≤ 1 :=
    ((squarefree_iff_emultiplicity_le_one A).mp hA p).resolve_right hp.not_isUnit
  have eB : emultiplicity p B ≤ 1 :=
    ((squarefree_iff_emultiplicity_le_one B).mp hB p).resolve_right hp.not_isUnit
  have bA : (α : ℕ∞) * emultiplicity p A ≤ α :=
    calc (α : ℕ∞) * emultiplicity p A ≤ α * 1 := by gcongr
      _ = α := mul_one _
  have bB : (β : ℕ∞) * emultiplicity p B ≤ β :=
    calc (β : ℕ∞) * emultiplicity p B ≤ β * 1 := by gcongr
      _ = β := mul_one _
  refine ⟨?_, fun hpA => ?_, fun hpB => ?_⟩
  · exact_mod_cast h1.trans (add_le_add bA bB)
  · rw [emultiplicity_eq_zero.mpr hpA, mul_zero, zero_add] at h1
    exact_mod_cast h1.trans bB
  · rw [emultiplicity_eq_zero.mpr hpB, mul_zero, add_zero] at h1
    exact_mod_cast h1.trans bA

/-- If `s ^ n` divides `A ^ α * B ^ β` with `β < n`, then `s` divides `A`. -/
lemma dvd_of_pow_dvd {A B : R} (hA : Squarefree A) (hB : Squarefree B) {n α β : ℕ}
    (hβ : β < n) : ∀ s : R, Squarefree s → s ^ n ∣ A ^ α * B ^ β → s ∣ A := by
  intro s
  induction s using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro hs; exact absurd hs not_squarefree_zero
  | h₂ x hx => intro _ _; exact hx.dvd
  | h₃ a p _ hp ih =>
    intro hs h
    have ha : a ∣ A := ih (hs.squarefree_of_dvd (dvd_mul_left a p))
      (dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_left a p) n) h)
    have hpA : p ∣ A := by
      by_contra hpA
      have := (pow_dvd_bound hp hA hB
        (dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_right p a) n) h)).2.1 hpA
      omega
    have hpa : ¬p ∣ a := by
      rintro ⟨b, rfl⟩
      exact hp.not_isUnit (hs p ⟨b, by ring⟩)
    obtain ⟨A1, rfl⟩ := ha
    obtain ⟨c, rfl⟩ := (hp.dvd_or_dvd hpA).resolve_left hpa
    exact ⟨c, by ring⟩

/-- If `s ^ n` divides `A ^ α * B ^ β` and `s` is not a unit, then `n ≤ α + β`. -/
lemma le_of_pow_dvd {s A B : R} (hs0 : s ≠ 0) (hs : ¬IsUnit s) (hA : Squarefree A)
    (hB : Squarefree B) {n α β : ℕ} (h : s ^ n ∣ A ^ α * B ^ β) : n ≤ α + β := by
  obtain ⟨p, hp, hps⟩ := WfDvdMonoid.exists_irreducible_factor hs hs0
  exact (pow_dvd_bound (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp) hA hB
    (dvd_trans (pow_dvd_pow_of_dvd hps n) h)).1

end UFD

open Polynomial

/-- `x * (fib x m)' = (m + 1) * fib x m` when `x' = 1`, in characteristic 2. -/
lemma mul_derivative_fib (x : (ZMod 2)[X]) (hx : derivative x = 1) (m : ℕ) :
    x * derivative (fib x m) = ((m : (ZMod 2)[X]) + 1) * fib x m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [fib_one, derivative_one, mul_zero, Nat.cast_one, mul_one]
    linear_combination -CharTwo.add_self_eq_zero (1 : (ZMod 2)[X])
  | more m ih0 ih1 =>
    rw [fib_add_two, derivative_add, derivative_mul, hx]
    push_cast at ih1 ⊢
    linear_combination x * ih1 + ih0 - CharTwo.add_self_eq_zero (fib x m)

/-- `fib x (m + 1) + fib x m`, the square root of `fib x (2 * m + 1)` in characteristic 2. -/
noncomputable def sqrtFib (x : (ZMod 2)[X]) (m : ℕ) : (ZMod 2)[X] := fib x (m + 1) + fib x m

lemma sqrtFib_sq (x : (ZMod 2)[X]) (m : ℕ) : sqrtFib x m ^ 2 = fib x (2 * m + 1) :=
  (fib_two_mul_add_one x m).symm

/-- The square root of `fib x (2 * m + 1)` is squarefree when `x' = 1`. -/
theorem squarefree_sqrtFib (x : (ZMod 2)[X]) (hx : derivative x = 1) (m : ℕ) :
    Squarefree (sqrtFib x m) := by
  unfold sqrtFib
  refine ((separable_def _).mpr (IsCoprime.of_mul_right_right (y := x) ?_)).squarefree
  have h1 := mul_derivative_fib x hx (m + 1)
  have h0 := mul_derivative_fib x hx m
  rw [derivative_add, mul_add, h1, h0]
  push_cast
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have : ((2 * r : ℕ) : (ZMod 2)[X]) = 0 := by
      push_cast; linear_combination CharTwo.add_self_eq_zero (r : (ZMod 2)[X])
    have e : ((2 * r : ℕ) + 1 + 1 : (ZMod 2)[X]) * fib x (2 * r + 1)
        + ((2 * r : ℕ) + 1) * fib x (2 * r) = fib x (2 * r) := by
      rw [this]
      linear_combination CharTwo.add_self_eq_zero (fib x (2 * r + 1))
    rw [e]
    simpa using (isCoprime_fib_succ x (2 * r)).add_mul_left_left 1
  · have : ((2 * r + 1 : ℕ) : (ZMod 2)[X]) = 1 := by
      push_cast; linear_combination CharTwo.add_self_eq_zero (r : (ZMod 2)[X])
    have e : ((2 * r + 1 : ℕ) + 1 + 1 : (ZMod 2)[X]) * fib x (2 * r + 1 + 1)
        + ((2 * r + 1 : ℕ) + 1) * fib x (2 * r + 1) = fib x (2 * r + 1 + 1) := by
      rw [this]
      linear_combination CharTwo.add_self_eq_zero (fib x (2 * r + 1 + 1) + fib x (2 * r + 1))
    rw [e, add_comm]
    simpa using (isCoprime_fib_succ x (2 * r + 1)).symm.add_mul_left_left 1

lemma squarefree_X_mul : Squarefree (X * (X + 1) : (ZMod 2)[X]) := by
  refine ((separable_def _).mpr ?_).squarefree
  have : derivative (X * (X + 1) : (ZMod 2)[X]) = 1 := by
    simp only [derivative_mul, derivative_X, derivative_add, derivative_one]
    linear_combination CharTwo.add_self_eq_zero (X : (ZMod 2)[X])
  rw [this]
  exact isCoprime_one_right

/-- `a * b` lies in the ideal generated by `X * a²` and `(X + 1) * b²`. -/
theorem mul_mem_span_centre (a b : (ZMod 2)[X]) :
    a * b ∈ Ideal.span {X * a ^ 2, (X + 1) * b ^ 2} := by
  classical
  rw [← EuclideanDomain.span_gcd, Ideal.mem_span_singleton]
  refine dvd_of_sq_dvd_squarefree_mul squarefree_X_mul _ _ ?_
  have := mul_dvd_mul (EuclideanDomain.gcd_dvd_left (X * a ^ 2) ((X + 1) * b ^ 2))
    (EuclideanDomain.gcd_dvd_right (X * a ^ 2) ((X + 1) * b ^ 2))
  convert this using 1 <;> ring

end LightsOut

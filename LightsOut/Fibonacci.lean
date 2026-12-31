import Mathlib

/-!
# Fibonacci polynomials

`fib x m` is the sequence `0, 1, x, x² + 1, …` defined by `fib x (m + 2) = x * fib x (m + 1) +
fib x m`, in any commutative ring. For Lights Out it is used over `ZMod 2` with `x = X` and
`x = X + 1`: `fib X (n + 1)` is the characteristic polynomial of the path with `n` vertices.

Results: every sequence is expressed with `fib` and its recurrence defects (`seq_eq`), the
addition formula, and in characteristic 2: doubling (`fib_two_mul`, `fib_two_mul_add_one`,
`fib_two_pow_mul`) and reversal (`fib_reverse`). Strong divisibility in the form `dvd_fib_gcd`.
-/

namespace LightsOut

open Finset

variable {R : Type*} [CommRing R]

/-- Fibonacci polynomials evaluated at `x`. -/
def fib (x : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | m + 2 => x * fib x (m + 1) + fib x m

@[simp] lemma fib_zero (x : R) : fib x 0 = 0 := rfl

@[simp] lemma fib_one (x : R) : fib x 1 = 1 := rfl

lemma fib_add_two (x : R) (m : ℕ) : fib x (m + 2) = x * fib x (m + 1) + fib x m := rfl

lemma fib_two (x : R) : fib x 2 = x := by simp [fib_add_two]

/-- Every sequence `S` is determined by `S 0`, `S 1` and its recurrence defects
`S (a + 2) - x * S (a + 1) - S a`. -/
theorem seq_eq (x : R) (S : ℕ → R) (m : ℕ) :
    S (m + 1) = fib x (m + 1) * S 1 + fib x m * S 0
      + ∑ a ∈ range m, fib x (m - a) * (S (a + 2) - x * S (a + 1) - S a) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [fib_two]
  | more m ih0 ih1 =>
    have e1 : ∑ a ∈ range (m + 2), fib x (m + 2 - a) * (S (a + 2) - x * S (a + 1) - S a)
        = ∑ a ∈ range m, (x * fib x (m + 1 - a) + fib x (m - a))
            * (S (a + 2) - x * S (a + 1) - S a)
          + x * (S (m + 2) - x * S (m + 1) - S m) + (S (m + 3) - x * S (m + 2) - S (m + 1)) := by
      rw [sum_range_succ, sum_range_succ]
      congr 2
      · refine sum_congr rfl fun a ha => ?_
        rw [mem_range] at ha
        rw [show m + 2 - a = (m - a) + 2 by omega, fib_add_two,
          show m - a + 1 = m + 1 - a by omega]
      · rw [show m + 2 - m = 2 by omega, fib_two]
      · rw [show m + 2 - (m + 1) = 1 by omega, fib_one, one_mul]
    have e2 : ∑ a ∈ range (m + 1), fib x (m + 1 - a) * (S (a + 2) - x * S (a + 1) - S a)
        = ∑ a ∈ range m, fib x (m + 1 - a) * (S (a + 2) - x * S (a + 1) - S a)
          + (S (m + 2) - x * S (m + 1) - S m) := by
      rw [sum_range_succ, show m + 1 - m = 1 by omega, fib_one, one_mul]
    rw [e2, show fib x (m + 1 + 1) = x * fib x (m + 1) + fib x m from rfl] at ih1
    rw [e1, fib_add_two x (m + 1), fib_add_two x m]
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    linear_combination x * ih1 + ih0

/-- Addition formula. -/
theorem fib_add (x : R) (m n : ℕ) :
    fib x (m + n + 1) = fib x (n + 1) * fib x (m + 1) + fib x n * fib x m := by
  have := seq_eq x (fun a => fib x (m + a)) n
  simp only [← add_assoc, fib_add_two, add_zero] at this
  rw [this]
  simp

lemma isCoprime_fib_succ (x : R) (m : ℕ) : IsCoprime (fib x (m + 1)) (fib x m) := by
  induction m with
  | zero => simp [isCoprime_one_left]
  | succ m ih =>
    rw [fib_add_two, add_comm]
    exact ih.symm.add_mul_right_left x

/-- `fib x m` is coprime to `x` when `m` is odd. -/
lemma isCoprime_fib_odd (x : R) (m : ℕ) : IsCoprime (fib x (2 * m + 1)) x := by
  induction m with
  | zero => simp [isCoprime_one_left]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, fib_add_two, add_comm]
    simpa [mul_comm] using IsCoprime.add_mul_left_left ih (fib x (2 * m + 1 + 1))

/-- A common divisor of `fib x (a + b)` and `fib x b` divides `fib x a`. -/
lemma dvd_fib_of_add {x t : R} {a b : ℕ} (hab : t ∣ fib x (a + b)) (hb : t ∣ fib x b) :
    t ∣ fib x a := by
  rcases b with _ | b
  · simpa using hab
  · rw [← add_assoc, fib_add] at hab
    have h1 : t ∣ fib x b * fib x a := (dvd_add_right (hb.mul_right _)).mp hab
    exact (IsCoprime.of_isCoprime_of_dvd_left (isCoprime_fib_succ x b) hb).dvd_of_dvd_mul_left h1

/-- Strong divisibility: a common divisor of `fib x a` and `fib x b` divides
`fib x (gcd a b)`. -/
theorem dvd_fib_gcd {x t : R} : ∀ {a b : ℕ}, t ∣ fib x a → t ∣ fib x b → t ∣ fib x (a.gcd b) := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 b => intro _ hb; simpa using hb
  | H1 a b ha ih =>
    intro hta htb
    rw [Nat.gcd_rec]
    refine ih ?_ hta
    have key : ∀ k r, t ∣ fib x (r + a * k) → t ∣ fib x r := by
      intro k
      induction k with
      | zero => intro r h; simpa using h
      | succ k ihk =>
        intro r h
        rw [show r + a * (k + 1) = (r + a * k) + a by ring] at h
        exact ihk r (dvd_fib_of_add h hta)
    refine key (b / a) (b % a) ?_
    rwa [Nat.mod_add_div]

section Char2

variable [CharP R 2]

lemma fib_two_mul (x : R) (m : ℕ) : fib x (2 * m) = x * fib x m ^ 2 := by
  rcases m with _ | m
  · simp
  · have h := fib_add x m (m + 1)
    rw [show m + (m + 1) + 1 = 2 * (m + 1) by ring] at h
    rw [h, fib_add_two]
    linear_combination CharTwo.add_self_eq_zero (fib x (m + 1) * fib x m)

lemma fib_two_mul_add_one (x : R) (m : ℕ) :
    fib x (2 * m + 1) = (fib x (m + 1) + fib x m) ^ 2 := by
  have h := fib_add x m m
  rw [show m + m + 1 = 2 * m + 1 by ring] at h
  rw [h]
  linear_combination CharTwo.add_self_eq_zero (-(fib x (m + 1) * fib x m))

lemma fib_two_pow_mul (x : R) (k m : ℕ) :
    fib x (2 ^ k * m) = x ^ (2 ^ k - 1) * fib x m ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by ring, fib_two_mul, ih, mul_pow, ← pow_mul,
      ← pow_mul, ← mul_assoc, ← pow_succ']
    congr 2
    omega

/-- Reversal: `fib x s` from `fib x (t + s)` and `fib x (t + s + 1)`. -/
lemma fib_reverse (x : R) (s t : ℕ) :
    fib x s = fib x (t + 1) * fib x (t + s) + fib x t * fib x (t + s + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ih, fib_add_two x t, show t + 1 + s + 1 = t + s + 2 by ring, fib_add_two,
      show t + 1 + s = t + s + 1 by ring]
    linear_combination CharTwo.add_self_eq_zero (-(x * fib x (t + 1) * fib x (t + s + 1)))

end Char2

end LightsOut

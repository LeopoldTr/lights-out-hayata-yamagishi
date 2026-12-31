import LightsOut.Consequences

/-!
# Lights Out: only the central cell is solvable

`centre_only`: for `N = 2 ^ k * d` with `k ≥ 1` and `d = 2 * m + 1 > 1`, if no cell is solvable
for `N = d`, then every solvable cell for `N` is the central cell `(N / 2, N / 2)`.

Idea: let `h` be the gcd of the square roots of `fib X d` and `fib (X + 1) d`; it is squarefree.
A solvable cell `(i, j)` gives
`h ^ (2 * 2 ^ k) ∣ A ^ (2 * 2 ^ a) * B ^ (2 * 2 ^ b)`
where `i = 2 ^ a * i'`, `j = 2 ^ b * j'` (`i'`, `j'` odd) and `A`, `B` are the square roots of
`fib (X + 1) i'`, `fib X j'`, both squarefree. Depending on whether `a` and `b` are smaller than
`k` or not, we get a solvable cell for `N = d`, or `N ∣ i`, or `N ∣ j`, or the centre.
-/

namespace LightsOut

open Polynomial

lemma fib_decomp (x : (ZMod 2)[X]) (a s : ℕ) :
    fib x (2 ^ a * (2 * s + 1)) = x ^ (2 ^ a - 1) * sqrtFib x s ^ (2 * 2 ^ a) := by
  rw [fib_two_pow_mul, ← sqrtFib_sq, ← pow_mul]

theorem centre_only {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (H : NoSol (2 * m + 1)) {i j : ℕ}
    (hi : 1 ≤ i) (hiN : i < 2 ^ k * (2 * m + 1)) (hj : 1 ≤ j) (hjN : j < 2 ^ k * (2 * m + 1))
    (hs : Sol (2 ^ k * (2 * m + 1)) i j) :
    2 * i = 2 ^ k * (2 * m + 1) ∧ 2 * j = 2 ^ k * (2 * m + 1) := by
  obtain ⟨h, hX, hY, hB⟩ := exists_gcd m
  have hsq : Squarefree h := (squarefree_sqrtFib X derivative_X m).squarefree_of_dvd hX
  have hcX : IsCoprime h X := isCoprime_of_dvd_sqrtFib hX
  have hcY : IsCoprime h (X + 1) := isCoprime_of_dvd_sqrtFib hY
  have hnu : ¬IsUnit h := fun hu =>
    H 1 1 le_rfl (by omega) le_rfl (by omega) (sol_of_sq_gcd_dvd hB (hu.pow 2).dvd)
  obtain ⟨a, i', ⟨s, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show i ≠ 0 by omega)
  obtain ⟨b, j', ⟨r, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show j ≠ 0 by omega)
  have sA : Squarefree (sqrtFib (X + 1) s) := squarefree_sqrtFib (X + 1) (by simp) s
  have sB : Squarefree (sqrtFib X r) := squarefree_sqrtFib X derivative_X r
  have hAB : h ^ (2 * 2 ^ k) ∣ sqrtFib (X + 1) s ^ (2 * 2 ^ a) * sqrtFib X r ^ (2 * 2 ^ b) := by
    have hdiv := pow_gcd_dvd hX hY hs
    have hc : IsCoprime (h ^ (2 * 2 ^ k)) ((X + 1) ^ (2 ^ a - 1) * X ^ (2 ^ b - 1)) :=
      (hcY.pow_right.mul_right hcX.pow_right).pow_left
    have e : fib (X + 1) (2 ^ a * (2 * s + 1)) * fib (X : (ZMod 2)[X]) (2 ^ b * (2 * r + 1))
        = sqrtFib (X + 1) s ^ (2 * 2 ^ a) * sqrtFib X r ^ (2 * 2 ^ b)
          * ((X + 1) ^ (2 ^ a - 1) * X ^ (2 ^ b - 1)) := by
      rw [fib_decomp, fib_decomp]
      ring
    rw [e] at hdiv
    exact hc.dvd_of_dvd_mul_right hdiv
  have hBA : h ^ (2 * 2 ^ k) ∣ sqrtFib X r ^ (2 * 2 ^ b) * sqrtFib (X + 1) s ^ (2 * 2 ^ a) := by
    rw [mul_comm (sqrtFib X r ^ (2 * 2 ^ b))]
    exact hAB
  have hpow : ∀ c, c < k → 2 * 2 ^ c < 2 * 2 ^ k := fun c hc => by
    have := Nat.pow_lt_pow_right (a := 2) (by norm_num) hc
    omega
  have consA : b < k → 2 * m + 1 ∣ 2 * s + 1 := fun hb =>
    dvd_of_gcd_dvd_Y hB hm H hY (dvd_of_pow_dvd sA sB (hpow b hb) h hsq hAB)
  have consB : a < k → 2 * m + 1 ∣ 2 * r + 1 := fun ha =>
    dvd_of_gcd_dvd_X hB hm H hX (dvd_of_pow_dvd sB sA (hpow a ha) h hsq hBA)
  have large : ∀ {c t : ℕ}, k ≤ c → 2 * m + 1 ∣ 2 * t + 1 →
      ¬(2 ^ c * (2 * t + 1) < 2 ^ k * (2 * m + 1)) := by
    intro c t hc hd hlt
    have hdvd : 2 ^ k * (2 * m + 1) ∣ 2 ^ c * (2 * t + 1) := mul_dvd_mul (pow_dvd_pow 2 hc) hd
    exact absurd (Nat.le_of_dvd (by positivity) hdvd) (by omega)
  rcases lt_or_ge a k with ha | ha <;> rcases lt_or_ge b k with hb | hb
  · have h1 := le_of_pow_dvd hsq.ne_zero hnu sA sB hAB
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have ha' : 2 ^ a ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb' : 2 ^ b ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk2 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
    have ea : 2 ^ a = 2 ^ k' := by omega
    have eb : 2 ^ b = 2 ^ k' := by omega
    rw [ea, hk2] at hiN
    rw [eb, hk2] at hjN
    have hi2 : 2 * s + 1 < 2 * (2 * m + 1) :=
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ k') (by linarith)
    have hj2 : 2 * r + 1 < 2 * (2 * m + 1) :=
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ k') (by linarith)
    have es : 2 * s + 1 = 2 * m + 1 :=
      Nat.eq_of_dvd_of_lt_two_mul (by omega) (consA hb) hi2
    have er : 2 * r + 1 = 2 * m + 1 :=
      Nat.eq_of_dvd_of_lt_two_mul (by omega) (consB ha) hj2
    rw [ea, eb, es, er, hk2]
    exact ⟨by ring, by ring⟩
  · exact absurd hjN (large hb (consB ha))
  · exact absurd hiN (large ha (consA hb))
  · have ei : 2 ^ a * (2 * s + 1) = 2 ^ k * (2 ^ (a - k) * (2 * s + 1)) := by
      rw [← mul_assoc, ← pow_add, show k + (a - k) = a by omega]
    have ej : 2 ^ b * (2 * r + 1) = 2 ^ k * (2 ^ (b - k) * (2 * r + 1)) := by
      rw [← mul_assoc, ← pow_add, show k + (b - k) = b by omega]
    rw [ei] at hiN
    rw [ej] at hjN
    have hdiv := pow_gcd_dvd hX hY hs
    have hc : IsCoprime (h ^ (2 * 2 ^ k)) ((X + 1) ^ (2 ^ k - 1) * X ^ (2 ^ k - 1)) :=
      (hcY.pow_right.mul_right hcX.pow_right).pow_left
    have e : fib (X + 1) (2 ^ a * (2 * s + 1)) * fib (X : (ZMod 2)[X]) (2 ^ b * (2 * r + 1))
        = (fib (X + 1) (2 ^ (a - k) * (2 * s + 1)) * fib X (2 ^ (b - k) * (2 * r + 1))) ^ 2 ^ k
          * ((X + 1) ^ (2 ^ k - 1) * X ^ (2 ^ k - 1)) := by
      rw [ei, ej, fib_two_pow_mul (X + 1) k, fib_two_pow_mul X k]
      ring
    have h2 : (h ^ 2) ^ 2 ^ k ∣ (fib (X + 1) (2 ^ (a - k) * (2 * s + 1))
        * fib X (2 ^ (b - k) * (2 * r + 1))) ^ 2 ^ k := by
      rw [← pow_mul]
      rw [e] at hdiv
      exact hc.dvd_of_dvd_mul_right hdiv
    have h3 := (IsIntegrallyClosed.pow_dvd_pow_iff (by positivity)).mp h2
    exact absurd (sol_of_sq_gcd_dvd hB h3)
      (H _ _ (Nat.mul_pos (by positivity) (by omega)) (Nat.lt_of_mul_lt_mul_left hiN)
        (Nat.mul_pos (by positivity) (by omega)) (Nat.lt_of_mul_lt_mul_left hjN))

end LightsOut

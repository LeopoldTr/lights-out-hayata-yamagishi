import LightsOut.Conjecture44

/-!
# Lights Out: Conjecture 4.2 of Hayata–Yamagishi is true

Y. Hayata, M. Yamagishi, *On weight-one solvable configurations of the Lights Out puzzle*,
Involve 12:4 (2019) 713–720, Conjecture 4.2: "Let `n ≥ 2`. We have `A_1(n) ≤ 1` if and only
if `A_1(2n + 1) ≤ 1`."

Proof, the one of Proposition 4.5 of the paper starting from Conjecture 4.4: let `d` be the odd
part of `n + 1`, which is also the odd part of `2n + 2`. On a grid of odd side the central cell
is solvable, so `A_1 ≤ 1` is equivalent to `A_1 = 1`, that is `d > 1` and `A_1(d − 1) = 0` by
4.4. On a grid of even side, reversing the rows swaps the solvable cells in pairs, so
`A_1 ≠ 1`, and `d = n + 1`.
-/

namespace LightsOut

open Polynomial

/-- On a grid of odd side, the central cell is solvable. -/
lemma one_le_A1_of_odd {n : ℕ} (h : Odd n) : 1 ≤ A1 n := by
  obtain ⟨r, rfl⟩ := h
  have := A1_ne_zero (solvable_centre (n := 2 * r + 1) (M := r + 1) (by omega) (by omega)
    (by omega) (by omega))
  omega

/-- On a grid of even side, solvable cells come in pairs: row `i` and the reversed row. -/
lemma A1_ne_one_of_even {n : ℕ} (h : Even n) : A1 n ≠ 1 := by
  obtain ⟨r, hr⟩ := h
  intro h1
  rw [A1, Nat.card_eq_one_iff_unique] at h1
  obtain ⟨hsub, ⟨⟨⟨i, j⟩, hp⟩⟩⟩ := h1
  have hi := i.isLt
  have hs := (solvable_iff_sol i j).mp hp
  have hrev := mem_reverse ((i : ℕ) + 1) (n - 1 - i) (fib (X : (ZMod 2)[X]) (j + 1))
  rw [show n - 1 - (i : ℕ) + (i + 1) + 1 = n + 1 by omega] at hrev
  have hp' : Solvable n (Pi.single ((⟨n - 1 - i, by omega⟩, j) : Fin n × Fin n) 1) := by
    rw [solvable_iff_sol]
    exact hrev.mp hs
  have e : (i : ℕ) = n - 1 - i :=
    congrArg (fun p : {p : Fin n × Fin n // Solvable n (Pi.single p 1)} => (p.1.1 : ℕ))
      (hsub.elim ⟨(i, j), hp⟩ ⟨_, hp'⟩)
  omega

/-- **Conjecture 4.2 of Hayata–Yamagishi.** For `n ≥ 2`, `A_1(n) ≤ 1` if and only if
`A_1(2n + 1) ≤ 1`. -/
theorem conjecture42_true (n : ℕ) (hn : 2 ≤ n) : A1 n ≤ 1 ↔ A1 (2 * n + 1) ≤ 1 := by
  obtain ⟨k, d, hd, hN⟩ := Nat.exists_eq_two_pow_mul_odd (show n + 1 ≠ 0 by omega)
  have hN2 : 2 * n + 1 + 1 = 2 ^ (k + 1) * d := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, hN, pow_succ]
    ring
  have h2 : A1 (2 * n + 1) ≤ 1 ↔ 1 < d ∧ A1 (d - 1) = 0 := by
    rw [← A1_eq_one_iff (k := k + 1) (by omega) hd (by omega) hN2]
    have := one_le_A1_of_odd (n := 2 * n + 1) ⟨n, rfl⟩
    omega
  rw [h2]
  rcases Nat.even_or_odd n with he | ho
  · have hk : k = 0 := by
      by_contra hk
      have h2n : 2 ∣ n + 1 := hN ▸ Dvd.dvd.mul_right (dvd_pow_self 2 hk) d
      obtain ⟨r, hr⟩ := he
      omega
    rw [hk, pow_zero, one_mul] at hN
    rw [show d - 1 = n by omega]
    have := A1_ne_one_of_even he
    constructor
    · intro h
      exact ⟨by omega, by omega⟩
    · rintro ⟨-, h⟩
      omega
  · rw [← A1_eq_one_iff (one_le_of_odd ho hd hN) hd hn hN]
    have := one_le_A1_of_odd ho
    omega

end LightsOut

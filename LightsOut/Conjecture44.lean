import LightsOut.CentreOnly

/-!
# Lights Out: Conjecture 4.4 of Hayata–Yamagishi is true

Y. Hayata, M. Yamagishi, *On weight-one solvable configurations of the Lights Out puzzle*,
Involve 12:4 (2019) 713–720, Conjecture 4.4: "Let `n ≥ 3` be odd and let `d` be the maximal
odd divisor of `n + 1`. Then we have `A_1(n) = 1` if and only if `d > 1` and `A_1(d − 1) = 0`."

`conjecture44_true` is this statement, with "`d` the maximal odd divisor of `n + 1`" written out
word for word. Since `d > 1` is required together with `A1 (d - 1) = 0`, the truncated
subtraction changes nothing. `A1_eq_one_iff` is the same with `n + 1 = 2 ^ k * d`.

Proof: polynomial criterion (`solvable_iff_sol`). The central cell is always solvable
(`sol_centre`). If `d = 1`, every cell is solvable (`sol_two_pow`). A solvable cell of the grid
of side `d - 1` gives one, away from the centre, on the grid of side `n` (`sol_two_pow_mul`).
And if the grid of side `d - 1` has none, the grid of side `n` only has the centre
(`centre_only`).
-/

namespace LightsOut

lemma noSol_of_A1 {d : ℕ} (hd : 1 ≤ d) (h : A1 (d - 1) = 0) : NoSol d := by
  intro i j hi hid hj hjd hs
  refine A1_eq_zero_iff.mp h (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩)
    ((solvable_iff_sol _ _).mpr ?_)
  change Sol (d - 1 + 1) (i - 1 + 1) (j - 1 + 1)
  rwa [Nat.sub_add_cancel hd, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]

lemma A1_of_noSol {d : ℕ} (hd : 1 ≤ d) (h : NoSol d) : A1 (d - 1) = 0 := by
  refine A1_eq_zero_iff.mpr ?_
  rintro ⟨i, j⟩ hr
  have hs := (solvable_iff_sol i j).mp hr
  rw [Nat.sub_add_cancel hd] at hs
  have hi := i.isLt
  have hj := j.isLt
  exact h _ _ (by omega) (by omega) (by omega) (by omega) hs

/-- The central cell of a grid of odd side `n = 2 * M - 1` is solvable. -/
lemma solvable_centre {n M : ℕ} (hM : 1 ≤ M) (hn : n + 1 = 2 * M) (h1 h2 : M - 1 < n) :
    Solvable n (Pi.single ((⟨M - 1, h1⟩, ⟨M - 1, h2⟩) : Fin n × Fin n) 1) := by
  rw [solvable_iff_sol]
  change Sol (n + 1) (M - 1 + 1) (M - 1 + 1)
  rw [hn, Nat.sub_add_cancel hM]
  exact sol_centre M

/-- Conjecture 4.4, with `n + 1 = 2 ^ k * d`, `k ≥ 1`, `d` odd. -/
theorem A1_eq_one_iff {k d n : ℕ} (hk : 1 ≤ k) (hd : Odd d) (hn : 2 ≤ n)
    (hN : n + 1 = 2 ^ k * d) : A1 n = 1 ↔ 1 < d ∧ A1 (d - 1) = 0 := by
  obtain ⟨m, rfl⟩ := hd
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ k' * (2 * m + 1) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.mul_pos (by positivity) (by omega)
  have hNM : n + 1 = 2 * M := by rw [hN, hM, pow_succ]; ring
  have hcentre := solvable_centre hM1 hNM (by omega) (by omega)
  rw [A1, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hsub, -⟩
    have uniq : ∀ p : Fin n × Fin n, Solvable n (Pi.single p 1) →
        p = (⟨M - 1, by omega⟩, ⟨M - 1, by omega⟩) := fun p hp =>
      congrArg Subtype.val (hsub.elim ⟨p, hp⟩ ⟨_, hcentre⟩)
    refine ⟨?_, ?_⟩
    · by_contra hd1
      have hm0 : m = 0 := by omega
      subst hm0
      rw [show 2 * 0 + 1 = 1 by norm_num, mul_one] at hN
      have h0 : Solvable n (Pi.single ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin n × Fin n) 1) := by
        rw [solvable_iff_sol, hN]
        exact sol_two_pow _ _ _
      have h1 : Solvable n (Pi.single ((⟨1, by omega⟩, ⟨0, by omega⟩) : Fin n × Fin n) 1) := by
        rw [solvable_iff_sol, hN]
        exact sol_two_pow _ _ _
      have e0 : 0 = M - 1 := congrArg (fun p : Fin n × Fin n => (p.1 : ℕ)) (uniq _ h0)
      have e1 : 1 = M - 1 := congrArg (fun p : Fin n × Fin n => (p.1 : ℕ)) (uniq _ h1)
      omega
    · refine A1_of_noSol (by omega) ?_
      intro i j hi hid hj hjd hs
      have hs' := sol_two_pow_mul (k' + 1) _ i j hs
      rw [← hN] at hs'
      have hqi : 1 ≤ 2 ^ (k' + 1) * i := Nat.mul_pos (by positivity) hi
      have hqj : 1 ≤ 2 ^ (k' + 1) * j := Nat.mul_pos (by positivity) hj
      have hqi2 : 2 ^ (k' + 1) * i < n + 1 := by
        rw [hN]; exact Nat.mul_lt_mul_of_pos_left hid (by positivity)
      have hqj2 : 2 ^ (k' + 1) * j < n + 1 := by
        rw [hN]; exact Nat.mul_lt_mul_of_pos_left hjd (by positivity)
      have hres : Solvable n (Pi.single ((⟨2 ^ (k' + 1) * i - 1, by omega⟩,
          ⟨2 ^ (k' + 1) * j - 1, by omega⟩) : Fin n × Fin n) 1) := by
        rw [solvable_iff_sol]
        change Sol (n + 1) (2 ^ (k' + 1) * i - 1 + 1) (2 ^ (k' + 1) * j - 1 + 1)
        rwa [Nat.sub_add_cancel hqi, Nat.sub_add_cancel hqj]
      have e1 : 2 ^ (k' + 1) * i - 1 = M - 1 :=
        congrArg (fun p : Fin n × Fin n => (p.1 : ℕ)) (uniq _ hres)
      have e2 : 2 ^ k' * (2 * i) = 2 ^ k' * (2 * m + 1) := by
        rw [← hM, ← show 2 ^ (k' + 1) * i = M by omega, pow_succ]
        ring
      have := Nat.eq_of_mul_eq_mul_left (by positivity) e2
      omega
  · rintro ⟨hd1, hA⟩
    have H := noSol_of_A1 (by omega) hA
    have key : ∀ i j : Fin n, Solvable n (Pi.single (i, j) 1) →
        (i : ℕ) + 1 = M ∧ (j : ℕ) + 1 = M := by
      intro i j hp
      have hi := i.isLt
      have hj := j.isLt
      have hs := (solvable_iff_sol i j).mp hp
      rw [hN] at hs
      have := centre_only (k := k' + 1) (by omega) (by omega) H (by omega)
        (by rw [← hN]; omega) (by omega) (by rw [← hN]; omega) hs
      rw [← hN] at this
      omega
    refine ⟨⟨?_⟩, ⟨⟨_, hcentre⟩⟩⟩
    rintro ⟨⟨i, j⟩, hp⟩ ⟨⟨i', j'⟩, hp'⟩
    obtain ⟨h1, h2⟩ := key i j hp
    obtain ⟨h3, h4⟩ := key i' j' hp'
    exact Subtype.ext (Prod.ext (Fin.ext (show (i : ℕ) = i' by omega))
      (Fin.ext (show (j : ℕ) = j' by omega)))

/-- If `n` and `d` are odd and `n + 1 = 2 ^ k * d`, then `k ≥ 1`. -/
lemma one_le_of_odd {n k d : ℕ} (hn : Odd n) (hd : Odd d) (hN : n + 1 = 2 ^ k * d) : 1 ≤ k := by
  by_contra hk
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hd
  rw [show k = 0 by omega, pow_zero, one_mul] at hN
  omega

/-- **Conjecture 4.4 of Hayata–Yamagishi.** Let `n ≥ 3` be odd and let `d` be the maximal odd
divisor of `n + 1`. Then `A_1(n) = 1` if and only if `d > 1` and `A_1(d − 1) = 0`. -/
theorem conjecture44_true (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) (d : ℕ) (hd : Odd d)
    (hdvd : d ∣ n + 1) (hmax : ∀ e : ℕ, Odd e → e ∣ n + 1 → e ≤ d) :
    A1 n = 1 ↔ 1 < d ∧ A1 (d - 1) = 0 := by
  obtain ⟨k, d', hd', hN⟩ := Nat.exists_eq_two_pow_mul_odd (show n + 1 ≠ 0 by omega)
  have h1 : d ∣ d' := by
    rw [hN] at hdvd
    exact (Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hd)).dvd_of_dvd_mul_left hdvd
  have e : d = d' :=
    le_antisymm (Nat.le_of_dvd hd'.pos h1) (hmax d' hd' ⟨2 ^ k, by rw [hN]; ring⟩)
  subst e
  exact A1_eq_one_iff (one_le_of_odd hodd hd hN) hd (by omega) hN

end LightsOut

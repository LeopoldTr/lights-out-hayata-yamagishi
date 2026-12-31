import LightsOut.Criterion
import LightsOut.Arithmetic

/-!
# Lights Out: consequences of the polynomial criterion

With `Sol N i j` (solvability criterion for the cell `(i, j)` on the grid of side `N - 1`):
* `sol_two_pow`: for `N = 2 ^ k`, every cell is solvable;
* `sol_two_pow_mul`: if `(i, j)` is solvable for `N = d`, then `(2 ^ k * i, 2 ^ k * j)` is
  solvable for `N = 2 ^ k * d`;
* `sol_centre`: for `N = 2 * M`, the central cell `(M, M)` is solvable;
* `dvd_of_gcd_dvd_X`, `dvd_of_gcd_dvd_Y`: if no cell is solvable for `N = d` (`d > 1` odd) and
  the gcd `h` of the square roots of `fib X d` and `fib (X + 1) d` divides the square root of
  `fib X e` or of `fib (X + 1) e` (`e` odd), then `d` divides `e`.
-/

namespace LightsOut

open Polynomial

lemma isCoprime_X_Y : IsCoprime (X : (ZMod 2)[X]) (X + 1) := ⟨-1, 1, by ring⟩

lemma mem_idealN_of_isCoprime {N : ℕ} (h : IsCoprime (fib (X : (ZMod 2)[X]) N) (fib (X + 1) N))
    (w : (ZMod 2)[X]) : w ∈ idealN N := by
  obtain ⟨u, v, huv⟩ := h
  exact Ideal.mem_span_pair.mpr ⟨w * u, w * v, by linear_combination w * huv⟩

/-- For `N = 2 ^ k`, every cell is solvable. -/
theorem sol_two_pow (k i j : ℕ) : Sol (2 ^ k) i j := by
  refine mem_idealN_of_isCoprime ?_ _
  have hX := fib_two_pow_mul (X : (ZMod 2)[X]) k 1
  have hY := fib_two_pow_mul (X + 1 : (ZMod 2)[X]) k 1
  rw [mul_one, fib_one, one_pow, mul_one] at hX hY
  rw [hX, hY]
  exact isCoprime_X_Y.pow

/-- If `(i, j)` is solvable for `N = d`, then `(2 ^ k * i, 2 ^ k * j)` is solvable for
`N = 2 ^ k * d`. -/
theorem sol_two_pow_mul (k d i j : ℕ) (h : Sol d i j) :
    Sol (2 ^ k * d) (2 ^ k * i) (2 ^ k * j) := by
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp h
  have hq := congrArg (fun w => w ^ 2 ^ k) huv
  simp only [add_pow_char_pow, mul_pow] at hq
  rw [Sol, idealN, fib_two_pow_mul, fib_two_pow_mul, fib_two_pow_mul, fib_two_pow_mul]
  refine Ideal.mem_span_pair.mpr
    ⟨u ^ 2 ^ k * (X + 1) ^ (2 ^ k - 1), v ^ 2 ^ k * X ^ (2 ^ k - 1), ?_⟩
  linear_combination (X ^ (2 ^ k - 1) * (X + 1) ^ (2 ^ k - 1)) * hq

/-- For `N = 2 * M`, the central cell is solvable. -/
theorem sol_centre (M : ℕ) : Sol (2 * M) M M := by
  have h := mul_mem_span_centre (fib X M) (fib (X + 1) M)
  rw [Sol, idealN, fib_two_mul, fib_two_mul, mul_comm (fib (X + 1) M)]
  exact h

/-- A gcd `h` of the square roots of `fib X d` and `fib (X + 1) d`, for `d = 2 * m + 1`. -/
lemma exists_gcd (m : ℕ) : ∃ h : (ZMod 2)[X], h ∣ sqrtFib X m ∧ h ∣ sqrtFib (X + 1) m ∧
    ∃ u v, h = u * sqrtFib X m + v * sqrtFib (X + 1) m := by
  classical
  refine ⟨EuclideanDomain.gcd (sqrtFib X m) (sqrtFib (X + 1) m), EuclideanDomain.gcd_dvd_left _ _,
    EuclideanDomain.gcd_dvd_right _ _, EuclideanDomain.gcdA (sqrtFib X m) (sqrtFib (X + 1) m),
    EuclideanDomain.gcdB (sqrtFib X m) (sqrtFib (X + 1) m), ?_⟩
  rw [EuclideanDomain.gcd_eq_gcd_ab]
  ring

/-- A divisor of the square root of `fib x (2 * m + 1)` is coprime to `x`. -/
lemma isCoprime_of_dvd_sqrtFib {m : ℕ} {h x : (ZMod 2)[X]} (hx : h ∣ sqrtFib x m) :
    IsCoprime h x := by
  have h1 : IsCoprime (sqrtFib x m ^ 2) x := sqrtFib_sq x m ▸ isCoprime_fib_odd x m
  exact ((IsCoprime.pow_left_iff two_pos).mp h1).of_isCoprime_of_dvd_left hx

section Gcd

variable {m : ℕ} {h : (ZMod 2)[X]} (hX : h ∣ sqrtFib X m) (hY : h ∣ sqrtFib (X + 1) m)

include hX hY in
/-- Every element of the ideal for `N = 2 ^ k * d` is divisible by `h ^ (2 * 2 ^ k)`. -/
lemma pow_gcd_dvd {k : ℕ} {w : (ZMod 2)[X]} (hw : w ∈ idealN (2 ^ k * (2 * m + 1))) :
    h ^ (2 * 2 ^ k) ∣ w := by
  have key : ∀ x : (ZMod 2)[X], h ∣ sqrtFib x m →
      h ^ (2 * 2 ^ k) ∣ fib x (2 ^ k * (2 * m + 1)) := by
    intro x hx
    rw [fib_two_pow_mul, ← sqrtFib_sq, ← pow_mul]
    exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hx _) _
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hw
  exact dvd_add (Dvd.dvd.mul_left (key X hX) _) (Dvd.dvd.mul_left (key (X + 1) hY) _)

/-- If `h²` divides the product, the cell is solvable for `N = d`. -/
lemma sol_of_sq_gcd_dvd (hB : ∃ u v, h = u * sqrtFib X m + v * sqrtFib (X + 1) m) {i j : ℕ}
    (hd : h ^ 2 ∣ fib (X + 1) i * fib (X : (ZMod 2)[X]) j) : Sol (2 * m + 1) i j := by
  obtain ⟨u, v, rfl⟩ := hB
  obtain ⟨c, hc⟩ := hd
  rw [Sol, hc, CharTwo.add_sq, mul_pow, mul_pow, sqrtFib_sq, sqrtFib_sq]
  exact Ideal.mul_mem_right _ _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (fibX_mem _))
    (Ideal.mul_mem_left _ _ (fibY_mem _)))

end Gcd

/-- The hypothesis `A_1(d - 1) = 0`, for `d = 2 * m + 1`: no cell is solvable. -/
def NoSol (d : ℕ) : Prop := ∀ i j, 1 ≤ i → i < d → 1 ≤ j → j < d → ¬Sol d i j

/-- If `h` divides the square roots of `fib x d` and of `fib x e` (`d`, `e` odd) and `d` does
not divide `e`, then `h²` divides `fib x e'` for some `e'` between `1` and `d - 1`. -/
lemma exists_sq_dvd_fib_lt {m r : ℕ} {h x : (ZMod 2)[X]} (hm : h ∣ sqrtFib x m)
    (hr : h ∣ sqrtFib x r) (hnd : ¬2 * m + 1 ∣ 2 * r + 1) :
    ∃ e, 0 < e ∧ e < 2 * m + 1 ∧ h ^ 2 ∣ fib x e := by
  have h1 : h ^ 2 ∣ fib x (2 * r + 1) := sqrtFib_sq x r ▸ pow_dvd_pow_of_dvd hr 2
  have h2 : h ^ 2 ∣ fib x (2 * m + 1) := sqrtFib_sq x m ▸ pow_dvd_pow_of_dvd hm 2
  refine ⟨_, Nat.gcd_pos_of_pos_left _ (by omega), lt_of_le_of_ne
    (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) fun e => hnd ?_, dvd_fib_gcd h1 h2⟩
  exact e ▸ Nat.gcd_dvd_left _ _

section Rank

variable {m : ℕ} {h : (ZMod 2)[X]}
  (hB : ∃ u v, h = u * sqrtFib X m + v * sqrtFib (X + 1) m) (hm : 1 ≤ m)
  (H : NoSol (2 * m + 1))

include hB hm H in
/-- If `h` divides the square root of `fib X (2 * r + 1)`, then `d` divides `2 * r + 1`. -/
lemma dvd_of_gcd_dvd_X (hX : h ∣ sqrtFib X m) {r : ℕ} (hr : h ∣ sqrtFib X r) :
    2 * m + 1 ∣ 2 * r + 1 := by
  by_contra hnd
  obtain ⟨e, he0, hlt, hd⟩ := exists_sq_dvd_fib_lt hX hr hnd
  exact H 1 e le_rfl (by omega) he0 hlt (sol_of_sq_gcd_dvd hB (by rwa [fib_one, one_mul]))

include hB hm H in
/-- If `h` divides the square root of `fib (X + 1) (2 * r + 1)`, then `d` divides
`2 * r + 1`. -/
lemma dvd_of_gcd_dvd_Y (hY : h ∣ sqrtFib (X + 1) m) {r : ℕ} (hr : h ∣ sqrtFib (X + 1) r) :
    2 * m + 1 ∣ 2 * r + 1 := by
  by_contra hnd
  obtain ⟨e, he0, hlt, hd⟩ := exists_sq_dvd_fib_lt hY hr hnd
  exact H e 1 he0 hlt le_rfl (by omega) (sol_of_sq_gcd_dvd hB (by rwa [fib_one, mul_one]))

end Rank

end LightsOut

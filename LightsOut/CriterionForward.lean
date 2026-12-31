import LightsOut.Solvable
import LightsOut.Fibonacci

/-!
# Lights Out: from a solution to a polynomial identity

To a row `r` of the `n × n` grid we attach the polynomial `∑ r b * fib X b` over `ZMod 2`.
Replacing each cell by the sum of its two neighbours in the row then amounts to multiplying by
`X`, modulo `fib X (n + 1)`. So the successive rows of a solution for the cell `(i, j)` follow a
Fibonacci recurrence in `X + 1`, with a source term on row `i`, and row `n + 1` is zero: this is
the identity `criterion_of_solvable`.
-/

namespace LightsOut

open Polynomial Finset Matrix

/-- The polynomial `∑ r b * fib X b` of a row `r`, over the cells `1, …, n`. -/
noncomputable def rowPoly (n : ℕ) (r : ℕ → ZMod 2) : (ZMod 2)[X] :=
  ∑ b ∈ range n, C (r (b + 1)) * fib X (b + 1)

/-- Multiplying the polynomial of a row by `X` replaces each cell by the sum of its two
neighbours, up to a multiple of `fib X (n + 1)`. -/
lemma X_mul_rowPoly (n : ℕ) (r : ℕ → ZMod 2) (h0 : r 0 = 0) (hn : r (n + 1) = 0) :
    X * rowPoly n r
      = ∑ b ∈ range n, C (r b + r (b + 2)) * fib X (b + 1) + C (r n) * fib X (n + 1) := by
  have h1 := sum_range_succ (fun b => C (r b) * fib (X : (ZMod 2)[X]) (b + 1)) n
  have h1' := sum_range_succ' (fun b => C (r b) * fib (X : (ZMod 2)[X]) (b + 1)) n
  have h2 := sum_range_succ (fun b => C (r (b + 1)) * fib (X : (ZMod 2)[X]) b) n
  have h2' := sum_range_succ' (fun b => C (r (b + 1)) * fib (X : (ZMod 2)[X]) b) n
  simp only [h0, hn, map_zero, zero_mul, add_zero, fib_zero, mul_zero, zero_add] at h1 h1' h2 h2'
  have key : ∀ b, X * (C (r (b + 1)) * fib (X : (ZMod 2)[X]) (b + 1))
      = C (r (b + 1)) * fib X (b + 1 + 1) + C (r (b + 1)) * fib X b := by
    intro b
    rw [show b + 1 + 1 = b + 2 by ring, fib_add_two]
    linear_combination CharTwo.add_self_eq_zero (-(C (r (b + 1)) * fib (X : (ZMod 2)[X]) b))
  rw [rowPoly, mul_sum]
  simp_rw [key, map_add, add_mul]
  rw [sum_add_distrib, sum_add_distrib]
  linear_combination h1'.symm.trans h1 + h2.symm.trans h2'

lemma rowPoly_zero (n : ℕ) (r : ℕ → ZMod 2) (h : ∀ b, r b = 0) : rowPoly n r = 0 := by
  simp [rowPoly, h]

/-- From a solution for the cell `(i, j)` to an identity between polynomials. -/
theorem criterion_of_solvable {n : ℕ} (i j : Fin n) (h : Solvable n (Pi.single (i, j) 1)) :
    ∃ c t : (ZMod 2)[X],
      fib (X + 1) (n + 1) * c + fib (X + 1) (n - i) * fib X (j + 1) = fib X (n + 1) * t := by
  obtain ⟨y, hy⟩ := h
  have hy' : toggle n *ᵥ y = Pi.single (i, j) 1 := hy
  have hE : ZeroBorder n (ofGrid y) := zeroBorder_ofGrid y
  obtain ⟨hE1, hE2, hE3, hE4⟩ := hE
  set p : ℕ → (ZMod 2)[X] := fun a => rowPoly n (ofGrid y a) with hp
  have hp0 : p 0 = 0 := rowPoly_zero n _ hE1
  have hpN : p (n + 1) = 0 := rowPoly_zero n _ hE2
  have defect : ∀ a ∈ range n, p (a + 2) - (X + 1) * p (a + 1) - p a
      = (if a = i then fib X (j + 1) else 0) + C (ofGrid y (a + 1) n) * fib X (n + 1) := by
    intro a ha
    rw [mem_range] at ha
    have hX := X_mul_rowPoly n (ofGrid y (a + 1)) (hE3 _) (hE4 _)
    have hcase : ∀ b ∈ range n,
        C (ofGrid y (a + 2) (b + 1) + ofGrid y (a + 1) (b + 1) + ofGrid y a (b + 1)
            + (ofGrid y (a + 1) b + ofGrid y (a + 1) (b + 2))) * fib (X : (ZMod 2)[X]) (b + 1)
          = if b = j then (if a = i then fib X (j + 1) else 0) else 0 := by
      intro b hb
      rw [mem_range] at hb
      have eq := toggle_mulVec_toGrid ⟨hE1, hE2, hE3, hE4⟩ ⟨a, ha⟩ ⟨b, hb⟩
      rw [toGrid_ofGrid, hy', Pi.single_apply] at eq
      have : ofGrid y (a + 2) (b + 1) + ofGrid y (a + 1) (b + 1) + ofGrid y a (b + 1)
          + (ofGrid y (a + 1) b + ofGrid y (a + 1) (b + 2))
          = if ((⟨a, ha⟩, ⟨b, hb⟩) : Fin n × Fin n) = (i, j) then 1 else 0 := by
        rw [eq]
        ring
      rw [this]
      by_cases hbj : b = j
      · by_cases hai : a = i
        · rw [ite_eq_left (Prod.ext (Fin.ext hai) (Fin.ext hbj)), ite_eq_left hbj,
            ite_eq_left hai, hbj]
          simp
        · rw [ite_eq_right fun h => hai (congrArg (fun q => (q.1 : ℕ)) h), ite_eq_left hbj,
            ite_eq_right hai]
          simp
      · rw [ite_eq_right fun h => hbj (congrArg (fun q => (q.2 : ℕ)) h), ite_eq_right hbj]
        simp
    have hsum : ∑ b ∈ range n,
        C (ofGrid y (a + 2) (b + 1) + ofGrid y (a + 1) (b + 1) + ofGrid y a (b + 1)
            + (ofGrid y (a + 1) b + ofGrid y (a + 1) (b + 2))) * fib (X : (ZMod 2)[X]) (b + 1)
          = if a = i then fib X (j + 1) else 0 := by
      rw [sum_congr rfl hcase, sum_ite_eq' (range n) (j : ℕ)]
      simp [j.isLt]
    simp only [map_add, add_mul, sum_add_distrib] at hsum hX
    simp only [hp, rowPoly]
    simp only [rowPoly] at hX
    linear_combination hsum - hX - CharTwo.add_self_eq_zero (
      ∑ b ∈ range n, C (ofGrid y (a + 1) (b + 1))
      * fib (X : (ZMod 2)[X]) (b + 1) + ∑ b ∈ range n, C (ofGrid y a (b + 1))
      * fib (X : (ZMod 2)[X]) (b + 1) + ∑ b ∈ range n, C (ofGrid y (a + 1) b)
      * fib (X : (ZMod 2)[X]) (b + 1) + ∑ b ∈ range n, C (ofGrid y (a + 1) (b + 2))
      * fib (X : (ZMod 2)[X]) (b + 1) + C (ofGrid y (a + 1) n) * fib X (n + 1))
  have hS := seq_eq (X + 1 : (ZMod 2)[X]) p n
  rw [hpN, hp0, mul_zero, add_zero, sum_congr rfl fun a ha => by rw [defect a ha]] at hS
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero] at hS
  rw [sum_ite_eq' (range n) (i : ℕ)] at hS
  simp only [mem_range, i.isLt, ite_true] at hS
  refine ⟨p 1, ∑ a ∈ range n, fib (X + 1) (n - a) * C (ofGrid y (a + 1) n), ?_⟩
  rw [mul_sum]
  have : ∀ a, fib (X + 1 : (ZMod 2)[X]) (n - a) * (C (ofGrid y (a + 1) n) * fib X (n + 1))
      = fib X (n + 1) * (fib (X + 1) (n - a) * C (ofGrid y (a + 1) n)) := fun a => by ring
  simp_rw [this] at hS
  linear_combination -hS - CharTwo.add_self_eq_zero (∑ a ∈ range n, fib (X : (ZMod 2)[X]) (n + 1)
    * (fib (X + 1) (n - a) * C (ofGrid y (a + 1) n)))

end LightsOut

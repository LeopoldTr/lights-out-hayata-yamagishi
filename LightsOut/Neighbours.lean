import LightsOut.Defs

/-!
# Lights Out: what `A + 1` does to a cell

A configuration of the `n × n` grid is seen as a function `E : ℕ → ℕ → ZMod 2` on the square
`[1, n] × [1, n]`, zero on the border (indices `0` and `n + 1`). The cell `(i, j)` of the grid is
`E (i + 1) (j + 1)`. Then `A + 1` sends a cell to the sum of itself and its four neighbours, with
no special case on the border.
-/

namespace LightsOut

open SimpleGraph Matrix

/-- `E` is zero on the border of the square `[1, n] × [1, n]`. -/
def ZeroBorder (n : ℕ) (E : ℕ → ℕ → ZMod 2) : Prop :=
  (∀ b, E 0 b = 0) ∧ (∀ b, E (n + 1) b = 0) ∧ (∀ a, E a 0 = 0) ∧ ∀ a, E a (n + 1) = 0

/-- The configuration of the grid given by `E`. -/
def toGrid (n : ℕ) (E : ℕ → ℕ → ZMod 2) : Fin n × Fin n → ZMod 2 :=
  fun p => E (p.1 + 1) (p.2 + 1)

/-- Extension by zero of a configuration of the grid. -/
def ofGrid {n : ℕ} (x : Fin n × Fin n → ZMod 2) : ℕ → ℕ → ZMod 2 :=
  fun a b => if h : (0 < a ∧ a ≤ n) ∧ 0 < b ∧ b ≤ n then
    x (⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩) else 0

lemma toGrid_ofGrid {n : ℕ} (x : Fin n × Fin n → ZMod 2) : toGrid n (ofGrid x) = x := by
  funext ⟨i, j⟩
  have hi := i.isLt
  have hj := j.isLt
  simp [toGrid, ofGrid, show (i : ℕ) + 1 ≤ n by omega, show (j : ℕ) + 1 ≤ n by omega]

lemma zeroBorder_ofGrid {n : ℕ} (x : Fin n × Fin n → ZMod 2) : ZeroBorder n (ofGrid x) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a <;> simp [ofGrid]

lemma toggle_transpose (n : ℕ) : (toggle n)ᵀ = toggle n := by
  simp [toggle, transpose_add]

/-- Sum over the neighbours of a vertex of the path. -/
lemma sum_path (n : ℕ) (f : ℕ → ZMod 2) (h0 : f 0 = 0) (hn : f (n + 1) = 0) (i : Fin n) :
    (∑ k : Fin n, if (pathGraph n).Adj i k then f (k + 1) else 0) = f i + f (i + 2) := by
  have hi := i.isLt
  have split : ∀ k : Fin n, (if (pathGraph n).Adj i k then f (k + 1) else 0)
      = (if (i : ℕ) + 1 = k then f (k + 1) else 0)
        + (if (k : ℕ) + 1 = i then f (k + 1) else 0) := by
    intro k
    simp only [pathGraph_adj]
    split_ifs <;> first | omega | simp
  simp_rw [split]
  rw [Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun k => if (i : ℕ) + 1 = k then f (k + 1) else 0) n,
    Fin.sum_univ_eq_sum_range (fun k => if k + 1 = (i : ℕ) then f (k + 1) else 0) n,
    Finset.sum_ite_eq, add_comm]
  congr 1
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · rw [h, h0]
      exact Finset.sum_eq_zero fun k _ => by simp
    · have : ∀ k, (if k + 1 = (i : ℕ) then f (k + 1) else 0)
          = if (i : ℕ) - 1 = k then f i else 0 := by
        intro k
        split_ifs with h1 h2 h2
        · rw [h1]
        · omega
        · omega
        · rfl
      simp_rw [this]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range, show (i : ℕ) - 1 < n by omega, ite_true]
  · split_ifs with h
    · rfl
    · rw [Finset.mem_range] at h
      rw [show (i : ℕ) + 2 = n + 1 by omega, hn]

/-- `A + 1` sends a cell to the sum of itself and its four neighbours. -/
theorem toggle_mulVec_toGrid {n : ℕ} {E : ℕ → ℕ → ZMod 2} (hE : ZeroBorder n E) (i j : Fin n) :
    (toggle n *ᵥ toGrid n E) (i, j)
      = E (i + 1) (j + 1) + E i (j + 1) + E (i + 2) (j + 1) + E (i + 1) j + E (i + 1) (j + 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hE
  have key : ∀ k l : Fin n, (grid n).adjMatrix (ZMod 2) (i, j) (k, l) * toGrid n E (k, l)
      = (if j = l then (if (pathGraph n).Adj i k then E (k + 1) (j + 1) else 0) else 0)
        + (if i = k then (if (pathGraph n).Adj j l then E (i + 1) (l + 1) else 0) else 0) := by
    intro k l
    simp only [adjMatrix_apply, boxProd_adj, toGrid]
    by_cases hjl : j = l <;> by_cases hik : i = k
    · subst hjl; subst hik; simp
    · subst hjl; simp [hik]
    · subst hik; simp [hjl]
    · simp [hjl, hik]
  have adj : ((grid n).adjMatrix (ZMod 2) *ᵥ toGrid n E) (i, j)
      = E i (j + 1) + E (i + 2) (j + 1) + (E (i + 1) j + E (i + 1) (j + 2)) := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [key, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact sum_path n (fun a => E a (j + 1)) (h1 _) (h2 _) i
    · rw [Finset.sum_comm]
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact sum_path n (fun b => E (i + 1) b) (h3 _) (h4 _) j
  have : toggle n *ᵥ toGrid n E = (grid n).adjMatrix (ZMod 2) *ᵥ toGrid n E + toGrid n E := by
    unfold toggle
    rw [add_mulVec, one_mulVec]
  rw [this, Pi.add_apply, adj]
  simp only [toGrid]
  ring

end LightsOut

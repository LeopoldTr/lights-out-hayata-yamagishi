import LightsOut.Rows

/-!
# Lights Out: a computable certificate for a nonzero kernel

If the propagation of a first row `v` vanishes on row `n + 1`, the rows form a vector in the
kernel of `A + 1` (`toggle_witness`). A nonzero such `v` shows `d n ≠ 0`
(`d_ne_zero_of_witness`).
-/

namespace LightsOut

open Matrix

lemma d_eq_zero_iff (n : ℕ) :
    d n = 0 ↔ ∀ x : Fin n × Fin n → ZMod 2, toggle n *ᵥ x = 0 → x = 0 := by
  rw [d, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot']
  rfl

/-- The propagation of a first row `v` that vanishes on row `n + 1` is in the kernel. -/
lemma toggle_witness {n v : ℕ} (hm : v &&& rowMask n = v) (h : run n n 0 v = 0) :
    toggle n *ᵥ toGrid n (config (rowSeq n 0 v)) = 0 := by
  have hS : ∀ a, IsRow n (rowSeq n 0 v a) :=
    isRow_rowSeq (isRow_zero n) (isRow_of_and hm)
  have hlast : rowSeq n 0 v (n + 1) = 0 := by rw [← run_eq, h]
  funext ⟨i, j⟩
  rw [toggle_config rfl hlast hS, rowSeq_succ_succ, Nat.xor_self]
  simp [toZ]

/-- A witness: nonzero first row `v`, zero row `n + 1`. -/
theorem d_ne_zero_of_witness (n v : ℕ) (hv : v ≠ 0) (hm : v &&& rowMask n = v)
    (h : run n n 0 v = 0) : d n ≠ 0 := by
  intro hd
  obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero hv
  obtain ⟨hb0, hbn⟩ := isRow_of_and hm b hb
  have hx := congrFun ((d_eq_zero_iff n).mp hd _ (toggle_witness hm h))
    (⟨0, by omega⟩, ⟨b - 1, by omega⟩)
  simp only [toGrid, config, Pi.zero_apply, rowSeq] at hx
  rw [show b - 1 + 1 = b by omega, hb] at hx
  exact one_ne_zero hx

end LightsOut

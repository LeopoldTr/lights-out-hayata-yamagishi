import Mathlib

/-!
# Lights Out on the square grid: definitions

On the `n × n` grid, pressing a cell toggles it together with its edge neighbours. A set of
presses that changes nothing is a vector in the kernel of `A + 1` over `ZMod 2`, where `A` is the
adjacency matrix of the grid. `d n` is the dimension of this kernel.

The notation `d_n` follows W. Boyles, *Resolution to Sutner's Conjecture*, arXiv:2202.09878v3.
-/

namespace LightsOut

open SimpleGraph

/-- The `n × n` grid: vertices are the pairs `(row, column)`, each joined to its edge
neighbours. -/
abbrev grid (n : ℕ) : SimpleGraph (Fin n × Fin n) := pathGraph n □ pathGraph n

instance (n : ℕ) : DecidableRel (grid n).Adj :=
  fun _ _ => decidable_of_iff _ boxProd_adj.symm

/-- The matrix `A + 1` over `ZMod 2`, where `A` is the adjacency matrix of the `n × n` grid.
This is `Δ_n` in the paper of Hayata and Yamagishi. -/
noncomputable def toggle (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 2) :=
  (grid n).adjMatrix (ZMod 2) + 1

/-- Dimension over `ZMod 2` of the kernel of `A + 1` for the `n × n` grid. -/
noncomputable def d (n : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker (toggle n).mulVecLin)

end LightsOut

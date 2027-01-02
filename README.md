# Lights Out: the Hayata–Yamagishi conjectures in Lean 4

The proofs and the code were produced with AI agents (Claude) and checked by Lean. No mathematician has reviewed them.

Lean 4 proofs and kernel-checked counterexamples for the five conjectures of section 4 of
Y. Hayata and M. Yamagishi, *On weight-one solvable configurations of the Lights Out puzzle*,
Involve 12:4 (2019) 713–720.

## The problem

On an `n × n` grid of lights, pressing a cell toggles it and its edge neighbours. A configuration
is *solvable* if some set of presses switches it off: it is in the image of `Δ_n = A + 1` over
**F**₂, where `A` is the adjacency matrix of the grid. `A_1(n)` is the number of cells that are
solvable when lit alone.

For example `A_1(3) = 9` (every single light can be switched off), `A_1(4) = 0` (none can),
`A_1(5) = 5`, and `A_1(9) = 1`: on the `9 × 9` grid only the central light can be switched off
alone. These values are in Table 1 of the paper and are recomputed by `scripts/scan.py`.

## Results

| Paper | Statement, in short | Result | Lean theorem |
|---|---|---|---|
| Conj. 4.1 | `A_1(n) = 0` implies `n + 1 = 2^l ± 1`, `l ≥ 2` | false: `A_1(204) = 0`, `205 = 5 · 41` | [`conjecture41_false`](LightsOut/Conjecture41.lean#L39) |
| Conj. 4.2 | for `n ≥ 2`: `A_1(n) ≤ 1` iff `A_1(2n + 1) ≤ 1` | true | [`conjecture42_true`](LightsOut/Conjecture42.lean#L48) |
| Conj. 4.4 | for odd `n ≥ 3`, `d` the largest odd divisor of `n + 1`: `A_1(n) = 1` iff `d > 1` and `A_1(d − 1) = 0` | true | [`conjecture44_true`](LightsOut/Conjecture44.lean#L128) |
| Conj. 4.6 | for even `n`: `Δ_n` is not bijective iff some divisor `d > 1` of `n + 1` has `A_1(d − 1) = 0` | false at `n = 170` | [`conjecture46_false`](LightsOut/Conjecture46.lean#L78) |
| Conj. 4.7 | describes the solvable cells for even `n` with `Δ_n` not bijective, assuming 4.6 | its conclusion fails at `n = 340` | [`conjecture47_at_340`](LightsOut/Conjecture47.lean#L86) |

About 4.7: the paper states it under the assumption of Conjecture 4.6, which is false, so read
literally it holds vacuously and we do not claim to refute it. What is proved is that at
`n = 340` its hypotheses hold, the equivalence of 4.6 holds for this `n`, and its conclusion is
false: it predicts that the cell `(31, 1)` is solvable, and it is not.

The definitions are short: [`toggle`](LightsOut/Defs.lean#L26),
[`Solvable` and `A1`](LightsOut/Solvable.lean#L24). The entry point is
[`LightsOut/HayataYamagishi.lean`](LightsOut/HayataYamagishi.lean).

## Idea of the proof of 4.4 and 4.2

Let `F_m` be the Fibonacci polynomials over **F**₂ (`F_0 = 0`, `F_1 = 1`,
`F_{m+2} = x F_{m+1} + F_m`) and `N = n + 1`. The cell `(i, j)`, lit alone, is solvable if and
only if `F_i(X + 1) · F_j(X)` is divisible by `gcd(F_N(X), F_N(X + 1))`
([`solvable_iff_sol`](LightsOut/Criterion.lean#L56)). In characteristic 2,
`F_{2m} = x F_m²` and `F_{2m+1} = (F_{m+1} + F_m)²`, and these square roots are squarefree. Write
`N = 2^k d` with `d` odd. The centre always passes the criterion; if `d = 1` every cell does; a
solvable cell for `d` gives one away from the centre for `N`; and if no cell is solvable for
`d > 1`, a count of the exponents of the squarefree factors shows that only the centre is
solvable for `N`. This is 4.4. Then 4.2 follows as in Proposition 4.5 of the paper. The full
argument is in [PROOF.md](PROOF.md).

## What is proved, and what is only computed

- **Proved in Lean for all `n`:** 4.2 and 4.4.
- **Proved in Lean by finite computation:** the counterexamples. The numbers in
  `LightsOut/Data*.lean` (first rows of solutions and of kernel vectors) are produced by
  `scripts/generate_data.py`, but they are not trusted: the Lean kernel propagates each of them
  down the grid and checks it (`decide +kernel`, no `native_decide`).
- **Only computed, not proved in Lean:** how the counterexamples were found, and the following
  bounds, all printed by `python3 scripts/scan.py 400`. For `n ≤ 400`: `204` is the only
  counterexample to 4.1, `170` is the only even `n` where the equivalence of 4.6 fails, and `340`
  is the only even `n` where `Δ_n` is not bijective, the equivalence of 4.6 holds and the
  conclusion of 4.7 fails. Also `A_1(170) = 4` and `A_1(340) = 100`.

Every final theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

Lean guarantees that the formal statements are proved; whether they say what the paper means is for
the reader to judge, and the statements are short.

## Checking it yourself

```
lake exe cache get      # Mathlib binaries
lake build              # compiles everything and prints the axioms of the five theorems
python3 scripts/generate_data.py && git diff --exit-code    # the data files are reproduced
python3 scripts/scan.py 400                                 # the computed bounds, a few seconds
```

Lean `v4.36.0` and Mathlib `v4.36.0` are pinned by `lean-toolchain` and `lake-manifest.json`.
`LightsOut/Check.lean` gathers the `#print axioms` lines and derives two entries of Table 1,
`A_1(9) = 1` and `A_1(19) = 1`, from the theorems.

## Related work

We are not aware of earlier proofs of 4.2 and 4.4, or of earlier counterexamples to 4.1, or of
the failure of the conclusion of 4.7 at `n = 340`. Our search was limited; the main sources we
could not read are listed below.

- **4.6 is half known.** W. Klostermeyer and J. Goldwasser, *Nullspace-primes and Fibonacci
  polynomials*, Fibonacci Quart. 40 (2002) 323–327, list `171` among the nullspace-primes: there
  is a `170 × 170` nullspace matrix and none of size `(m − 1) × (m − 1)` for a proper divisor `m`
  of `171`. So it was already known that `Δ_170` is not bijective while `Δ_{m−1}` is bijective
  for these `m`. The same paper states that `171` is super nullspace-prime; W. Klostermeyer,
  *Prime nullspace matrices and even dominating sets*, arXiv:2610.31475v3 (2026), corrects this
  (a computation credited there to Haobo Ma and Wenlin Zhang).
  What we add is `A_1(170) ≠ 0`, which we have not found stated anywhere.
- **The criterion refines a published one.** The 2002 paper above gives the version for whole
  rows: its Theorem 5, quoted from Goldwasser, Klostermeyer and Ware, describes the first rows
  of nullspace matrices by `gcd(F_{m+1}(x + 1), F_{m+1}(x))`, and its Theorem 6, with its proof,
  says when a row vanishes in every nullspace matrix. Our criterion for a single cell is a refinement of this,
  not a new idea. It may already appear in the paper of Goldwasser, Klostermeyer and Ware, which
  we could not consult.
- Hayata and Yamagishi prove that the centre is solvable for odd `n` (Theorem 3.1), the "if" part
  of 4.2 (Proposition 4.3), and that 4.2 and 4.4 are equivalent (Proposition 4.5).

**Not consulted:** J. Goldwasser, W. Klostermeyer, H. Ware, *Fibonacci polynomials and parity
domination in grid graphs*, Graphs Combin. 18 (2002) 271–283; K. Sutner, *σ-automata and
Chebyshev-polynomials*, Theoret. Comput. Sci. 230 (2000) 49–73 (cited here after Hayata and
Yamagishi, for `dim ker Δ_n = deg gcd(S_n(x), S_n(x + 1))`); M. Hunziker, A. Machiavelo, J. Park,
Theoret. Comput. Sci. 320 (2004) 465–483 (reference taken from Klostermeyer 2026); M. Yamagishi, *Periodic harmonic functions on lattices
and Chebyshev polynomials*, Linear Algebra Appl. 476 (2015) 1–15; J. Goldwasser, W. Klostermeyer,
G. Trapp, *Characterizing switch-setting problems*, Linear Multilinear Algebra 43 (1997) 121–135.
This list is not complete: among others, we did not read the survey of R. Fleischer and J. Yu
(2013) cited by Hayata and Yamagishi, and we read only part of J. Goldwasser, W. Klostermeyer,
*Maximization versions of "lights out" games in grids and graphs*, Congr. Numer. 126 (1997)
99–111.

Built on [Mathlib](https://github.com/leanprover-community/mathlib4).

## License

Apache-2.0, see [LICENSE](LICENSE). Copyright 2026 LeopoldTr.

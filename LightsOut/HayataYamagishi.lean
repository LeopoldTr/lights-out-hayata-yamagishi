import LightsOut.Conjecture41
import LightsOut.Conjecture42
import LightsOut.Conjecture46
import LightsOut.Conjecture47

/-!
# Lights Out: the conjectures of Hayata and Yamagishi

Entry point. The paper: Y. Hayata and M. Yamagishi, *On weight-one solvable configurations of
the Lights Out puzzle* (Involve 12:4, 2019), section 4. There `A_1(n)` counts the cells of the
`n × n` grid that, lit alone, give a solvable configuration.

## The five results

| Paper          | Theorem               | File           | What is shown                        |
|----------------|-----------------------|----------------|--------------------------------------|
| Conjecture 4.1 | `conjecture41_false`  | `Conjecture41` | false: `A_1(204) = 0`                |
| Conjecture 4.2 | `conjecture42_true`   | `Conjecture42` | true for every `n ≥ 2`               |
| Conjecture 4.4 | `conjecture44_true`   | `Conjecture44` | true for every odd `n ≥ 3`           |
| Conjecture 4.6 | `conjecture46_false`  | `Conjecture46` | false: `n = 170`                     |
| Conjecture 4.7 | `conjecture47_at_340` | `Conjecture47` | its conclusion fails at `n = 340`    |

For 4.7, the paper assumes 4.6, which is false: the theorem only says that at `n = 340` the
equivalence of 4.6 holds and the conclusion of 4.7 fails.

## Where to read

* Definitions: `toggle` (`Defs`), `Solvable` and `A1` (`Solvable`).
* Counterexamples (4.1, 4.6, 4.7): computations checked by the Lean kernel on the numbers of
  the `Data*` files, through the lemmas of `Solvable` and `Cover`.
* Proofs (4.4, 4.2): `Fibonacci`, then the polynomial criterion `solvable_iff_sol`
  (`CriterionForward`, `CriterionBackward`, `Criterion`), the arithmetic in `(ZMod 2)[X]`
  (`Arithmetic`, `Consequences`, `CentreOnly`), and finally `Conjecture44` and `Conjecture42`.
* Checks: `Check` (an entry of Table 1 and the axioms of the five results).
-/

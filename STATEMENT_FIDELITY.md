# Statement map

[Challenge](lean/Challenge.lean) defines six propositions. [Solution](lean/Solution.lean) proves those propositions and [PalomarSolution](lean/PalomarSolution.lean) supplies the named theorem interface. The separate [PalomarChallenge](lean/PalomarChallenge.lean) declares six benchmark axioms for comparison. Neither solution imports that benchmark file.

| Target | What the proposition contains |
|---|---|
| t1 | Integer representative uniqueness, a third-difference implication and two square identities with coefficient 8. |
| t2 | The finite SEVEN predicates, one measure identity, a mod-four computation and a rank test. The number of distinct rational vertices is checked in Python. |
| t3 | Curvature growth under two endpoint inequalities and a squared-step hypothesis, plus two integer implications. |
| t4 | Uniqueness under the displayed congruence hypotheses, a quartic reduction and the weighted triple. |
| t5 | A quartic sample, fifth-difference cancellation, an unrestricted integer identity and length-six cyclic cancellation under three hypotheses. |
| t6 | Rational cubic comparisons and comparisons to supplied rational benchmark values. |

The four [grid statements](lean/Tier3Periodic/StructuralBarriers.lean) are audited directly. The inherited t5 statement alone does not imply the new geometric conclusions. The area denominator is 64m in the grid theorem and 1024 in the doubled integer identity at m = 8. The three-shift sum requires zero column sums. The numerical equality 2(1+1+2)+1 = 9 supplies no general impossibility result.

The [audit list](lean/VerifyAxioms.lean) includes five logarithm chains, the critical midpoint calculation and the explicit nonconstant sample statement. A historical proof-equality lemma is retained for compatibility. The current test uses the proposition asserting distinct sample values and a zero fifth difference.

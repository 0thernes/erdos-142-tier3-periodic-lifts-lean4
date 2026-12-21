# Claims and dependencies

The [paper](paper/main.tex) uses the periodic-lift parameters in [Lewis, Theorem 1](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/periodic-lifts/main.tex).

| Statement | Evidence | Scope |
|---|---|---|
| The square orbit is excluded on both bands | [StructuralBarriers](lean/Tier3Periodic/StructuralBarriers.lean), translated_orbit_excluded | The zeroth and second coordinates differ by half a turn. The proof is valid on every positive integer scale. The paper proves the circle statement. |
| Maximum area is 3/8 | full_height_maximum and Theorem 1 | The widths are fixed at 1/8 and 1/4. Heights vary independently in the unit interval. |
| Equal-area pairs | valid_strip_parameters, equal_area_grid and Proposition 2 | The parametrization gives exactly 2m + 1 pairs of area 1/16 at denominator 8m. The number follows by counting the integer parameter in the paper. |
| Finite periodic-lift data | [Statement map](STATEMENT_FIDELITY.md) | Six original solution interfaces and additional arithmetic statements. |
| Polygon agreement | [Cross-check](crosscheck.py) | Both programs yield the same 2,144 pairs and exact costs. They use the same mathematical input table. |
| Coefficient targets | [Rational calculations](lean/Tier3Periodic/Tier3LogCerts.lean), paper section 4 | Lean checks cross-products. The paper proves the integral remainder estimate. |

The [v1.0.1 ledger](https://github.com/0thernes/erdos-142-tier3-periodic-lifts-lean4/blob/v1.0.1/CLAIMS.md) records earlier interpretations. The geometry and scope corrections in this edition supersede them.

# Periodic lifts for progressions of lengths 5 through 8

[Lean statements](lean/Solution.lean) · [Independent verifier](verify_independent.py) · [Preprint](dist/Donahue_2026_tier3_periodic_lifts_lean4.pdf) · [LaTeX](paper/main.tex) · [Replication](REPLICATION.md)

**Erdős #142 is open.** This self-assessed preprint by Alexander Stephen Donahue studies the periodic-lift construction attributed to Zachary J. Lewis. Version 1.0.1 corrects the verification procedure. The mathematical statements and the original manuscript are preserved.

## What the certificates show

| Length | Upper target for the construction constant | Smaller target rejected by the certificate |
|---|---:|---:|
| 5 and 6 | 5.017961 | 5.017960 |
| 7 | 3.8889861 | 3.8889860 |
| 8 | 3.2872548 | 3.2872547 |

The [Lean module](lean/Tier3Periodic/Tier3LogCerts.lean) checks finite rational chains and inequalities. The real logarithm interpretation uses the corresponding series estimates. Passing from the construction to integer sets uses the continuum and discretization arguments in the manuscript. A rejected target for this calculation does not preclude a different construction.

The [structural module](lean/Tier3Periodic/StructuralBarriers.lean) proves specific algebraic statements. The first gives a quartic sample vector and vanishing fifth difference. The second checks an area identity and three modular differences. The cyclic-shift result assumes three vanishing column sums. The final length calculation evaluates an expression with fixed values 1, 1 and 2. These statements alone do not prove that all alternative lifts fail. This scope applies when reading the earlier claim ledger and paper.

## Reproduce the checks

From a fresh checkout with Python 3.12, Elan and Lean 4.35.0, run

```sh
python -I -B verify_release.py
python -I -B verify.py --controls
python -I -B verify_independent.py --controls
cd lean
lake build
lake env leanchecker --fresh PalomarSolution
cd ..
python -I -B verify_release.py --lean
```

For the 626 SEVEN polygons, the first verifier evaluates 4,240 integer triples and the second evaluates 9,616 feasible boundary intersections with multiplicities. Both report **2,144 distinct polygon–vertex pairs** after reducing coordinates as rational numbers within each polygon. Equality of the two counts alone does not establish equality of sets.

The two scripts check seven and six altered inputs respectively. The earlier sixth independent control raised a failure directly. It now increments the final sequence entry, computes the fifth difference and requires the intended rejection. The primary check also mutates the quartic endpoint. All controls require the expected diagnostic. Earlier logs count the original checks.

The release verifier checks the hash of every listed file and checks coverage in a Git checkout. It requires reports for 24 named declarations and accepts only subsets of `propext` and `Quot.sound`. Historical [multi-kernel output](lean/MULTI_KERNEL_AUDIT.json) records an earlier run. Current CI runs Lean and a fresh check of the Palomar entry point. It does not rerun all external kernels.

[Author and citation](CITATION.cff) · [Code license](LICENSE) · [Documentation license](LICENSE-DOCS)

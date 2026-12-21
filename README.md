# Periodic lifts for progressions of lengths 5 through 8

[Lean statements](lean/Solution.lean) · [Independent verifier](verify_independent.py) · [Preprint](dist/Donahue_2026_tier3_periodic_lifts_lean4.pdf) · [LaTeX](paper/main.tex) · [Replication](REPLICATION.md)

**Version 1.1.0 corrects the area argument.** The earlier article inferred a universal area limit from one square orbit. The horizontal support alone excludes every translate of that orbit. The full-height strips have area **3/8**, six times the **1/16** area of the restricted family. Other quadratic patterns can still occur. This correction does not improve a progression-free bound.

The [four grid statements](lean/Tier3Periodic/StructuralBarriers.lean) and the [paper](paper/main.tex) give the proof. With heights $a/(8m)$ and $b/(8m)$ the area is $(a+2b)/(64m)$. Exactly $2m+1$ grid pairs give area $1/16$. The integral parameter in the old formula reaches only $m+1$ of them. For the real family $(4\delta,1/4-2\delta)$ use $0\le\delta\le1/8$.

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · [ORCID](https://orcid.org/0009-0006-8168-9648). This preprint builds on [Zachary J. Lewis’s periodic lifts](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/periodic-lifts/main.tex). It has not undergone external peer review. **Erdős problem #142 remains open.**

[Claims](CLAIMS.md) · [Statement map](STATEMENT_FIDELITY.md) · [Limits](LIMITATIONS.md) · [Verification record](VERIFICATION_RECEIPT.txt) · [Changes](CHANGELOG.md)

## What the certificates show

| Length | Upper target for the construction constant | Smaller target rejected by the certificate |
|---|---:|---:|
| 5 and 6 | 5.017961 | 5.017960 |
| 7 | 3.8889861 | 3.8889860 |
| 8 | 3.2872548 | 3.2872547 |

The [Lean module](lean/Tier3Periodic/Tier3LogCerts.lean) checks finite rational chains and inequalities. The real logarithm interpretation uses the corresponding series estimates. Passing from the construction to integer sets requires the continuum and discretization arguments in the cited work of Lewis. A rejected target for this calculation does not preclude a different construction.

For lengths 5 through 8 the normalization is $N 2^{-(C_k+o(1))(\log_2 N)^{1/3}}$. The structural checks include a quartic sample, cyclic cancellation under zero column sums and a numerical length identity. Their exact statements appear in the [source](lean/Tier3Periodic/StructuralBarriers.lean).

## Reproduce the checks

From a fresh checkout with Python 3.12, Elan and Lean 4.35.0, run

```sh
python -I -B verify_release.py
python -I -B verify.py --controls
python -I -B verify_independent.py --controls
python -I -B crosscheck.py
cd lean
lake build
lake env leanchecker --fresh PalomarSolution
lake env leanchecker --fresh Tier3Periodic.StructuralBarriers
cd ..
python -I -B verify_release.py --lean
```

For the 626 SEVEN polygons, the first verifier evaluates 4,240 integer triples and the second evaluates 9,616 feasible boundary intersections with multiplicities. Both report **2,144 distinct polygon–vertex pairs** after reducing coordinates as rational numbers within each polygon. [The comparison](crosscheck.py) translates the normalized coordinates back to the original polygon. It checks equality of all labelled vertices and their rational costs. A shifted vertex and an altered cost must each be detected even when the size is unchanged.

The two scripts check seven and six altered inputs respectively. The earlier sixth independent control raised a failure directly. It now increments the final sequence entry, computes the fifth difference and requires the intended rejection. The primary check also mutates the quartic endpoint. All controls require the expected diagnostic. Earlier logs count the original checks.

The release verifier checks the hash of every listed file and checks coverage in a Git checkout. It requires reports for 36 named declarations and accepts only subsets of `propext` and `Quot.sound`. Historical [multi-kernel output](lean/MULTI_KERNEL_AUDIT.json) records an earlier run. Current CI runs Lean and fresh checks of the Palomar entry point and geometry module. It does not rerun all external kernels.

[Author and citation](CITATION.cff) · [Code license](LICENSE) · [Documentation license](LICENSE-DOCS)

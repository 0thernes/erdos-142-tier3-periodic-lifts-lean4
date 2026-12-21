# Reproducing version 1.1.0

Start at the repository root in a clean checkout of tag `v1.1.0`. Use Python 3.12, Git, Elan with the pinned Lean 4.35.0 toolchain, and Tectonic for the article. No third-party Python packages or Mathlib are required.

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

The first command compares the SHA-256 entries with local bytes. In Git it checks manifest coverage against the index. Use a clean checkout to avoid line-ending conversions. The source archive from GitHub has no Git index.

The comparison recovers the start by adding the original first word entry, and recovers the step by adding the first difference of the word. It compares labelled vertices and exact costs, then alters a coordinate or cost without changing cardinality. Separate checks enumerate 97,936 height pairs over 16 grids. The general grid result uses the Lean proof.

The last command requires exactly 36 reports with dependencies drawn from `propext` and `Quot.sound`. Four synthetic report tests cover missing, duplicate and forbidden entries. Allow several minutes for the polygon module.

## Article

```sh
cd paper
tectonic main.tex
```

The source is self-contained, including the diagram. The [submission archive](dist/arxiv_submission.tar.gz) contains exactly `main.tex`. The published PDF is in [dist](dist/Donahue_2026_tier3_periodic_lifts_lean4.pdf). Compiler and font versions can change PDF bytes. Check file identity against the release manifest separately from rebuilding the article.

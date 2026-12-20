# Replication Guide

## 1. Prerequisites
- Lean `v4.35.0` (`elan` toolchain `leanprover/lean4:v4.35.0`)
- Python `3.10+` (standard library only for verifiers; `numpy` + `matplotlib` only if regenerating `paper/figures/`)
- Optional extra independent Lean kernels (`leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`)
- Optional `tectonic` for rebuilding `paper/build/main.pdf`

## 2. Run the verification suite

Verify a fresh checkout with `python -I -B verify_release.py` first.
The current scripts reject seven primary and six independent altered inputs.
The independent test now checks an altered endpoint instead of raising an error directly.
The two evaluators count 2,144 distinct polygon–vertex pairs after rational reduction.
These are finite checks. For the scope of the real inequalities see [the README](README.md).

```bash
# Primary & independent blind zero-float Fraction verifiers (with negative controls):
python -I -B verify.py --controls
python -I -B verify_independent.py --controls

# Build Lean 4.35.0 suite and audit axioms:
cd lean
lake build
python -I -B ../verify_release.py --lean

# Optional historical audit in a disposable checkout with all extra kernels installed:
python run_multi_kernel_audit.py
```

## 3. Rebuild Paper Figures & PDF
```bash
python -I -B paper/make_figures.py
mkdir -p paper/build
cd paper && tectonic -X compile main.tex --outdir build
```

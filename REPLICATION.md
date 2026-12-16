# Replication Guide

## 1. Prerequisites
- Lean `v4.35.0` (`elan` toolchain `leanprover/lean4:v4.35.0`)
- Python `3.10+` (standard library only for verifiers; `numpy` + `matplotlib` only if regenerating `paper/figures/`)
- Optional extra independent Lean kernels (`leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`)
- Optional `tectonic` for rebuilding `paper/build/main.pdf`

## 2. Reproduce All Machine Checks
```bash
# Primary & independent blind zero-float Fraction verifiers (including 6 negative controls each):
python -I -B verify.py --controls
python -I -B verify_independent.py --controls

# Build Lean 4.35.0 suite and audit axioms:
cd lean
lake build
lake env lean VerifyAxioms.lean

# Run full 6-kernel audit (where extra kernels are installed):
python run_multi_kernel_audit.py
```

## 3. Rebuild Paper Figures & PDF
```bash
python -I -B paper/make_figures.py
mkdir -p paper/build
cd paper && tectonic -X compile main.tex --outdir build
```

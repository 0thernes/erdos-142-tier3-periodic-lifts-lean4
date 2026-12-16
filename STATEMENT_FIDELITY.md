# Statement Fidelity Audit

- **`Challenge.lean` <-> Paper Theorems:** Every Lean target in `Challenge.lean` (`stmt_t1_k5_k6_distance_weight_and_period2` through `stmt_t6_tier3_log_cert_C5_to_C8`) uses positive domain hypotheses (`0 < s`, non-empty interval bounds `|pt| <= s`, `1 <= t*t`) with explicit non-vacuity witnesses in `NonVacuity.lean`.
- **Negative Boundaries Checked:** `AdversarialTests.lean` proves `not (...)` for tightened constants `5.017960` (`k=5,6`), `3.8889860` (`k=7`), and `3.2872547` (`k=8`) as well as the `(1,0,0,0,0,1)` `r_{6,4}(2)` counterexample, preventing over-tight vacuous or false rational inequalities.
- **No Division-by-Zero / Signed Overflow Artifacts:** Signed arithmetic in `K7PolygonCert` is encoded faithfully via `(pos, neg) : Nat × Nat`, whose equivalence to cleared integer cross-products is independently cross-checked by zero-float `verify.py` and `verify_independent.py`.
- **Lean Tamper Resistance:** `run_multi_kernel_audit.py` injects a synthetic `sorry` probe against `lean` and asserts non-zero failure before emitting a pass receipt.

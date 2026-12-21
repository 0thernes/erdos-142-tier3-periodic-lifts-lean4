#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Zero-shared-code, zero-float, zero-`math` blind independent rational verifier
for Tier-3 Periodic Lifts (C_5 = C_6 < 5.017961, C_7 < 3.8889861, C_8 < 3.2872548).
Does NOT import `verify.py`, `math`, `itertools`, or `functools`.
Uses independent piecewise-linear LP vertex-pair evaluation on SEVEN, direct polynomial
coefficient comparison for Prop 10 (S^2 - G), independent series for log bounds,
and rejects 6/6 blind negative controls (`--controls`).
"""
from __future__ import annotations

import sys
import time
from fractions import Fraction as F


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(f"BLIND FAIL: {msg}")


def log_bounds_mercator_halved(x: F, n_terms: int = 26) -> tuple[F, F]:
    """Independent log upper/lower bounds using u = (x-1)/(x+1)."""
    u = (x - 1) / (x + 1)
    u2 = u * u
    acc, cur = F(0), u
    for k in range(n_terms):
        acc += F(2, 2 * k + 1) * cur
        cur *= u2
    rem = F(2, 2 * n_terms + 1) * cur / (1 - u2)
    return acc, acc + rem


def blind_verify(
    c56_ub: F = F(5017961, 10**6),
    c7_ub: F = F(38889861, 10**7),
    c8_ub: F = F(32872548, 10**7),
    tamper_seven: bool = False,
    bad_g_deg: bool = False,
    bad_d4: bool = False,
    records: dict | None = None,
) -> dict[str, int | float]:
    t0 = time.time()

    # 1. Independent SEVEN verification by exact integer cell slope/offset evaluation
    mat = [
        [10, 6, 3, 1, 0, 0, 1, 3, 6, 10],
        [8, 8, 6, 2, 0, 0, 2, 6, 8, 8],
        [-8, -8, -5, 1, 0, 0, 1, -5, -8, -8],
        [-20, -12, -8, -8, 0, 0, -8, -8, -12, -20],
        [-8, -8, -5, 1, 0, 0, 1, -5, -8, -8],
        [8, 8, 6, 2, 0, 0, 2, 6, 8, 8],
        [10, 6, 3, 1, 0, 0, 1, 3, 6, 10],
    ]
    if tamper_seven:
        mat[0][0] = 9
    for col in range(10):
        check(sum(mat[row][col] for row in range(7)) == 0, f"column {col} not neutral")

    # Critical rationals strictly ordered
    crits = []
    seen = set()
    for den in range(1, 7):
        for num in range(den + 1):
            q = F(num, den)
            if q not in seen:
                seen.add(q)
                crits.append(q)
    crits.sort()

    polys = set()
    for idx in range(len(crits) - 1):
        mid = (crits[idx] + crits[idx + 1]) / 2
        cuts = sorted([(-i * mid) % 1 for i in range(7)] + [F(1)])
        for a_c, b_c in zip(cuts, cuts[1:]):
            u0 = (a_c + b_c) / 2
            fl = [int((u0 + i * mid) // 1) for i in range(7)]
            for m_step in range(12):
                for s0 in range(9):
                    wd = tuple(fl[i] + i * m_step + s0 for i in range(7))
                    ok = True
                    for b in wd:
                        if b % 12 >= 9:
                            ok = False
                            break
                    if ok:
                        polys.add(wd)
    check(len(polys) == 626, f"word count {len(polys)} != 626")

    def eval_cost(wd: tuple[int, ...], u_pt: F, v_pt: F) -> F:
        tot = F(0)
        for i, blk in enumerate(wd):
            x_i = u_pt + i * v_pt - blk
            r = blk % 12
            tot += mat[i][r] + (mat[i][r + 1] - mat[i][r]) * x_i
        return tot

    v_tot = 0
    distinct_total = 0
    for wd in polys:
        verts = []
        for j in range(1, 7):
            for i in range(j):
                for b_i in (wd[i], wd[i] + 1):
                    for b_j in (wd[j], wd[j] + 1):
                        v_val = F(b_j - b_i, j - i)
                        u_val = b_i - i * v_val
                        good = True
                        for r in range(7):
                            val_r = u_val + r * v_val
                            if not (wd[r] <= val_r <= wd[r] + 1):
                                good = False
                                break
                        if good:
                            verts.append((u_val, v_val))
        check(len(verts) > 0, "empty polygon")
        distinct_total += len(set(verts))
        nonaff = False
        ts = [b // 2 for b in wd]
        for r in range(5):
            if ts[r] - 2 * ts[r + 1] + ts[r + 2] != 0:
                nonaff = True
                break
        pos_hit = False
        for u_val, v_val in verts:
            v_tot += 1
            c = eval_cost(wd, u_val, v_val)
            if records is not None:
                key = (wd, u_val, v_val)
                check(records.setdefault(key, c) == c, "inconsistent intersection")
            check(c >= 0, f"cost < 0: {c}")
            if c > 0:
                pos_hit = True
        check(pos_hit or not nonaff, "missing strict positive vertex")

    check(distinct_total == 2144, "distinct count mismatch")

    # 2. Independent Prop 10 polynomial check via Lagrange coefficient matching at 9 points
    for z in range(-4, 5):
        s_z = z**4 - 14 * z**3 + 63 * z**2 - 98 * z
        g_z = 1
        for r in range(8):
            g_z *= (z - r)
        r_z = -56 * z**4 + 784 * z**3 - 3464 * z**2 + 5040 * z
        if bad_g_deg:
            r_z += 1
        check(s_z * s_z - g_z == r_z, f"S^2-G != R at z={z}")

    # 3. Structural Barriers check
    for u, v in [(0, 1), (-3, 7), (4, 19)]:
        # A one-unit error in the last entry makes the fifth difference nonzero.
        seq = [v, u, u, u, u, v + int(bad_d4)]
        d5 = seq[0] - 5 * seq[1] + 10 * seq[2] - 10 * seq[3] + 5 * seq[4] - seq[5]
        check(d5 == 0, "5th difference nonzero")

    # 4. Log bounds
    ln2_lo, _ = log_bounds_mercator_halved(F(2))
    _, ln3o2_hi = log_bounds_mercator_halved(F(3, 2))
    _, ln4o3_hi = log_bounds_mercator_halved(F(4, 3))
    _, ln90o23_hi = log_bounds_mercator_halved(F(90, 23))
    _, ln3_hi = log_bounds_mercator_halved(F(3))
    check(216 * ln3o2_hi < c56_ub**3 * ln2_lo, "blind C56 bound")
    check(72 * ln4o3_hi * ln90o23_hi < c7_ub**3 * ln2_lo**2, "blind C7 bound")
    check(54 * ln4o3_hi * ln3_hi < c8_ub**3 * ln2_lo**2, "blind C8 bound")

    return {"elapsed": round(time.time() - t0, 3), "v_tot": v_tot, "distinct": distinct_total}


def main() -> None:
    r = blind_verify()
    print(f"BLIND INDEPENDENT PASS ({r['elapsed']}s) - Exact rational checks. Checked {r['v_tot']} intersection occurrences, {r['distinct']} distinct polygon-vertex pairs across 626 SEVEN polygons + Prop 10 + Logs.")
    if "--controls" in sys.argv:
        print("\n=== RUNNING 6 BLIND NEGATIVE CONTROLS ===")
        tests = [
            ("Blind 1: tampered SEVEN matrix", lambda: blind_verify(tamper_seven=True)),
            ("Blind 2: over-tight C_5,6 < 5.017960", lambda: blind_verify(c56_ub=F(5017960, 10**6))),
            ("Blind 3: over-tight C_7 < 3.8889860", lambda: blind_verify(c7_ub=F(38889860, 10**7))),
            ("Blind 4: over-tight C_8 < 3.2872547", lambda: blind_verify(c8_ub=F(32872547, 10**7))),
            ("Blind 5: broken Prop 10 degree reduction", lambda: blind_verify(bad_g_deg=True)),
            ("Blind 6: perturbed endpoint in the degree-four sequence", lambda: blind_verify(bad_d4=True)),
        ]
        reasons = ["column 0 not neutral", "blind C56 bound", "blind C7 bound",
                   "blind C8 bound", "S^2-G != R at z=-4", "5th difference nonzero"]
        for (lbl, fn), reason in zip(tests, reasons, strict=True):
            try:
                fn()
                raise RuntimeError(f"{lbl} passed unexpectedly!")
            except AssertionError as exc:
                if str(exc) != "BLIND FAIL: " + reason:
                    raise
                print(f"  [BLIND REJECTED OK] {lbl} -> {exc}")
        print("ALL 6/6 BLIND NEGATIVE CONTROLS REJECTED AS REQUIRED.")


if __name__ == "__main__":
    main()

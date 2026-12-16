#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Multi-kernel Lean 4.35.0 audit + live negative tamper test for Tier3Periodic."""
from __future__ import annotations
import json, os, subprocess, tempfile, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TOOLCHAIN_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
TOOLCHAIN_LIB = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\lib\lean")

TARGET_DECLS = [
    "Tier3Periodic.Palomar.target_k5_k6_distance_weight_and_period2",
    "Tier3Periodic.Palomar.target_k7_all_626_polygons_and_quad_cert",
    "Tier3Periodic.Palomar.target_k7_curvature_and_third_diff_exclusion",
    "Tier3Periodic.Palomar.target_k8_period2_and_quartic_prop10",
    "Tier3Periodic.Palomar.target_structural_barriers_exact",
    "Tier3Periodic.Palomar.target_tier3_log_cert_C5_to_C8",
]

def run_cmd(cmd, cwd, env, timeout=240, stdout_file=None):
    t0 = time.time()
    if stdout_file is not None:
        with open(stdout_file, "wb") as fh:
            p = subprocess.run(cmd, cwd=cwd, env=env, stdout=fh, stderr=subprocess.PIPE, timeout=timeout)
        return p.returncode, "", p.stderr.decode("utf-8", errors="replace"), time.time() - t0
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    return p.returncode, p.stdout.decode("utf-8", errors="replace"), p.stderr.decode("utf-8", errors="replace"), time.time() - t0

def main() -> int:
    env = os.environ.copy()
    if TOOLCHAIN_BIN.exists():
        env["PATH"] = str(TOOLCHAIN_BIN) + os.pathsep + env.get("PATH", "")
        env["LEAN_PATH"] = f"{ROOT / '.lake' / 'build' / 'lib' / 'lean'}{os.pathsep}{TOOLCHAIN_LIB}"
        exe = lambda name: str(TOOLCHAIN_BIN / f"{name}.exe")
    else:
        exe = lambda name: name

    results: dict[str, dict] = {}
    print("=== MULTI-KERNEL LEAN 4.35.0 AUDIT: Tier3Periodic (PalomarSolution) ===", flush=True)

    rc, out, err, dt = run_cmd([exe("lake"), "build"], cwd=str(ROOT), env=env)
    results["1_lean_lake_build"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
    print(f"  [1/6] lean (lake build):       {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)
    if rc != 0:
        print(out + "\n" + err); return 1

    rc_ax, out_ax, err_ax, dt_ax = run_cmd([exe("lake"), "env", exe("lean"), "-DwarningAsError=true", "VerifyAxioms.lean"], cwd=str(ROOT), env=env)
    (ROOT / "AXIOMS_OUTPUT.txt").write_text(out_ax, encoding="utf-8")
    has_choice = "Classical.choice" in out_ax or "sorryAx" in out_ax
    results["1b_verify_axioms_zero_choice"] = {"ok": rc_ax == 0 and not has_choice, "rc": rc_ax, "sec": round(dt_ax, 2)}
    print(f"  [1b]  VerifyAxioms (0 Choice): {'PASS' if (rc_ax == 0 and not has_choice) else 'FAIL'} ({dt_ax:.2f}s)", flush=True)
    if rc_ax != 0 or has_choice:
        print(out_ax + "\n" + err_ax); return 1

    rc, out, err, dt = run_cmd([exe("leanchecker"), "--fresh", "PalomarSolution"], cwd=str(ROOT), env=env)
    results["2_leanchecker_fresh"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
    print(f"  [2/6] leanchecker --fresh:     {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)

    rc, out, err, dt = run_cmd([exe("leanchecker-paranoid"), "--fresh", "PalomarSolution"], cwd=str(ROOT), env=env)
    results["3_leanchecker_paranoid"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
    print(f"  [3/6] leanchecker-paranoid:    {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)

    with tempfile.TemporaryDirectory() as tmpd:
        export_path = Path(tmpd) / "PalomarSolution.export"
        rc_ex, _, err_ex, dt_ex = run_cmd([exe("leanexport"), "PalomarSolution", "--"] + TARGET_DECLS, cwd=str(ROOT), env=env, stdout_file=str(export_path))
        if rc_ex != 0:
            print(f"  [EXPORT FAIL] rc={rc_ex}: {err_ex[:400]}"); return 1
        print(f"  [export] leanexport:           OK ({export_path.stat().st_size:,} bytes, {dt_ex:.2f}s)", flush=True)

        rc, _, _, dt = run_cmd([exe("con-leche"), str(export_path)], cwd=str(ROOT), env=env)
        results["4_con_leche"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
        print(f"  [4/6] con-leche:               {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)

        rc, _, _, dt = run_cmd([exe("con-ron"), str(export_path)], cwd=str(ROOT), env=env)
        results["5_con_ron"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
        print(f"  [5/6] con-ron:                 {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)

        cfg_path = Path(tmpd) / "nanoda.json"
        cfg_path.write_text(json.dumps({
            "export_file_path": str(export_path), "use_stdin": False,
            "permitted_axioms": ["propext", "Quot.sound"], "unpermitted_axiom_hard_error": True,
            "nat_extension": True, "string_extension": True,
            "pp_decl_names": [], "pp_options": {"all": False}, "pp_to_stdout": False, "print_success_message": True,
        }, indent=2), encoding="utf-8")
        rc, out, _, dt = run_cmd([exe("nanoda_bin"), str(cfg_path)], cwd=str(ROOT), env=env)
        results["6_nanoda_bin_zero_choice"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2), "stdout": out.strip()}
        print(f"  [6/6] nanoda_bin (0 Choice):   {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s) {out.strip()}", flush=True)

        tamper_file = Path(tmpd) / "TamperTest.lean"
        tamper_file.write_text("theorem tampered_false : (1 : Nat) = 2 := by sorry\n", encoding="utf-8")
        rc_t, _, _, dt_t = run_cmd([exe("lean"), "-DwarningAsError=true", str(tamper_file)], cwd=str(ROOT), env=env)
        results["7_live_tamper_rejected"] = {"ok": rc_t != 0, "rc": rc_t, "sec": round(dt_t, 2)}
        print(f"  [tamper] sorry rejected:       {'PASS' if rc_t != 0 else 'FAIL'} (rc={rc_t}, {dt_t:.2f}s)", flush=True)

    (ROOT / "MULTI_KERNEL_AUDIT.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    all_ok = all(v["ok"] for v in results.values())
    print(f"=== FINAL VERDICT: {'ALL 6/6 ACTIVE KERNELS + 0-CHOICE + TAMPER PASSED!' if all_ok else 'FAILURE'} ===", flush=True)
    return 0 if all_ok else 1

if __name__ == "__main__":
    raise SystemExit(main())

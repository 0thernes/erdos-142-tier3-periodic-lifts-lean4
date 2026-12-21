"""Check the released bytes or validate a fresh Lean dependency report."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / 'lean'
EXPECTED = [
    "Solution.t1_k5_k6_distance_weight_and_period2",
    "Solution.t2_k7_all_626_polygons_and_quad_cert",
    "Solution.t3_k7_curvature_and_third_diff_exclusion",
    "Solution.t4_k8_period2_and_quartic_prop10",
    "Solution.t5_structural_barriers_exact",
    "Solution.t6_tier3_log_cert_C5_to_C8",
    "Tier3Periodic.Palomar.target_k5_k6_distance_weight_and_period2",
    "Tier3Periodic.Palomar.target_k7_all_626_polygons_and_quad_cert",
    "Tier3Periodic.Palomar.target_k7_curvature_and_third_diff_exclusion",
    "Tier3Periodic.Palomar.target_k8_period2_and_quartic_prop10",
    "Tier3Periodic.Palomar.target_structural_barriers_exact",
    "Tier3Periodic.Palomar.target_tier3_log_cert_C5_to_C8",
    "Tier3Periodic.K7PolygonCert.seven_all_626_polygons_certified",
    "Tier3Periodic.K7QuadAndThin.k7_mod4_congruence_all64",
    "Tier3Periodic.K7QuadAndThin.k7_thin_rank_gamma_two_thirds",
    "Tier3Periodic.K8PolynomialAndPeriod2.prop10_quartic_degree_reduction",
    "Tier3Periodic.K8PolynomialAndPeriod2.prop10_weighted_triple_witness",
    "Tier3Periodic.StructuralBarriers.k6_d4_any_two_elements_form_deg4",
    "Tier3Periodic.StructuralBarriers.area_conservation_2d_disjoint_slices",
    "Tier3Periodic.StructuralBarriers.period3_cyclic_shift_zero_sum_k6",
    "Tier3Periodic.Tier3LogCerts.tier3_log_conversions_verified",
    "Tier3Periodic.AdversarialTests.refutes_over_tight_c56_target",
    "Tier3Periodic.AdversarialTests.refutes_over_tight_c7_target",
    "Tier3Periodic.AdversarialTests.refutes_over_tight_c8_target",
    "Tier3Periodic.StructuralBarriers.translated_orbit_excluded",
    "Tier3Periodic.StructuralBarriers.valid_strip_parameters",
    "Tier3Periodic.StructuralBarriers.equal_area_grid",
    "Tier3Periodic.StructuralBarriers.full_height_maximum",
    "Tier3Periodic.StructuralBarriers.lewis_convex_length_barrier_r3",
    "Tier3Periodic.Tier3LogCerts.ln2_chain_exact",
    "Tier3Periodic.Tier3LogCerts.ln3o2_chain_exact",
    "Tier3Periodic.Tier3LogCerts.ln4o3_chain_exact",
    "Tier3Periodic.Tier3LogCerts.ln90o23_chain_exact",
    "Tier3Periodic.Tier3LogCerts.ln3_chain_exact",
    "Tier3Periodic.K7PolygonCert.seven_midpoints_exact",
    "Tier3Periodic.AdversarialTests.nonconstant_quartic_samples"
]
ALLOWED = {"propext", "Quot.sound"}


def audit(text):
    """Fail on a missing report, duplicate report or unlisted dependency."""
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    entries = re.findall(pattern, text)
    if sorted(k for k, _ in entries) != sorted(EXPECTED):
        raise ValueError("missing, unexpected or repeated declaration")
    for decl, data in entries:
        names = {a.strip() for a in data.split(",") if a.strip()}
        if not names <= ALLOWED:
            raise ValueError(f"{decl} depends on {sorted(names - ALLOWED)}")


def integrity():
    manifest = "CHECKSUMS.sha256"
    names = set()
    for line in (ROOT / manifest).read_text(encoding="ascii").splitlines():
        expected, name = line.split("  ", 1)
        p = (ROOT / name).resolve()
        if name in names or not p.is_relative_to(ROOT) or p == ROOT / manifest:
            raise ValueError(f"invalid manifest path {name}")
        names.add(name)
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected:
            raise ValueError(f"digest mismatch for {name}")
    if (ROOT / ".git").exists():
        tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        actual = set(tracked.decode().split("\0")) - {"", manifest}
        if actual != names:
            raise ValueError(f"manifest coverage mismatch {sorted(actual ^ names)}")
    scan = (LEAN / "VerifyAxioms.lean").read_text(encoding="utf-8")
    if re.findall(r"^#print axioms (\S+)$", scan, re.M) != EXPECTED:
        raise ValueError("review the change in Lean audit targets")
    good = "\n".join(f"'{k}' depends on axioms: [propext,\n Quot.sound]" for k in EXPECTED)
    audit(good)
    for bad in (good.split("\n", 2)[-1], good + "\n" + good,
                good.replace("propext", "sorryAx", 1),
                good.replace("Quot.sound", "Other.assumption", 1)):
        try:
            audit(bad)
        except ValueError:
            continue
        raise ValueError("invalid declaration report passed")
    print(f"Verified {len(names)} payload hashes, {len(EXPECTED)} targets and four audit controls")


def main(args):
    if args == ["--lean"]:
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
            cwd=LEAN, stdout=subprocess.PIPE, encoding="utf-8", check=False,
        )
        print(result.stdout)
        result.check_returncode()
        audit(result.stdout)
        print(f"Lean verified {len(EXPECTED)} declaration reports")
    elif not args:
        integrity()
    else:
        raise SystemExit("Usage: python -I -B verify_release.py [--lean]")


if __name__ == "__main__":
    main(sys.argv[1:])

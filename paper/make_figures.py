#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate 300-DPI figure for Tier-3 Periodic Lifts Lean 4.35.0 Formalization & Barriers."""
from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

FIG_DIR = Path(__file__).resolve().parent / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def make_figures() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    ks = np.array([5, 6, 7, 8])
    ob = np.array([6.0, 6.0, 6.0, 6.0])
    prior_lean = np.array([5.37744, 5.37744, 5.145666, 5.145666])
    this_lean = np.array([5.017961, 5.017961, 3.8889861, 3.2872548])

    w = 0.26
    ax1.bar(ks - w, ob, width=w, color="#9aa5b1", edgecolor="#334e68", label="O'Bryant (2011)")
    ax1.bar(ks, prior_lean, width=w, color="#f28482", edgecolor="#334e68", label="Prior Lean 4 (Multiband)")
    ax1.bar(ks + w, this_lean, width=w, color="#1b998b", edgecolor="#102a43", label="This Work (6-Kernel Lean 4.35)")
    for x, val, prev in zip(ks, this_lean, prior_lean):
        ax1.text(x + w + 0.02, val + 0.08, f"{val:.3f}\n({val-prev:+.2f})", ha="center", va="bottom", fontsize=7.0, fontweight="bold", color="#0b524a")
    ax1.set_xticks(ks)
    ax1.set_xticklabels([f"k = {k}" for k in ks], fontsize=9.2)
    ax1.set_ylim(0, 6.9)
    ax1.set_ylabel(r"Binary Lower-Bound Constant $C_k$ (lower is stronger)", fontsize=9.0)
    ax1.set_title(r"(a) Machine-Checked Lean 4 Leapfrog on Tier-3 ($k=5..8$)", fontsize=9.8, fontweight="bold")
    ax1.legend(loc="lower left", fontsize=7.8, frameon=True)
    ax1.grid(axis="y", linestyle="--", alpha=0.35)

    # Panel B: Prop 10 quartic polynomial S(z) at z in [0, 7] + 3-point weighted relation
    zs_cont = np.linspace(-0.3, 7.3, 400)
    sz_cont = zs_cont**4 - 14 * zs_cont**3 + 63 * zs_cont**2 - 98 * zs_cont
    ax2.plot(zs_cont, sz_cont, color="#264653", lw=2.0, label=r"$S(z) = z^4 - 14z^3 + 63z^2 - 98z$")
    zi = np.arange(8)
    si = zi**4 - 14 * zi**3 + 63 * zi**2 - 98 * zi
    ax2.scatter(zi, si, s=55, color="#e76f51", edgecolor="white", zorder=5, label=r"$S(0..7) = (0,-48,-40,-24,\dots)$")
    # Highlight triple 5*S(1) + 1*S(0) = 6*S(2)
    ax2.scatter([0, 1, 2], [0, -48, -40], s=95, color="#2a9d8f", edgecolor="black", linewidth=1.2, zorder=6)
    ax2.annotate(r"$5S(1)+S(0)=6S(2)=-240$", xy=(1.85, -41.5), xytext=(1.4, -67), fontsize=8.3, fontweight="bold",
                 color="#0b524a", arrowprops=dict(arrowstyle="->", color="#0b524a", lw=1.1))
    ax2.axhline(0, color="gray", lw=0.7, ls="--")
    ax2.set_xlabel(r"Position $z \in \{0,\dots,7\}$", fontsize=9.2)
    ax2.set_ylabel(r"$S(z)$", fontsize=9.2)
    ax2.set_title(r"(b) Exact $k=8$ Prop 10 Polynomial & Weighted Witness", fontsize=9.8, fontweight="bold")
    ax2.set_ylim(-75, 22)
    ax2.legend(loc="upper center", fontsize=7.6, frameon=True)
    ax2.grid(linestyle="--", alpha=0.35)

    plt.tight_layout()
    out = FIG_DIR / "fig1_tier3_leapfrog_and_prop10.png"
    fig.savefig(out, dpi=300, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


if __name__ == "__main__":
    make_figures()

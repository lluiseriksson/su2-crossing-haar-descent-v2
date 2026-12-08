#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-5V5K6T6DQT9J8SY6 (v2)."""
from __future__ import annotations

import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

FIG_DIR = pathlib.Path(__file__).resolve().parent.parent / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6), dpi=300)

    eps = np.linspace(-0.95, 0.95, 200)
    E_Cq_W1 = -3.0 * eps / 64.0
    E_Cdhk_W1 = np.zeros_like(eps)

    ax1.axhline(0.0, color="#999999", lw=0.7, ls=":")
    ax1.plot(eps, E_Cq_W1, color="#1f4e79", lw=2.2, label=r"$\mathbb{E}_{\rho_\varepsilon}[C_q] = -\frac{3\varepsilon}{64}$ (Ward LHS = RHS)")
    ax1.plot(eps, E_Cdhk_W1, color="#c0392b", lw=2.0, ls="--", label=r"$\mathbb{E}_{\rho_\varepsilon}[C_{\mathrm{DHK}}] \equiv 0$ ($h$-collapse)")
    ax1.scatter([0.5], [-3.0 / 128.0], color="#1f4e79", s=45, zorder=5)
    ax1.annotate(r"W1 ($\varepsilon=\frac{1}{2}$): $-\frac{3}{128}$",
                 xy=(0.5, -3.0 / 128.0), xytext=(0.02, -0.039),
                 arrowprops=dict(arrowstyle="->", color="#1f4e79", lw=0.9),
                 fontsize=8.5, color="#1f4e79")
    ax1.set_title(r"(a) Quotient-Factored Family $\rho_\varepsilon(v_0,v_1)$")
    ax1.set_xlabel(r"Coupling parameter $\varepsilon \in (-1, 1)$")
    ax1.set_ylabel("Expectation value")
    ax1.set_xlim(-1.0, 1.0)
    ax1.set_ylim(-0.052, 0.052)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    T = np.linspace(0.0, 5.0, 200)
    E_Cdhk_YM = -0.75 * np.exp(-0.75 * T)
    E_Cq_YM = np.zeros_like(T)

    ax2.axhline(0.0, color="#999999", lw=0.7, ls=":")
    ax2.plot(T, E_Cdhk_YM, color="#c0392b", lw=2.2, label=r"$\mathbb{E}_{\rho_{\mathrm{YM}}}[C_{\mathrm{DHK}}] = -\frac{3}{4}e^{-\frac{3}{4}(t_2+t_4)}$")
    ax2.plot(T, E_Cq_YM, color="#1f4e79", lw=2.0, ls="--", label=r"$\mathbb{E}_{\rho_{\mathrm{YM}}}[C_q] \equiv 0$ (Ward $0=0$)")
    ax2.fill_between(T, E_Cdhk_YM, 0.0, color="#c0392b", alpha=0.09)
    ax2.scatter([0.0], [-0.75], color="#c0392b", s=40, zorder=5)
    ax2.annotate(r"$t_2+t_4 \to 0^+$: $-\frac{3}{4}$",
                 xy=(0.05, -0.73), xytext=(1.1, -0.68),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=0.9),
                 fontsize=8.5, color="#c0392b")
    ax2.set_title(r"(b) Two-Petal Heat-Kernel Measure $\rho_{\mathrm{YM}} = p_{t_2}\!\otimes p_{t_4}$")
    ax2.set_xlabel(r"Total petal area $t_2 + t_4 \geq 0$")
    ax2.set_ylabel("Expectation value")
    ax2.set_xlim(0.0, 5.0)
    ax2.set_ylim(-0.84, 0.14)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.2)
    out = FIG_DIR / "fig1_orthogonal_collapse.pdf"
    fig.savefig(out, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.5), dpi=300)

    theta = np.linspace(0.0, 2.0 * np.pi, 300)
    c = np.cos(0.5 * theta)
    s = np.sin(0.5 * theta)
    Cq = -0.75 * np.ones_like(theta)
    Cdhk = 0.25 - c**2
    diff = Cq - Cdhk

    ax1.axhline(0.0, color="#999999", lw=0.7, ls=":")
    ax1.plot(theta / np.pi, Cq, color="#1f4e79", lw=2.0, label=r"$C_q(h) = -\frac{3}{4}$")
    ax1.plot(theta / np.pi, Cdhk, color="#c0392b", lw=2.0, label=r"$C_{\mathrm{DHK}}(h) = \frac{1}{4}-\cos^2(\theta/2)$")
    ax1.plot(theta / np.pi, diff, color="#2e7d32", lw=1.9, ls="-.", label=r"$C_q - C_{\mathrm{DHK}} = -\sin^2(\theta/2)$")

    th_marks = [0.0, 2.0 * np.arccos(0.8) / np.pi, 2.0 * np.arccos(0.6) / np.pi, 1.0, 2.0]
    diff_marks = [0.0, -9.0 / 25.0, -16.0 / 25.0, -1.0, 0.0]
    ax1.scatter(th_marks, diff_marks, color="#2e7d32", s=32, zorder=5)
    ax1.annotate(r"W3 ($h=i\sigma_1$): $\Delta=-1$",
                 xy=(1.0, -1.0), xytext=(1.15, -0.96),
                 arrowprops=dict(arrowstyle="->", color="#2e7d32", lw=0.9),
                 fontsize=8.2, color="#2e7d32")
    ax1.set_title(r"(a) Pointwise Discrepancy along $h(\theta) = \exp(\theta X_1)$")
    ax1.set_xlabel(r"Geodesic angle $\theta / \pi$ ($\theta=0: h=I$, $\theta=2\pi: h=-I$)")
    ax1.set_ylabel("Operator value")
    ax1.set_xlim(-0.04, 2.04)
    ax1.set_ylim(-1.12, 0.42)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8.0)

    phi = np.linspace(0.0, 2.0 * np.pi, 300)
    W4_og = np.ones_like(phi)
    Wq_rev_og = np.cos(phi)

    ax2.axhline(0.0, color="#999999", lw=0.7, ls=":")
    ax2.plot(phi / np.pi, W4_og, color="#c0392b", lw=2.2, label=r"$W_4^{\alpha,\beta},\; W_{\mathrm{DHK},\mathrm{rev}}^{\alpha,\beta} \equiv 1$ (invariant)")
    ax2.plot(phi / np.pi, Wq_rev_og, color="#1f4e79", lw=2.0, label=r"$W_{q,\mathrm{rev}}^{\alpha,\beta}(h_3) = \cos\phi$ (gauge-broken)")
    phi_w3 = 2.0 * np.arccos(0.6) / np.pi
    ax2.scatter([phi_w3], [-7.0 / 25.0], color="#1f4e79", s=42, zorder=5)
    ax2.annotate(r"W3: $h_3=(\frac{3}{5},\frac{4}{5},0,0)$" "\n" r"$W_{q,\mathrm{rev}}=-\frac{7}{25}$ ($\Delta=-\frac{32}{25}$)",
                 xy=(phi_w3, -7.0 / 25.0), xytext=(0.98, -0.78),
                 arrowprops=dict(arrowstyle="->", color="#1f4e79", lw=0.9),
                 fontsize=8.0, color="#1f4e79")
    ax2.scatter([0.0, 2.0], [1.0, 1.0], color="#2e7d32", s=38, zorder=6, label=r"Center $\mathbb{Z}_2$: $h_4^{-1}h_3 = \pm I$")
    ax2.set_title(r"(b) Outer-Vertex Gauge Dichotomy ($h_3 = \exp(\phi X_1),\; h_4=I$)")
    ax2.set_xlabel(r"Outer gauge angle $\phi / \pi$")
    ax2.set_ylabel("Resolution value")
    ax2.set_xlim(-0.04, 2.04)
    ax2.set_ylim(-1.18, 1.25)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.8)

    fig.tight_layout(pad=1.2)
    out = FIG_DIR / "fig2_discrepancy_and_gauge.pdf"
    fig.savefig(out, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()

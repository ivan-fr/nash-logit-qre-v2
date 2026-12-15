#!/usr/bin/env python3
"""
Generate the 3 quantitative mathematical vector PDF figures for:
  Logit_QRE_3x3_And_Beyond.tex

All curves, critical loci, and equilibria are computed directly from the exact
Logit QRE equations and certified equilibrium coordinates (pure NumPy + Matplotlib).
"""

import math
import os
import numpy as np
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from matplotlib.lines import Line2D
from mpl_toolkits.axes_grid1.inset_locator import inset_axes

# ---------------------------------------------------------------------------
# Global publication-grade serif typography
# ---------------------------------------------------------------------------
mpl.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 10,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "legend.fontsize": 8.5,
    "axes.linewidth": 0.85,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

OUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "figures")
os.makedirs(OUT_DIR, exist_ok=True)

# Palette (colorblind-safe, high contrast in print)
C_POS = "#1b5e91"     # deep steel blue  (index +1)
C_NEG = "#c0392b"     # crimson          (index -1)
C_SIGMA = "#2c3e50"   # dark slate       (critical locus det J = 0)
C_SHADE = "#e74c3c"   # light rose fill  (det J < 0)
C_ISLAND = "#117a65"  # deep teal        (island boundary)
C_PURPLE = "#6c3483"  # deep purple      (super-3^n curve)
C_AMBER = "#b9770e"   # warm ochre       (strict dom / symmetric)


def softmax_vec(v):
    m = np.max(v)
    e = np.exp(v - m)
    return e / np.sum(e)


def reduced_det_J_grid(A, B, lam, P1, P2):
    """
    Evaluate the exact reduced Jacobian determinant
        det(I_2 - Sigma_p * A_tilde * Sigma_{q(p)} * B_tilde)
    on a 2D grid (P1, P2) where p = (1 - P1 - P2, P1, P2) in Delta_3^o,
    for an arbitrary 3 x n bimatrix game (A, B) at precision lam.
    """
    A_s = lam * np.asarray(A, dtype=float)
    B_s = lam * np.asarray(B, dtype=float)
    n = A_s.shape[1]

    P0 = 1.0 - P1 - P2
    mask = (P0 > 1e-12) & (P1 > 1e-12) & (P2 > 1e-12)

    det_grid = np.full(P1.shape, np.nan, dtype=float)

    # Flatten valid points for fast vectorized evaluation
    p0 = P0[mask]
    p1 = P1[mask]
    p2 = P2[mask]
    P_mat = np.stack([p0, p1, p2], axis=-1)  # (K, 3)

    # q(p) = softmax(B_s^T p) -> (K, n)
    logits_q = P_mat @ B_s  # (K, n)
    logits_q -= np.max(logits_q, axis=1, keepdims=True)
    eq = np.exp(logits_q)
    Q = eq / np.sum(eq, axis=1, keepdims=True)  # (K, n)

    # Centered payoff matrices relative to action 0 for both players:
    # A_hat[i, j] = A_s[i+1, j] - A_s[0, j] for i in {0, 1}, j in {0..n-1}
    # B_hat[j, i] = B_s[i+1, j] - B_s[0, j] for j in {0..n-1}, i in {0, 1}
    A_hat = A_s[1:, :] - A_s[0:1, :]   # (2, n)
    B_hat = (B_s[1:, :] - B_s[0:1, :]).T  # (n, 2)

    # M(p) = A_hat * Sigma_q * B_hat  (2 x 2 at each point)
    # Note: Sigma_q v = diag(q) v - q (q^T v)
    # Compute W = Sigma_q B_hat : shape (K, n, 2)
    qB = np.einsum("kn,ni->ki", Q, B_hat)  # (K, 2)
    W = Q[:, :, None] * B_hat[None, :, :] - Q[:, :, None] * qB[:, None, :]  # (K, n, 2)
    M = np.einsum("mn,knj->kmj", A_hat, W)  # (K, 2, 2)

    # Sigma_p for coordinates (p1, p2) is [[p1*(1-p1), -p1*p2], [-p1*p2, p2*(1-p2)]]
    s00 = p1 * (1.0 - p1)
    s01 = -p1 * p2
    s11 = p2 * (1.0 - p2)

    # Product T = Sigma_p @ M
    t00 = s00 * M[:, 0, 0] + s01 * M[:, 1, 0]
    t01 = s00 * M[:, 0, 1] + s01 * M[:, 1, 1]
    t10 = s01 * M[:, 0, 0] + s11 * M[:, 1, 0]
    t11 = s01 * M[:, 0, 1] + s11 * M[:, 1, 1]

    det_val = (1.0 - t00) * (1.0 - t11) - t01 * t10
    det_grid[mask] = det_val
    return det_grid


def solve_3x3_newton_all(A, B, lam=1.0, seeds=None):
    """Pure-NumPy Newton-Raphson root finder in 2D logit space u = (ln(p1/p0), ln(p2/p0))."""
    A_s = lam * np.asarray(A, dtype=float)
    B_s = lam * np.asarray(B, dtype=float)
    A_hat = A_s[1:, :] - A_s[0:1, :]
    B_hat = (B_s[1:, :] - B_s[0:1, :]).T

    def F_and_J(u):
        p = softmax_vec(np.array([0.0, u[0], u[1]]))
        q = softmax_vec(B_s.T @ p)
        f = u - A_hat @ q
        # Jacobian dF/du = I_2 - A_hat Sigma_q B_hat Sigma_p
        Sig_p = np.array([
            [p[1] * (1.0 - p[1]), -p[1] * p[2]],
            [-p[1] * p[2], p[2] * (1.0 - p[2])],
        ])
        qB = q @ B_hat
        Sig_q_B = q[:, None] * B_hat - np.outer(q, qB)
        J = np.eye(2) - A_hat @ Sig_q_B @ Sig_p
        return f, J, p, q

    roots = []
    for u0 in seeds:
        u = np.array(u0, dtype=float)
        ok = False
        for _ in range(80):
            f, J, p, q = F_and_J(u)
            if np.linalg.norm(f, np.inf) < 1e-13:
                ok = True
                break
            try:
                step = np.linalg.solve(J, f)
            except np.linalg.LinAlgError:
                break
            # Damped step for global convergence
            alpha = 1.0
            nrm = np.linalg.norm(step, np.inf)
            if nrm > 4.0:
                alpha = 4.0 / nrm
            u = u - alpha * step
        if ok:
            f, J, p, q = F_and_J(u)
            if np.linalg.norm(f, np.inf) < 1e-12:
                # Deduplicate
                if all(np.linalg.norm(u - r["u"]) > 1e-5 for r in roots):
                    detJ = float(np.linalg.det(J))
                    roots.append({
                        "u": u,
                        "p": p,
                        "q": q,
                        "det": detJ,
                        "index": 1 if detJ > 0 else -1,
                    })
    return roots


# ===========================================================================
# FIGURE 1: 3x3 Topologies (-12 I_3 vs 9+4 = 13)
# ===========================================================================
def build_fig1():
    # 1. Anti-identity -12 I_3
    A_id = -12.0 * np.eye(3)
    B_id = -12.0 * np.eye(3)
    grid_vals = np.linspace(-10.0, 10.0, 15)
    seeds = [(x, y) for x in grid_vals for y in grid_vals]
    roots_id = solve_3x3_newton_all(A_id, B_id, lam=1.0, seeds=seeds)
    assert len(roots_id) == 13, f"Expected 13 roots for -12 I_3, got {len(roots_id)}"
    assert sum(r["index"] for r in roots_id) == 1

    # 2. Certified 9+4 = 13 globally non-degenerate witness (lambda = 1)
    A_9p4 = np.array([[0, 0, 0], [-4, -120, 10], [-4, 10, -120]], dtype=float)
    B_9p4 = np.array([[0, -3, -3], [0, -240, 5], [0, 5, -240]], dtype=float)
    roots_9p4_raw = [
        ([4.985893619934143e-05, 0.9999501410638006, 8.312129654205218e-57], 1),
        ([0.8145239710256797, 0.18547602896160004, 1.2720354410170556e-11], -1),
        ([0.9558555295815506, 0.0441362426775175, 8.22774093187157e-06], 1),
        ([0.9962065107145093, 0.003687113293831672, 0.00010637599165895081], -1),
        ([0.9995542589073416, 0.0002228705463291618, 0.0002228705463291618], 1),
        ([0.9723925748785874, 0.01697430952356266, 0.010633115597849987], -1),
        ([0.9844266745356521, 0.007786662732173862, 0.007786662732173862], 1),
        ([0.9696159776506417, 0.015192011174679174, 0.015192011174679174], 1),
        ([0.9723925748785874, 0.010633115597849987, 0.01697430952356266], -1),
        ([0.9962065107145093, 0.00010637599165895081, 0.003687113293831672], -1),
        ([0.9558555295815506, 8.22774093187157e-06, 0.0441362426775175], 1),
        ([0.8145239710256796, 1.2720354410170553e-11, 0.18547602896160006], -1),
        ([4.985893619934107e-05, 8.312129654205218e-57, 0.9999501410638006], 1),
    ]
    roots_9p4 = [{"p_approx": p, "index": idx} for (p, idx) in roots_9p4_raw]
    for r in roots_9p4:
        p = np.array(r["p_approx"], dtype=float)
        err = np.linalg.norm(p - softmax_vec(A_9p4 @ softmax_vec(B_9p4.T @ p)), np.inf)
        assert err < 1e-12, f"9+4 residual too large: {err}"
    assert len(roots_9p4) == 13

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.9, 5.25))
    fig.subplots_adjust(left=0.065, right=0.98, bottom=0.175, top=0.88, wspace=0.22)

    # Dense grid on right-triangle simplex (p1, p2) with p0 = 1 - p1 - p2
    N_grid = 520
    xs = np.linspace(1e-4, 1.0 - 1e-4, N_grid)
    ys = np.linspace(1e-4, 1.0 - 1e-4, N_grid)
    P1, P2 = np.meshgrid(xs, ys)

    # ---- Left panel: -12 I_3 ----
    det_id = reduced_det_J_grid(A_id, B_id, 1.0, P1, P2)

    # Triangle outline
    tri = Polygon([[0, 0], [1, 0], [0, 1]], closed=True,
                  facecolor="#fafafa", edgecolor="#333333", linewidth=1.1, zorder=1)
    ax1.add_patch(tri)

    # Shade det J < 0
    ax1.contourf(P1, P2, det_id, levels=[-1e12, 0.0], colors=[C_SHADE], alpha=0.22, zorder=2)
    ax1.contour(P1, P2, det_id, levels=[0.0], colors=[C_SIGMA], linewidths=1.05, zorder=3)

    # Plot 13 roots
    for r in roots_id:
        p = r["p"]
        idx = r["index"]
        if idx > 0:
            ax1.scatter(p[1], p[2], s=42, c=C_POS, edgecolors="white", linewidths=0.7,
                        marker="o", zorder=6)
        else:
            ax1.scatter(p[1], p[2], s=40, c=C_NEG, edgecolors="white", linewidths=0.7,
                        marker="D", zorder=6)

    # Subtle annotations in upper-right empty space above hypotenuse
    ax1.text(0.56, 0.87, r"$\Delta_3(p),\; p_0 = 1 - p_1 - p_2$", fontsize=9,
             color="#333333", ha="left")
    ax1.text(0.56, 0.78, r"$7$ roots with $\det J > 0$", fontsize=8.6, color=C_POS, ha="left")
    ax1.text(0.56, 0.70, r"$6$ roots with $\det J < 0$", fontsize=8.6, color=C_NEG, ha="left")
    ax1.text(0.56, 0.61, r"$6$-cycle boundary sheets", fontsize=8.4, color="#555555",
             style="italic", ha="left")
    ax1.annotate(r"$\Sigma = \{\det J = 0\}$", xy=(0.45, 0.45), xytext=(0.56, 0.50),
                 fontsize=8.6, color=C_SIGMA,
                 arrowprops=dict(arrowstyle="->", color=C_SIGMA, lw=0.85, shrinkA=2, shrinkB=2))

    # Vertex labels (placed cleanly away from tick numbers)
    ax1.text(0.055, 0.048, r"$e_0$", fontsize=9.2, ha="left", va="bottom", color="#222222")
    ax1.text(0.995, 0.055, r"$e_1$", fontsize=9.2, ha="center", va="bottom", color="#222222")
    ax1.text(0.05, 0.995, r"$e_2$", fontsize=9.2, ha="left", va="center", color="#222222")

    ax1.set_title(r"(a) Anti-identity $A = B = -12 I_3$ ($13$ QREs, $\#\mathrm{Nash}=7$)", pad=12)
    ax1.set_xlabel(r"$p_1$")
    ax1.set_ylabel(r"$p_2$")
    ax1.set_xlim(-0.05, 1.05)
    ax1.set_ylim(-0.05, 1.05)
    ax1.set_aspect("equal")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # ---- Right panel: New 9 + 4 = 13 topology ----
    det_9p4 = reduced_det_J_grid(A_9p4, B_9p4, 1.0, P1, P2)

    tri2 = Polygon([[0, 0], [1, 0], [0, 1]], closed=True,
                   facecolor="#fafafa", edgecolor="#333333", linewidth=1.1, zorder=1)
    ax2.add_patch(tri2)

    ax2.contourf(P1, P2, det_9p4, levels=[-1e12, 0.0], colors=[C_SHADE], alpha=0.22, zorder=2)
    ax2.contour(P1, P2, det_9p4, levels=[0.0], colors=[C_SIGMA], linewidths=1.0, zorder=3)

    for r in roots_9p4:
        p = r["p_approx"]
        idx = r["index"]
        if idx > 0:
            ax2.scatter(p[1], p[2], s=36, c=C_POS, edgecolors="white", linewidths=0.65,
                        marker="o", zorder=6)
        else:
            ax2.scatter(p[1], p[2], s=34, c=C_NEG, edgecolors="white", linewidths=0.65,
                        marker="D", zorder=6)

    # Highlight zoomed corner region [0, 0.052]^2 on main axes
    z_lim = 0.052
    rect_x = [0, z_lim, z_lim, 0, 0]
    rect_y = [0, 0, z_lim, z_lim, 0]
    ax2.plot(rect_x, rect_y, color="#222222", lw=0.9, ls="--", zorder=7)

    # Annotate the 4 outer roots cleanly (well inside the triangle interior)
    ax2.annotate(r"outer $(e_1, e_2)$", xy=(0.985, 0.012), xytext=(0.50, 0.21),
                 fontsize=8.2, color="#333333",
                 arrowprops=dict(arrowstyle="->", color="#555555", lw=0.75))
    ax2.annotate(r"outer edge", xy=(0.19, 0.015), xytext=(0.27, 0.13),
                 fontsize=8.2, color="#333333",
                 arrowprops=dict(arrowstyle="->", color="#555555", lw=0.75))

    # Vertex labels (placed cleanly away from tick numbers)
    ax2.text(0.075, 0.042, r"$e_0$", fontsize=9.2, ha="left", va="bottom", color="#222222")
    ax2.text(0.995, 0.055, r"$e_1$", fontsize=9.2, ha="center", va="bottom", color="#222222")
    ax2.text(0.05, 0.995, r"$e_2$", fontsize=9.2, ha="left", va="center", color="#222222")

    ax2.set_title(r"(b) New $9 + 4$ topology ($13$ QREs, $\#\mathrm{Nash}=5$, $\lambda=1$)", pad=12)
    ax2.set_xlabel(r"$p_1$")
    ax2.set_ylabel(r"$p_2$")
    ax2.set_xlim(-0.05, 1.05)
    ax2.set_ylim(-0.05, 1.05)
    ax2.set_aspect("equal")
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    # ---- Zoomed inset in the clean upper-right space of ax2 ----
    ax_in = inset_axes(ax2, width="51%", height="51%", loc="upper right",
                       bbox_to_anchor=(0.0, -0.02, 0.99, 0.96), bbox_transform=ax2.transAxes)

    # Dedicated ultra-fine grid on the corner box [1e-5, 0.052]^2
    N_in = 420
    xi = np.linspace(1e-5, z_lim, N_in)
    yi = np.linspace(1e-5, z_lim, N_in)
    P1i, P2i = np.meshgrid(xi, yi)
    det_in = reduced_det_J_grid(A_9p4, B_9p4, 1.0, P1i, P2i)

    ax_in.set_facecolor("#fafafa")
    ax_in.contourf(P1i, P2i, det_in, levels=[-1e12, 0.0], colors=[C_SHADE], alpha=0.22, zorder=2)
    ax_in.contour(P1i, P2i, det_in, levels=[0.0], colors=[C_SIGMA], linewidths=0.95, zorder=3)

    # Plot the 9 corner roots inside inset
    corner_count = 0
    for r in roots_9p4:
        p = r["p_approx"]
        if p[0] > 0.95:
            corner_count += 1
            idx = r["index"]
            if idx > 0:
                ax_in.scatter(p[1], p[2], s=38, c=C_POS, edgecolors="white", linewidths=0.65,
                              marker="o", zorder=6)
            else:
                ax_in.scatter(p[1], p[2], s=36, c=C_NEG, edgecolors="white", linewidths=0.65,
                              marker="D", zorder=6)
    assert corner_count == 9, f"Expected 9 corner roots, got {corner_count}"

    ax_in.set_xlim(-0.0025, 0.050)
    ax_in.set_ylim(-0.0025, 0.050)
    ax_in.set_xticks([0.0, 0.02, 0.04])
    ax_in.set_yticks([0.0, 0.02, 0.04])
    ax_in.tick_params(labelsize=7.5)
    ax_in.set_title(r"Corner $3\times 3$ lattice ($p_0 > 0.95$)", fontsize=8.3, pad=3.5)
    ax_in.set_xlabel(r"$p_1$", fontsize=8, labelpad=1.5)
    ax_in.set_ylabel(r"$p_2$", fontsize=8, labelpad=1.5)
    ax_in.set_aspect("equal")

    # Connector arrow from corner box to inset
    ax2.annotate("", xy=(0.47, 0.50), xytext=(0.055, 0.055),
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=0.85, ls="--"))

    # Shared compact legend at bottom
    legend_handles = [
        Line2D([0], [0], marker="o", color="w", markerfacecolor=C_POS,
               markeredgecolor="white", markersize=7.5, label=r"Regular QRE ($\operatorname{sgn}\det J = +1$)"),
        Line2D([0], [0], marker="D", color="w", markerfacecolor=C_NEG,
               markeredgecolor="white", markersize=6.8, label=r"Regular QRE ($\operatorname{sgn}\det J = -1$)"),
        Line2D([0], [0], color=C_SIGMA, lw=1.2, label=r"Critical locus $\Sigma = \{\det J = 0\}$"),
        Polygon([[0, 0], [1, 0], [1, 1]], facecolor=C_SHADE, alpha=0.25, edgecolor="none",
                label=r"Negative-Jacobian region $\{\det J < 0\}$"),
    ]
    fig.legend(handles=legend_handles, loc="lower center", ncol=4, frameon=False,
               bbox_to_anchor=(0.51, 0.015), handletextpad=0.5, columnspacing=1.25)

    out_pdf = os.path.join(OUT_DIR, "fig1_3x3_topologies.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    print(f"[OK] Wrote {out_pdf}")


# ===========================================================================
# FIGURE 2: 3x4 Island-Split (19 QREs) + Asymmetric Rank-1 3x3 (7 QREs vs 5)
# ===========================================================================
def bary_to_xy(p0, p1, p2):
    """Map barycentric (p0, p1, p2) to equilateral triangle in R^2."""
    # Vertices: e0 = (0.5, sqrt(3)/2), e1 = (0, 0), e2 = (1, 0)
    x = 0.5 * p0 + 1.0 * p2
    y = (math.sqrt(3.0) / 2.0) * p0
    return x, y


def build_fig2():
    # Certified 3x4 globally non-degenerate unique-Nash island-split witness (lambda = 1/20)
    A_3x4 = np.array([[-1000, 1, -1, 1], [-1, -1002, 2, -1], [2, -1, -998, 0]], dtype=float)
    B_3x4 = np.array([[-1000, -1, 1, -140], [1, -1002, -2, -139], [-2, 1, -998, -141]], dtype=float)
    lam_3x4 = 1.0 / 20.0
    roots_3x4_raw = [
        ([9.18603711418614e-11, 1.9644312956211424e-12, 0.9999999999061753], 1),
        ([2.3196092238289537e-21, 0.06072759911426114, 0.9392724008857388], -1),
        ([9.829511004894562e-23, 0.46259341852713065, 0.5374065814728692], 1),
        ([4.153147046170513e-21, 0.9479210386720701, 0.05207896132792993], -1),
        ([2.0755934178509926e-12, 0.9999999998989915, 9.893291748033378e-11], 1),
        ([0.05233455485724783, 3.553733284360096e-21, 0.9476654451427522], -1),
        ([0.46263012202209264, 0.5373698779779075, 1.0877337509693683e-22], 1),
        ([0.06081589373154202, 0.939184106268458, 2.5773121221559604e-21], -1),
        ([0.5249680670367972, 9.112793592442609e-23, 0.47503193296320284], 1),
        ([0.9406252837330722, 2.411385008476348e-21, 0.059374716266927766], -1),
        ([0.9999999999465259, 4.931537875472802e-11, 4.158760705161355e-12], 1),
        ([0.9469824385333638, 0.05301756146663622, 4.437518366158803e-21], -1),
        ([0.4029653851162906, 0.36535632179134975, 0.23167829309235974], -1),
        ([0.5590152771317032, 0.22038389617058174, 0.2206008266977151], 1),
        ([0.39187104889063035, 0.23563142144518717, 0.3724975296641823], -1),
        ([0.3510376359717239, 0.3156948065826166, 0.3332675574456595], 1),
        ([0.21686927278275883, 0.22011355145859973, 0.5630171757586415], 1),
        ([0.22776790961774537, 0.37619083704238643, 0.3960412533398681], -1),
        ([0.216005356577925, 0.5677684118861299, 0.21622623153594503], 1),
    ]
    roots_3x4 = [{"p_approx": p, "index": idx} for (p, idx) in roots_3x4_raw]
    for r in roots_3x4:
        p = np.array(r["p_approx"], dtype=float)
        err = np.linalg.norm(p - softmax_vec(lam_3x4 * A_3x4 @ softmax_vec(lam_3x4 * B_3x4.T @ p)), np.inf)
        assert err < 1e-12, f"3x4 residual too large: {err}"
    assert len(roots_3x4) == 19

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.1, 5.15),
                                   gridspec_kw={"width_ratios": [1.05, 1.05]})
    fig.subplots_adjust(left=0.04, right=0.98, bottom=0.19, top=0.88, wspace=0.19)

    # ---- Left panel: 3x4 Island-Split in equilateral Delta_2(p) ----
    h = math.sqrt(3.0) / 2.0
    tri_pts = np.array([[0.5, h], [0.0, 0.0], [1.0, 0.0]])
    tri_patch = Polygon(tri_pts, closed=True, facecolor="#fafafa",
                        edgecolor="#222222", linewidth=1.15, zorder=1)
    ax1.add_patch(tri_patch)

    # Evaluate det J on fine equilateral grid
    N_eq = 480
    xg = np.linspace(0.0, 1.0, N_eq)
    yg = np.linspace(0.0, h, N_eq)
    XG, YG = np.meshgrid(xg, yg)
    P0 = YG / h
    P2 = XG - 0.5 * P0
    P1 = 1.0 - P0 - P2
    det_3x4 = reduced_det_J_grid(A_3x4, B_3x4, lam_3x4, P1, P2)

    ax1.contourf(XG, YG, det_3x4, levels=[-1e12, 0.0], colors=[C_SHADE], alpha=0.20, zorder=2)
    ax1.contour(XG, YG, det_3x4, levels=[0.0], colors=[C_SIGMA], linewidths=0.85, zorder=3)

    # Central island boundary lines p_i = c / M = 140 / 1000 = 0.14
    alpha_isl = 0.14
    # Three vertices of the inner island triangle {p_i >= alpha_isl}:
    # (1 - 2a, a, a), (a, 1 - 2a, a), (a, a, 1 - 2a)
    iv0 = bary_to_xy(1.0 - 2.0 * alpha_isl, alpha_isl, alpha_isl)
    iv1 = bary_to_xy(alpha_isl, 1.0 - 2.0 * alpha_isl, alpha_isl)
    iv2 = bary_to_xy(alpha_isl, alpha_isl, 1.0 - 2.0 * alpha_isl)
    island_poly = Polygon([iv0, iv1, iv2], closed=True,
                          facecolor="none",
                          edgecolor=C_ISLAND, linewidth=1.6, linestyle="--", zorder=5)
    ax1.add_patch(island_poly)

    # Plot all 19 certified regular equilibria
    n_pos = 0
    n_neg = 0
    for r in roots_3x4:
        p = r["p_approx"]
        rx, ry = bary_to_xy(p[0], p[1], p[2])
        if r["index"] > 0:
            n_pos += 1
            ax1.scatter(rx, ry, s=44, c=C_POS, edgecolors="white", linewidths=0.7,
                        marker="o", zorder=6)
        else:
            n_neg += 1
            ax1.scatter(rx, ry, s=40, c=C_NEG, edgecolors="white", linewidths=0.7,
                        marker="D", zorder=6)
    assert n_pos == 10 and n_neg == 9, f"Expected 10 (+1) and 9 (-1), got {n_pos}, {n_neg}"

    # Vertex labels & clean callouts
    ax1.text(0.5, h + 0.032, r"$e_1$", fontsize=9.8, ha="center", va="bottom")
    ax1.text(-0.03, -0.025, r"$e_2$", fontsize=9.8, ha="right", va="top")
    ax1.text(1.03, -0.025, r"$e_3$", fontsize=9.8, ha="left", va="top")

    ax1.annotate(r"Central island $\{p_i > c/M\}$" + "\n" + r"($7$ interior roots)",
                 xy=(0.61, 0.39), xytext=(0.86, 0.77),
                 fontsize=8.2, color=C_ISLAND, ha="center",
                 arrowprops=dict(arrowstyle="->", color=C_ISLAND, lw=0.95))
    ax1.text(0.14, 0.77, r"$12$ outer ring" + "\n" + r"roots ($6+,\,6-$)",
             fontsize=8.2, color="#444444", ha="center")

    ax1.set_title(r"(a) $3 \times 4$ Island-Split in $\Delta_2(p)$ ($19$ QREs, $\#\mathrm{Nash}=1$)", pad=10)
    ax1.set_xlim(-0.08, 1.08)
    ax1.set_ylim(-0.08, h + 0.09)
    ax1.set_aspect("equal")
    ax1.axis("off")

    # ---- Right panel: Asymmetric Rank-1 3x3 (7 QREs) vs Symmetric Rank-1 (5 QREs) ----
    w = np.array([0.0, 0.4, 1.0])
    u = np.array([-30.0, 0.0, 100.0])
    c = np.array([12.0, 0.0, -82.0])
    A_r1 = np.array([
        [1.1, -100.0, -100.0],
        [0.0, 0.0, 0.0],
        [-100.0, 0.0, 5.0],
    ])

    def g_asym(t_arr):
        out = np.empty_like(t_arr)
        for idx, t in enumerate(t_arr):
            q = softmax_vec(t * u + c)
            p = softmax_vec(A_r1 @ q)
            out[idx] = float(w @ p) - t
        return out

    # Symmetric shifted Rank-1 potential achieving sharp ceiling 5:
    # A = B = v v^T + c_s 1^T + 1 c_s^T with v = K * [0, 0.5, 1], c_s = -v^2 / 2.
    # In rescaled coordinate t = (v/K)^T p in [0, 1]:
    # p(t) = softmax(K^2 * (v_hat * t - 0.5 * v_hat^2)), g_sym(t) = v_hat^T p(t) - t.
    v_hat = np.array([0.0, 0.5, 1.0])
    K_sym = 4.6

    def g_sym(t_arr):
        out = np.empty_like(t_arr)
        for idx, t in enumerate(t_arr):
            p = softmax_vec((K_sym ** 2) * (v_hat * t - 0.5 * (v_hat ** 2)))
            out[idx] = float(v_hat @ p) - t
        return out

    # Exact bisection root finder (pure Python/NumPy)
    def find_roots_1d(fn, t_grid):
        vals = fn(t_grid)
        found = []
        for k in range(len(t_grid) - 1):
            if vals[k] == 0.0:
                found.append(float(t_grid[k]))
            elif vals[k] * vals[k + 1] < 0.0:
                a, b = float(t_grid[k]), float(t_grid[k + 1])
                fa = vals[k]
                for _ in range(70):
                    mid = 0.5 * (a + b)
                    fm = float(fn(np.array([mid]))[0])
                    if fa * fm <= 0.0:
                        b = mid
                    else:
                        a = mid
                        fa = fm
                r = 0.5 * (a + b)
                # Numerical derivative sign for Jacobian index
                eps = 1e-7
                slope = (float(fn(np.array([r + eps]))[0]) - float(fn(np.array([r - eps]))[0])) / (2 * eps)
                found.append((r, slope))
        return found

    t_plot = np.linspace(0.0, 1.04, 2400)
    y_asym = g_asym(t_plot)
    y_sym = g_sym(t_plot)

    roots_asym = find_roots_1d(g_asym, t_plot)
    roots_sym = find_roots_1d(g_sym, t_plot)
    assert len(roots_asym) == 7, f"Expected 7 asym roots, got {len(roots_asym)}"
    assert len(roots_sym) == 5, f"Expected 5 sym roots, got {len(roots_sym)}"

    ax2.axhline(0.0, color="#666666", lw=0.9, ls="-", zorder=1)
    ax2.plot(t_plot, y_sym, color=C_AMBER, lw=1.45, ls="--",
             label=r"Symmetric Rank-1 ceiling ($5$ roots)", zorder=3)
    ax2.plot(t_plot, y_asym, color=C_SIGMA, lw=1.8,
             label=r"Asymmetric Rank-1 witness ($7$ roots)", zorder=4)

    # Mark the 5 symmetric roots subtly as open circles
    for (r, _sl) in roots_sym:
        ax2.scatter(r, 0.0, s=26, facecolors="white", edgecolors=C_AMBER,
                    linewidths=1.2, zorder=5)

    # Mark the 7 asymmetric roots colored by Jacobian sign (sgn(1 - g'(t)) = sgn(-slope))
    for i_r, (r, sl) in enumerate(roots_asym):
        # F(t) = t - w^T p(t) = -g(t), so F'(t) = -g'(t)
        if -sl > 0:
            ax2.scatter(r, 0.0, s=46, c=C_POS, edgecolors="white", linewidths=0.7,
                        marker="o", zorder=7)
        else:
            ax2.scatter(r, 0.0, s=42, c=C_NEG, edgecolors="white", linewidths=0.7,
                        marker="D", zorder=7)

    # Annotate the interior plateau mechanism creating extra roots
    ax2.annotate(r"Interior action-$2$ plateau" + "\n" + r"($t \approx 0.40$)",
                 xy=(0.40, 0.015), xytext=(0.24, 0.25),
                 fontsize=8.2, color="#333333", ha="center",
                 arrowprops=dict(arrowstyle="->", color="#444444", lw=0.85))
    ax2.annotate(r"Extra $+2$ crossings" + "\n" + r"($5 \to 7$ roots)",
                 xy=(0.70, -0.015), xytext=(0.78, -0.25),
                 fontsize=8.2, color=C_NEG, ha="center",
                 arrowprops=dict(arrowstyle="->", color=C_NEG, lw=0.85))
    ax2.annotate("", xy=(0.802, -0.015), xytext=(0.79, -0.19),
                 arrowprops=dict(arrowstyle="->", color=C_NEG, lw=0.85))

    ax2.set_title(r"(b) Rank-1 $3\times 3$ scalar equation $g(t) = w^\top p(t) - t = 0$", pad=10)
    ax2.set_xlabel(r"$t = w^\top p$")
    ax2.set_ylabel(r"$g(t)$")
    ax2.set_xlim(0.0, 1.04)
    ax2.set_ylim(-0.36, 0.36)
    ax2.grid(True, linestyle=":", linewidth=0.55, alpha=0.55)
    ax2.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.92,
               edgecolor="#cccccc", fontsize=8.0)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    # Bottom shared marker legend
    legend_handles = [
        Line2D([0], [0], marker="o", color="w", markerfacecolor=C_POS,
               markeredgecolor="white", markersize=7.5, label=r"Index $+1$ QRE"),
        Line2D([0], [0], marker="D", color="w", markerfacecolor=C_NEG,
               markeredgecolor="white", markersize=6.8, label=r"Index $-1$ QRE"),
        Line2D([0], [0], color=C_ISLAND, lw=1.3, ls="--", label=r"Island boundary $p_i = c/M$"),
        Line2D([0], [0], color=C_SIGMA, lw=1.0, label=r"Critical locus $\Sigma = \{\det J = 0\}$"),
    ]
    fig.legend(handles=legend_handles, loc="lower center", ncol=4, frameon=False,
               bbox_to_anchor=(0.50, 0.018), handletextpad=0.5, columnspacing=1.5)

    out_pdf = os.path.join(OUT_DIR, "fig2_island_split_and_rank1.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    print(f"[OK] Wrote {out_pdf}")


# ===========================================================================
# FIGURE 3: Super-3^n Asymptotics (n = 2 .. 24)
# ===========================================================================
def mcmullen_nash_ub(n):
    """Exact McMullen polytope upper bound M(n, 2n) - 1 on mu_Nash(n, n)."""
    k = 2 * n
    return math.comb(k - (n + 1) // 2, n) + math.comb(k - (n + 2) // 2, n) - 1


def super3n_lb(n):
    """Exact Slack-Pinned Block-Multiplicative lower bound from Thm 5.3 (b in {1, 2, 3})."""
    if n == 2:
        return 3
    q, rem = divmod(n - 1, 3)
    c = {0: 1, 1: 3, 2: 11}[rem]
    return c * (39 ** q)


def build_fig3():
    ns = np.arange(2, 25)

    y_mcmullen = np.array([mcmullen_nash_ub(int(n)) for n in ns], dtype=float)
    y_dom = np.array([3 ** (int(n) - 1) for n in ns], dtype=float)
    y_anti = np.array([3 ** int(n) - 2 ** (int(n) + 1) + 2 for n in ns], dtype=float)
    y_island = np.array([3 ** int(n) - 2 ** int(n) for n in ns], dtype=float)
    y_super = np.array([super3n_lb(int(n)) for n in ns], dtype=float)

    # Sanity check crossover at n = 10
    idx10 = int(np.where(ns == 10)[0][0])
    assert int(y_super[idx10]) == 59319
    assert int(y_anti[idx10]) == 57003
    assert y_super[idx10] > y_anti[idx10]
    assert y_super[idx10 - 1] < y_anti[idx10 - 1]

    fig, ax = plt.subplots(figsize=(8.6, 5.05))
    fig.subplots_adjust(left=0.105, right=0.805, bottom=0.12, top=0.92)

    # Subtle shaded region below McMullen Nash upper bound
    ax.fill_between(ns, 1.0, y_mcmullen, color="#d5dbdb", alpha=0.32, zorder=1)

    ax.plot(ns, y_super, color=C_PURPLE, lw=2.2, marker="o", markersize=4.4,
            label=r"Slack-pinned lifting: $\Omega(39^{n/3}) \approx \Omega(3.391^n)$ ($n\times n$)", zorder=6)
    ax.plot(ns, y_island, color=C_ISLAND, lw=1.6, ls="--", marker="^", markersize=4.0,
            markevery=2, label=r"Rectangular island-split: $3^n - 2^n$ ($n\times(n+1)$)", zorder=5)
    ax.plot(ns, y_anti, color=C_POS, lw=1.7, ls="-", marker="s", markersize=3.8,
            markevery=2, label=r"Anti-identity: $3^n - 2^{n+1} + 2$ ($n\times n$)", zorder=4)
    ax.plot(ns, y_dom, color=C_AMBER, lw=1.55, ls="-.",
            label=r"1-round strictly dominated: $3^{n-1}$ ($n\times n$)", zorder=3)
    ax.plot(ns, y_mcmullen, color="#444444", lw=1.55, ls=":",
            label=r"McMullen Nash upper bound $M(n,2n)-1 \sim (2.598)^n$", zorder=2)

    ax.set_yscale("log")

    # Crossover vertical guide & highlight at n = 10
    ax.axvline(10, color="#888888", lw=0.95, ls="--", zorder=2)
    ax.scatter([10], [59319], s=85, facecolors="none", edgecolors=C_NEG,
               linewidths=1.8, zorder=8)
    ax.annotate(
        "Crossover at $n = 10$:\n"
        r"$39^3 = 59{,}319 > 57{,}003$" + "\n"
        r"($> 3^n - 2^{n+1} + 2\ \forall n \geq 10$)",
        xy=(10.0, 59319.0), xytext=(3.1, 4.5e6),
        fontsize=8.4, color=C_NEG,
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#fffaf9", edgecolor=C_NEG, lw=0.9),
        arrowprops=dict(arrowstyle="->", color=C_NEG, lw=1.05, connectionstyle="arc3,rad=0.16"),
        zorder=9,
    )

    # Right-margin asymptotic base labels (strictly outside plotting region, zero overlap)
    x_lbl = 24.45
    ax.text(x_lbl, y_super[-1] * 1.15, r"$\sim 3.391^n$", fontsize=8.8, color=C_PURPLE,
            va="center", ha="left", fontweight="bold")
    ax.text(x_lbl, y_anti[-1] * 1.05, r"$\sim 3.000^n$ (sq. & rect.)", fontsize=8.2, color=C_POS,
            va="center", ha="left")
    ax.text(x_lbl, y_dom[-1] * 0.65, r"$\frac{1}{3}\cdot 3^n$ (1-rd dom.)", fontsize=8.2, color=C_AMBER,
            va="center", ha="left")
    ax.text(x_lbl, y_mcmullen[-1] * 1.0, r"$\sim 2.598^n / \sqrt{n}$", fontsize=8.3, color="#444444",
            va="center", ha="left")

    ax.set_title(r"Exponential Separation Beyond $3^n$: Guaranteed Regular Logit QREs vs. Nash Bound", pad=10)
    ax.set_xlabel(r"Action dimension $n$")
    ax.set_ylabel(r"Guaranteed regular equilibria (log scale)")
    ax.set_xlim(1.7, 24.3)
    ax.set_ylim(2.0, 1.5e13)
    ax.set_xticks(range(2, 25, 2))
    ax.grid(True, which="major", linestyle=":", linewidth=0.6, alpha=0.6)
    ax.legend(loc="upper left", frameon=True, facecolor="white", framealpha=0.94,
              edgecolor="#cccccc", fontsize=8.1)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    out_pdf = os.path.join(OUT_DIR, "fig3_super3n_asymptotics.pdf")
    fig.savefig(out_pdf)
    plt.close(fig)
    print(f"[OK] Wrote {out_pdf}")


if __name__ == "__main__":
    build_fig1()
    build_fig2()
    build_fig3()
    print("All 3 figures generated successfully.")

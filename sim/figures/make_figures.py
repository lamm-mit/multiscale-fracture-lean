#!/usr/bin/env python3
"""Figures comparing the atomistic MD of the 1D fracture chain with the continuum and lattice theory.

Run runs.py first (data in sim/figures/data).  Figures go to sim/figures/out as PDF + PNG.
  python3 make_figures.py [fig1 fig2 ...]
"""
import os
import sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import style as C  # noqa: E402
from style import plt  # noqa: E402
from mdcore import (A0, K, RB, continuum_speed, lattice_R_over_Gamma, lattice_speed,  # noqa: E402
                    speed_limit)

DATA, OUT = os.path.join(HERE, "data"), os.path.join(HERE, "out", "earlier")
os.makedirs(OUT, exist_ok=True)
KP_COL = {0.003: C.NIGHT, 0.03: C.BLUE, 0.3: C.SKY}
KP_MK = {0.003: "o", 0.03: "s", 0.3: "D"}
DASH = (0, (3, 3))


def kp_label(kpk):
    return {0.003: "$k_p = 0.003\\,k$", 0.03: "$k_p = 0.03\\,k$", 0.3: "$k_p = 0.3\\,k$"}[kpk]


# ------------------------------------------------------------------ continuum, bilinear chain
def soft_continuum(k1f, eon, e0, kpk=0.003):
    """Softening chain, far field e0 > eps_on, tip zone on the stiff branch: tip balance
    (1 - a^2) e^2 = kp r^2/(k a0^2) with e the strain behind the tip, unloading shock from
    (e0, at rest) to (e, -v e): v e = s (e0 - e), s^2 = (sigma(e0) - e)/(e0 - e) (units k, c0).
    Returns (a, e) or (nan, nan) when no such state with e < eps_on exists."""
    rr = RB / A0
    sig = lambda e: e if e <= eon else eon + k1f * (e - eon)

    def res(e):
        s2 = (sig(e0) - e) / (e0 - e)
        al = np.sqrt(s2) * (e0 - e) / e
        return (1 - al ** 2) * e ** 2 - kpk * rr ** 2, al
    xs = np.linspace(1e-6, min(eon, e0) * 0.999999, 6001)
    fs = np.array([res(x)[0] for x in xs])
    i = np.where(np.sign(fs[1:]) != np.sign(fs[:-1]))[0]
    if not len(i):
        return np.nan, np.nan
    lo, hi = xs[i[-1]], xs[i[-1] + 1]
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if np.sign(res(mid)[0]) == np.sign(res(lo)[0]):
            lo = mid
        else:
            hi = mid
    a = res(lo)[1]
    return (a, lo) if 0 < a < 1 else (np.nan, np.nan)


def stiff_shock_speed(k1f, eon, e0, kpk=0.003):
    """Stiffening chain, c0 < v < c1 (README, intersonic_criterion_iff):
    (k1 d0^2/2)(c1 - v)/(c1 + v) = Gamma + (k1 - k)^2 d_on^2 / (2 (k1 - m v^2)), units k = m = 1."""
    d0, don, Gam = e0 * A0, eon * A0, kpk * RB ** 2 / 2
    c1 = np.sqrt(k1f)
    f = lambda a: (k1f * d0 ** 2 / 2) * (c1 - a) / (c1 + a) - Gam - (k1f - 1) ** 2 * don ** 2 / (2 * (k1f - a * a))
    lo, hi = 1.0 + 1e-9, c1 - 1e-9
    if f(lo) < 0:
        return np.nan
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if f(mid) > 0:
            lo = mid
        else:
            hi = mid
    return lo


# ------------------------------------------------------------------ Fig 1: model
def fig1():
    fig = plt.figure(figsize=(C.WIDTH, 2.0))
    ax = fig.add_axes([0.0, 0.0, 0.56, 0.92])
    C.figpanel(fig, 0.0, 1.0, "a", "Chain on Snapping Glue")
    n = np.arange(-9, 10)
    rng = n * 1.0
    tip = 0
    y_sub, y_ch = 0.0, 1.0
    # displacement drawn as lift-off: u ~ e^{-mu x} ahead, linear behind (schematic)
    lift = np.where(n > tip, 0.42 * np.exp(-(n - tip) / 2.2), 0.42 + 0.11 * (tip - n))
    ax.fill_between([-10, 10], -0.35, y_sub, color=C.MIST, linewidth=0)
    ax.plot([-10, 10], [y_sub, y_sub], color=C.NAVY, lw=1.0)
    ax.text(9.8, -0.22, "Rigid Substrate", ha="right", va="center", fontsize=6, color=C.MUTED)
    for x, l, nn in zip(rng, lift, n):
        if nn > tip:     # intact glue: zig-zag spring
            ys = np.linspace(y_sub, y_ch + l - 0.12, 9)
            xs = x + np.r_[0, 0.12 * (-1) ** np.arange(7), 0]
            ax.plot(xs, ys, color=C.BLUE, lw=.7)
        elif nn > tip - 3:   # snapped: stubs
            ax.plot([x, x], [y_sub, y_sub + .18], color=C.GRAY, lw=.7)
            ax.plot([x, x], [y_ch + l - .3, y_ch + l - .12], color=C.GRAY, lw=.7)
    ax.plot(rng, y_ch + lift, color=C.NAVY, lw=1.1, zorder=3)
    ax.scatter(rng, y_ch + lift, s=36, color=C.SKY, zorder=4, **C.EDGE)
    ax.annotate("", xy=(tip + .5, 2.65), xytext=(tip - 2.5, 2.65),
                arrowprops=dict(arrowstyle="-|>", color=C.NAVY, lw=1.0, mutation_scale=8))
    ax.text(tip - 1, 2.8, "Crack Tip, Speed $v$", ha="center", va="bottom", fontsize=6.5)
    ax.axvline(tip + .5, ymin=.08, ymax=.83, color=C.GRAY, lw=.6, ls=DASH)
    C.callout(ax, "Free Chain, Pre-Strain $\\varepsilon_0$\nBonds $k$ (and $k_1$ beyond $d_{on}$)", xytext=(-6.0, 2.85), colour=C.NAVY, fontsize=6)
    C.callout(ax, "Glue $k_p$ Snaps\nat $|u| = r$", xytext=(6.2, 2.3), colour=C.BLUE, fontsize=6)
    ax.set_xlim(-10, 10); ax.set_ylim(-.4, 3.15); ax.axis("off")
    ax.text(0, -.55, "Displacement drawn upward for clarity; it is along the chain", ha="center", va="top", fontsize=5.6, color=C.MUTED)
    # b: bond law
    bx = fig.add_axes([0.66, 0.16, 0.15, 0.62])
    d = np.linspace(0, 3, 200)
    for k1, col, ls, lab in ((2.0, C.NIGHT, "-", "Stiffening, $k_1 = 2k$"), (1.0, C.BLUE, "-", "Harmonic"),
                             (0.25, C.SKY, "-", "Softening, $k_1 = k/4$")):
        bx.plot(d, np.where(d < 1, d, 1 + k1 * (d - 1)), color=col, ls=ls, lw=1.1, label=lab)
    bx.axvline(1, color=C.GRAY, lw=.6, ls=DASH)
    bx.text(1.08, .2, "$d_{on}$", fontsize=6, color=C.MUTED)
    bx.set_xlabel("Bond Stretch $d / d_{on}$"); bx.set_ylabel("Bond Force / $k\\,d_{on}$")
    bx.set_xlim(0, 3); bx.set_ylim(0, 5.2)
    bx.legend(loc="upper left", fontsize=5.6, handlelength=1.2)
    C.panel(bx, "b", "Bond Law")
    # c: glue law
    cx = fig.add_axes([0.87, 0.16, 0.13, 0.62])
    u = np.linspace(0, 1.4, 300)
    cx.plot(u[u < 1], u[u < 1], color=C.BLUE, lw=1.1)
    cx.plot([1, 1], [1, 0], color=C.BLUE, lw=.8, ls=DASH)
    cx.plot(u[u >= 1], 0 * u[u >= 1], color=C.BLUE, lw=1.1)
    cx.fill_between(u[u < 1], 0, u[u < 1], color=C.MIST, lw=0)
    cx.text(.62, .2, "$\\Gamma = k_p r^2/2$", fontsize=6, ha="center")
    cx.set_xlabel("Displacement $u / r$"); cx.set_ylabel("Glue Force / $k_p r$")
    cx.set_xlim(0, 1.4); cx.set_ylim(0, 1.25)
    C.panel(cx, "c", "Glue Law")
    C.save(fig, OUT, "fig1_model")


# ------------------------------------------------------------------ Fig 2: harmonic speed and R(v)
def fig2():
    H = np.load(os.path.join(DATA, "harmonic_sweep.npy"))
    fig, axes = plt.subplots(1, 3, figsize=(C.WIDTH, 2.25), gridspec_kw={"wspace": .42})
    ax = axes[0]
    g = np.geomspace(1.0, 60, 400)
    ax.plot(g, continuum_speed(g, 1.0), color=C.INK, lw=1.0, label="Continuum, $R = \\Gamma$", zorder=2)
    for kpk in (0.003, 0.03, 0.3):
        gs = np.geomspace(1.5, 60, 60)
        al = np.array([lattice_speed(x, 1.0, kpk) for x in gs])
        if kpk == 0.3:
            ax.plot(gs, al, color=KP_COL[kpk], lw=.9, ls=DASH, zorder=2)
        sel = H[:, 0] == kpk
        ax.scatter(H[sel, 1], H[sel, 3], marker=KP_MK[kpk], s=13, color=KP_COL[kpk], zorder=4,
                   label="MD, " + kp_label(kpk), **C.EDGE)
    ax.plot([], [], color=C.SKY, lw=.9, ls=DASH, label="Lattice $R(v)$, $k_p = 0.3\\,k$")
    ax.set_xscale("log"); ax.set_xlim(1, 60); ax.set_ylim(0, 1.02)
    ax.set_xticks([1, 2, 5, 10, 20, 50]); ax.set_xticklabels(["1", "2", "5", "10", "20", "50"])
    ax.set_xlabel("Energy Release Ratio $G_0 / \\Gamma$"); ax.set_ylabel("Crack Speed $v / c_0$")
    ax.legend(loc="lower right", fontsize=5.4)
    i = np.where((H[:, 0] == 0.003) & (np.isclose(H[:, 1], 2.55)))[0][0]
    g_i = K * (H[i, 2] * A0) ** 2 / (0.003 * K * RB ** 2)
    C.callout(ax, f"Preprint Load: MD {H[i, 3]:.4f}\nContinuum {continuum_speed(g_i, 1.0):.4f}",
              xy=(H[i, 1], H[i, 3]), xytext=(2.4, .86), colour=C.NAVY, fontsize=5.6)
    ax.text(1.03, .05, "Lattice\nTrapping", fontsize=5.6, color=C.MUTED, va="bottom")
    C.panel(ax, "a", "Speed Against Load")

    bx = axes[1]
    al = np.linspace(.5, .985, 200)
    for kpk in (0.003, 0.03, 0.3):
        R = np.array([lattice_R_over_Gamma(a, kpk) for a in al])
        bx.plot(al, R, color=KP_COL[kpk], lw=1.0)
        sel = (H[:, 0] == kpk) & np.isfinite(H[:, 3])
        Rmd = H[sel, 1] * (1 - H[sel, 3]) / (1 + H[sel, 3])
        bx.scatter(H[sel, 3], Rmd, marker=KP_MK[kpk], s=13, color=KP_COL[kpk], zorder=4, **C.EDGE)
    bx.axhline(1, color=C.INK, lw=.8, ls=DASH)
    bx.set_yscale("log"); bx.set_ylim(.95, 3.2); bx.set_xlim(.0, 1.0)
    bx.set_yticks([1, 1.5, 2, 3]); bx.set_yticklabels(["1", "1.5", "2", "3"])
    bx.set_xlabel("Crack Speed $v / c_0$"); bx.set_ylabel("Resistance $R / \\Gamma$")
    handles = [plt.Line2D([], [], color=C.INK, lw=1.0, label="Lattice Theorem $(\\zeta_1/\\xi_1)^2$"),
               plt.Line2D([], [], marker="o", ls="", color=C.GRAY, markeredgecolor=C.INK, markeredgewidth=.3, label="MD, $G_0 (1-\\alpha)/(1+\\alpha)$"),
               plt.Line2D([], [], color=C.INK, lw=.8, ls=DASH, label="Continuum $R = \\Gamma$")]
    bx.legend(handles=handles, loc="upper left", fontsize=5.4)
    bx.text(.04, .30, "Theorem holds for $v \\geq c_0/2$", transform=bx.transAxes, fontsize=5.6, color=C.MUTED)
    bx.axvspan(0, .5, color=C.PALEST, lw=0, zorder=0)
    C.panel(bx, "b", "Fracture Resistance")

    cx = axes[2]
    for kpk in (0.003, 0.03, 0.3):
        sel = (H[:, 0] == kpk) & np.isfinite(H[:, 4])
        a = H[sel, 3]
        e_cont = RB / A0 * np.sqrt(kpk / (1 - a ** 2))
        cx.scatter(a, H[sel, 4] / e_cont, marker=KP_MK[kpk], s=13, color=KP_COL[kpk], zorder=4,
                   label=kp_label(kpk), **C.EDGE)
        aa = np.linspace(.5, .96, 100)
        cx.plot(aa, np.sqrt([lattice_R_over_Gamma(x, kpk) for x in aa]), color=KP_COL[kpk], lw=1.0)
    cx.axhline(1, color=C.INK, lw=.8, ls=DASH)
    cx.set_xlim(.2, 1); cx.set_ylim(.97, 1.45)
    cx.set_xlabel("Crack Speed $v / c_0$"); cx.set_ylabel("Emitted Strain / Continuum Value")
    cx.legend(loc="upper left", fontsize=5.4)
    C.statbox(cx, "Lines: lattice $\\sqrt{R/\\Gamma}$\nDashed: continuum\n$\\varepsilon = (r/a_0)\\sqrt{k_p/(k - m v^2)}$", x=.04, y=.62, colour=C.BLUE, fontsize=5.4)
    C.panel(cx, "c", "Strain Behind the Tip")
    C.save(fig, OUT, "fig2_harmonic_speed_resistance")


# ------------------------------------------------------------------ Fig 3: tip-zone profiles
def fig3():
    P = np.load(os.path.join(DATA, "profiles.npy"), allow_pickle=True)
    fig, axes = plt.subplots(1, 3, figsize=(C.WIDTH, 2.2), gridspec_kw={"wspace": .4})
    ax, bx, cx = axes
    for p in P[:3]:
        kpk = p['args'][0]; a = p['alpha']
        n, d = p['n'], p['stretch'] / p['eps_e']
        mu = np.sqrt(kpk / (1 - a ** 2))
        eta = np.linspace(0, 80, 300)
        if kpk < 0.3:
            ax.plot(n + .5, d, color=KP_COL[kpk], lw=1.0, label=kp_label(kpk) + f", $v = {a:.3f}\\,c_0$")
            ax.plot(eta, np.exp(-mu * eta), color=C.PALE, lw=1.6, ls=DASH, zorder=0)
        # displacement ahead (the chain is pulled to negative u)
        u = np.abs(p['u']); nn = np.arange(len(u)) - 600
        ahead = (nn >= 0) & (nn <= 45)
        bx.plot(nn[ahead], u[ahead] / RB, marker=KP_MK[kpk], ms=2.4, lw=0, color=KP_COL[kpk],
                markeredgecolor=C.INK, markeredgewidth=.2, label=kp_label(kpk))
        bx.plot(eta, np.exp(-mu * eta), color=KP_COL[kpk], lw=.8, ls=DASH)
    ax.axvline(0, color=C.GRAY, lw=.6)
    ax.set_xlim(-120, 60); ax.set_ylim(-.05, 1.3)
    ax.set_xlabel("Bond Position Relative to Tip"); ax.set_ylabel("Bond Stretch / Emitted Strain")
    ax.legend(loc="upper right", fontsize=5.2)
    ax.plot([], [], color=C.PALE, lw=1.6, ls=DASH, label="Continuum $e^{-\\mu\\eta}$")
    ax.text(-115, .12, "Wake", fontsize=6, color=C.MUTED); ax.text(12, .62, "Bonded,\nAhead", fontsize=6, color=C.MUTED)
    C.panel(ax, "a", "Stretch Profile")
    bx.set_yscale("log"); bx.set_ylim(3e-3, 1.5); bx.set_xlim(0, 46)
    bx.set_xlabel("Atoms Ahead of the Tip"); bx.set_ylabel("Displacement $u / r$")
    bx.plot([], [], color=C.INK, lw=.8, ls=DASH, label="Continuum, $\\mu = \\sqrt{k_p/(k - m v^2)}$")
    bx.legend(loc="upper right", fontsize=5.2)
    C.panel(bx, "b", "Cohesive Zone Ahead")
    # c: wake wave against the theorem: wavenumber xi1 and amplitude from the radiated energy
    #    (k A^2/2)(2(1 - cos xi1) - xi1 sin xi1) = Gamma (R/Gamma - 1), stretch amplitude 2 A sin(xi1/2)
    def xi_root(a):
        f = lambda xx: a * a * xx * xx - 2 * (1 - np.cos(xx))
        xs = np.linspace(1e-3, 2 * np.pi, 200001); fv = f(xs)
        i = np.where(np.sign(fv[1:]) != np.sign(fv[:-1]))[0]
        return xs[i[-1]]
    rows = []
    for p in P[:3]:
        kpk, a = p['args'][0], p['alpha']
        xi1 = xi_root(a); Rg = lattice_R_over_Gamma(a, kpk); Gam = kpk * K * RB ** 2 / 2
        A = np.sqrt(2 * Gam * (Rg - 1) / (K * (2 * (1 - np.cos(xi1)) - xi1 * np.sin(xi1))))
        Ad = 2 * A * np.sin(xi1 / 2) / (p['eps_e'] * A0)
        n, d = p['n'], p['stretch']
        sel = (n > -80) & (n < -5); x = n[sel]; y = d[sel] - d[sel].mean()
        M = np.column_stack([np.cos(xi1 * x), np.sin(xi1 * x)])
        cf = np.linalg.lstsq(M, y, rcond=None)[0]
        rows.append((kpk, np.hypot(*cf) / p['eps_e'], Ad))
        if kpk == 0.3:
            sel = (n > -150) & (n < -2); x = n[sel]; y = (d[sel] - d[(n > -80) & (n < -5)].mean()) / p['eps_e']
            ph = np.arctan2(cf[1], cf[0])
            xf = np.linspace(-150, -2, 2000)
            cx.plot(xf, Ad * np.cos((xi1 - np.pi) * xf - ph), color=C.NIGHT, lw=1.0, ls=DASH,
                    label="Theorem: $\\xi_1$ and Amplitude (Phase Fitted)", zorder=3)
            cx.scatter(x, (-1.0) ** x * y, s=5, color=C.SKY, lw=0, label="MD, $k_p = 0.3\\,k$", zorder=2)
            cx.text(.97, .97, f"$v = {a:.4f}\\,c_0$, $\\xi_1 = {xi1:.4f}$", transform=cx.transAxes, ha="right", va="top", fontsize=5.4, color=C.MUTED)
    cx.set_xlim(-150, 0); cx.set_ylim(-.62, .42)
    cx.set_xlabel("Bond Position Relative to Tip"); cx.set_ylabel("Staggered Ripple $(-1)^n\\,\\delta d / \\varepsilon$")
    cx.legend(loc="upper left", fontsize=5.0, bbox_to_anchor=(0, .92))
    txt = "Ripple Amplitude / $\\varepsilon$:   MD    Theorem\n" + "\n".join(
        f"$k_p = {kk:g}\\,k$:      {m:.4f}   {t:.4f}" for kk, m, t in rows)
    C.statbox(cx, txt, x=.04, y=.03, va="bottom", colour=C.BLUE, fontsize=5.0)
    xi_md, xi1 = rows, None
    C.panel(cx, "c", "Radiated Lattice Wave")
    C.save(fig, OUT, "fig3_tip_profiles")
    return xi_md, xi1


# ------------------------------------------------------------------ Fig 4: from rest
def fig4():
    R = np.load(os.path.join(DATA, "rise.npy"), allow_pickle=True)
    fig, axes = plt.subplots(1, 3, figsize=(C.WIDTH, 2.2), gridspec_kw={"wspace": .4})
    ax, bx, cx = axes
    cols = [C.SKY, C.BLUE, C.NIGHT, C.GRAY]
    for r, col in zip([x for x in R if x['eta'] == 0], cols):
        s = r['snaps']; c0 = r['c0']
        lab = f"$G_0/\\Gamma = {r['g']:g}$, " + ("$k_p = 0.003\\,k$" if r['kpk'] == 0.003 else "$k_p = 0.3\\,k$")
        ls = "-" if r['kpk'] == 0.003 else DASH
        ax.plot(s[:, 0] * c0, s[:, 1], color=col, lw=1.0, ls=ls, label=lab)
        t, nn = s[:, 0], s[:, 1]
        step = 20
        loc = np.array([((nn[i] + nn[i + step]) / 2, (nn[i + step] - nn[i]) / (t[i + step] - t[i]) / c0)
                        for i in range(0, len(nn) - step, step // 2)])
        bx.plot(loc[:, 0], loc[:, 1], color=col, lw=1.0, ls=ls)
        th = continuum_speed(r['g'], 1.0) if r['kpk'] == 0.003 else lattice_speed(r['g'], 1.0, 0.3)
        bx.axhline(th, color=col, lw=.6, ls=(0, (1, 1.5)))
    ax.set_xlabel("Time $t\\,c_0$ (Atom Spacings)"); ax.set_ylabel("Tip Position (Atoms)")
    ax.legend(loc="upper left", fontsize=5.2)
    C.panel(ax, "a", "Tip Trajectory from Rest")
    bx.set_xlabel("Crack Length (Atoms)"); bx.set_ylabel("Local Speed $v / c_0$")
    bx.set_xlim(0, 1800); bx.set_ylim(0, .8)
    bx.plot([], [], color=C.INK, lw=.6, ls=(0, (1, 1.5)), label="Steady Theory")
    bx.legend(loc="lower right", fontsize=5.2)
    C.callout(bx, "Brief Start-Up Burst, then\nApproach from Below", xytext=(1050, .5), colour=C.NAVY, fontsize=5.6)
    C.panel(bx, "b", "Approach to Steady Speed")
    for r, col in zip([x for x in R if x['kpk'] == 0.003 and x['g'] == 5.0], [C.NIGHT, C.BLUE, C.SKY]):
        s = r['snaps']; c0 = r['c0']; t, nn = s[:, 0], s[:, 1]
        step = 10
        loc = np.array([((t[i] + t[i + step]) / 2 * c0, (nn[i + step] - nn[i]) / (t[i + step] - t[i]) / c0)
                        for i in range(0, len(nn) - step, step // 2)])
        cx.plot(loc[:, 0], loc[:, 1], color=col, lw=1.0, label=f"Drag $\\eta = {r['eta']:g}$" + (" (Undamped)" if r['eta'] == 0 else ""))
    cx.set_xlabel("Time $t\\,c_0$ (Atom Spacings)"); cx.set_ylabel("Local Speed $v / c_0$")
    cx.set_ylim(0, .8); cx.legend(loc="center right", fontsize=5.2)
    cx.text(.04, .04, "$G_0/\\Gamma = 5$, $k_p = 0.003\\,k$", transform=cx.transAxes, fontsize=5.6, color=C.MUTED)
    C.panel(cx, "c", "With Atom Drag: No Steady State")
    C.save(fig, OUT, "fig4_from_rest")


# ------------------------------------------------------------------ Fig 5: nonlinear bonds
SOFT_COL = {0.25: C.SKY, 0.5: C.BLUE, 0.9: C.NAVY, 2.0: C.NIGHT}
SOFT_MK = {0.25: "o", 0.5: "s", 0.9: "^", 2.0: "D"}


def fig5():
    S = np.load(os.path.join(DATA, "softening_sweep.npy"))
    P = np.load(os.path.join(DATA, "profiles.npy"), allow_pickle=True)
    eon = 8e-4
    lim = speed_limit(0.003, eps_on=eon)
    fig, axes = plt.subplots(1, 3, figsize=(C.WIDTH, 2.35), gridspec_kw={"wspace": .42})
    ax, bx, cx = axes
    for k1f in (0.25, 0.5, 0.9, 2.0):
        sel = S[:, 0] == k1f
        x = S[sel, 2] / eon
        lab = {0.25: "$k_1 = k/4$", 0.5: "$k_1 = k/2$", 0.9: "$k_1 = 0.9\\,k$", 2.0: "$k_1 = 2k$ (Stiffening)"}[k1f]
        ax.scatter(x, S[sel, 3], marker=SOFT_MK[k1f], s=13, color=SOFT_COL[k1f], zorder=4, label=lab, **C.EDGE)
        e0s = np.geomspace(1.0001 * eon, 1.3e-2, 120)
        if k1f < 1:
            th = np.array([soft_continuum(k1f, eon, e)[0] for e in e0s])
            ax.plot(e0s / eon, th, color=SOFT_COL[k1f], lw=.9)
            ax.axhline(np.sqrt(k1f), color=SOFT_COL[k1f], lw=.6, ls=(0, (1, 1.5)))
        else:
            th = np.array([stiff_shock_speed(k1f, eon, e) for e in e0s])
            ax.plot(e0s / eon, th, color=SOFT_COL[k1f], lw=.9)
            ax.axhline(np.sqrt(k1f), color=SOFT_COL[k1f], lw=.6, ls=(0, (1, 1.5)))
        bx.scatter(x, S[sel, 4] / eon, marker=SOFT_MK[k1f], s=13, color=SOFT_COL[k1f], zorder=4, **C.EDGE)
    ax.axhline(lim, color=C.INK, lw=.8, ls=DASH)
    ax.axhline(1, color=C.GRAY, lw=.5)
    ax.text(13.5, lim + .006, f"Speed Limit {lim:.4f} (Theorem)", ha="right", va="bottom", fontsize=5.4)
    ax.text(13.5, 1.0 + .012, "$c_0$", ha="right", va="bottom", fontsize=5.2, color=C.MUTED)
    ax.set_xscale("log"); ax.set_xlim(1, 14); ax.set_ylim(.55, 1.45)
    ax.set_xticks([1, 2, 5, 10]); ax.set_xticklabels(["1", "2", "5", "10"])
    ax.set_xlabel("Far-Field Strain $\\varepsilon_0 / \\varepsilon_{on}$"); ax.set_ylabel("Crack Speed $v / c_0$")
    hl, lb = ax.get_legend_handles_labels()
    hl += [plt.Line2D([], [], color=C.INK, lw=.9), plt.Line2D([], [], color=C.INK, lw=.6, ls=(0, (1, 1.5)))]
    lb += ["Continuum Jump Conditions", "$c_1$ of Each Chain"]
    ax.legend(hl, lb, loc="upper left", fontsize=5.0, ncol=1)
    C.panel(ax, "a", "Speed Against Load")
    bx.axhline(1, color=C.INK, lw=.8, ls=DASH)
    bx.set_ylim(0, 6.6)
    bx.set_xscale("log"); bx.set_xlim(1, 14); bx.set_xticks([1, 2, 5, 10]); bx.set_xticklabels(["1", "2", "5", "10"])
    bx.set_xlabel("Far-Field Strain $\\varepsilon_0 / \\varepsilon_{on}$"); bx.set_ylabel("Wake Strain / $\\varepsilon_{on}$")
    C.callout(bx, "$k_1 \\leq k/2$: Speed Saturates,\nWake Pinned at $d_{on}$", xy=(7, 1.04), xytext=(4.6, .42), colour=C.SKY, fontsize=5.6)
    C.callout(bx, "$k_1 \\geq 0.9\\,k$: Speed Climbs,\nWake Far Past $d_{on}$", xy=(8, 4.6), xytext=(2.2, 5.4), colour=C.NAVY, fontsize=5.6)
    C.panel(bx, "b", "Strain Behind the Tip")
    for p, col, lab in ((P[3], C.SKY, "$k_1 = k/4$, Saturated"), (P[6], C.NAVY, "$k_1 = 0.9\\,k$, Climbing")):
        cx.plot(p['n'] + .5, p['stretch'] / eon, color=col, lw=.9, label=lab + f", $v = {p['alpha']:.3f}\\,c_0$")
    cx.axhline(1, color=C.INK, lw=.8, ls=DASH)
    cx.text(55, 1.07, "$d_{on}$", fontsize=6, ha="right")
    cx.axvline(0, color=C.GRAY, lw=.6)
    cx.set_xlim(-300, 60); cx.set_ylim(-.1, 4.2)
    cx.set_xlabel("Bond Position Relative to Tip"); cx.set_ylabel("Bond Stretch / $d_{on}$")
    cx.legend(loc="upper left", fontsize=5.0)
    C.panel(cx, "c", "Tip-Zone Bonds")
    C.save(fig, OUT, "fig5_nonlinear_regimes")


# ------------------------------------------------------------------ Fig 6: space-time maps
def fig6():
    from matplotlib.colors import LinearSegmentedColormap
    cmap = LinearSegmentedColormap.from_list("orbit", ["white", C.PALE, C.SKY, C.BLUE, C.NAVY, C.NIGHT])
    names = [("harmonic", "Harmonic, $k_p = 0.003\\,k$"), ("supersonic", "Softening $k_1 = k/4$: Faster than $c_1$"),
             ("climb", "Softening $k_1 = 0.9\\,k$"), ("stiffening", "Stiffening $k_1 = 2k$: Faster than $c_0$")]
    fig, axes = plt.subplots(1, 4, figsize=(C.WIDTH, 2.6), gridspec_kw={"wspace": .32})
    for ax, (nm, title), letter in zip(axes, names, "abcd"):
        D = np.load(os.path.join(DATA, f"xt_{nm}.npz"))
        st = D['stretch']; NF = int(D['NF']); c0 = float(D['c0']); dt = float(D['frame_dt'])
        lo, hi = NF - 900, NF + 1500
        sub = st[:, lo:hi]
        scale = float(D['eps0'])          # stretch stored as strain
        T = sub.shape[0] * dt
        ax.imshow(sub / scale, origin="lower", aspect="auto", cmap=cmap, vmin=0, vmax=1.2,
                  extent=[lo - NF, hi - NF, 0, T * c0], interpolation="nearest", rasterized=True)
        s = D['snaps']
        tt = np.linspace(0, T, 10)
        k1 = float(D['k1']); c1 = np.sqrt(k1)
        ax.plot(-tt * c0, tt * c0, color=C.INK, lw=.6, ls=DASH)
        if abs(k1 - float(D['k'])) > 1e-9:
            ax.plot(-tt * c1, tt * c0, color=C.INK, lw=.6, ls=(0, (1, 1.5)))
            ax.plot(tt * c1, tt * c0, color=C.INK, lw=.6, ls=(0, (1, 1.5)))
        ax.plot(tt * c0, tt * c0, color=C.INK, lw=.6, ls=DASH)
        ax.set_xlim(lo - NF, hi - NF); ax.set_ylim(0, T * c0)
        ax.set_xlabel("Atom Index $n - n_0$")
        if letter == "a":
            ax.set_ylabel("Time $t\\,c_0$")
        ax.text(.97, .04, f"$v = {float(D['alpha']):.3f}\\,c_0$", transform=ax.transAxes, ha="right", fontsize=5.8,
                bbox=dict(boxstyle="round,pad=0.25", fc="white", ec=C.RULE, lw=.5))
        if nm == "supersonic":
            C.callout(ax, "Crack Outruns\nRays at $c_1$", xy=(1000, 1180), xytext=(950, 450), colour=C.SKY, fontsize=5.4)
            C.callout(ax, "Unloading\nShock", xy=(-640, 900), xytext=(-560, 1300), colour=C.NAVY, fontsize=5.4)
        if nm == "harmonic":
            C.callout(ax, "Relief Wave\nat $c_0$", xy=(-700, 700), xytext=(-560, 1300), colour=C.NAVY, fontsize=5.4)
            C.callout(ax, "Crack Tip", xy=(800, 1200), xytext=(950, 450), colour=C.BLUE, fontsize=5.4)
        C.panel(ax, letter, title)
    handles = [plt.Line2D([], [], color=C.INK, lw=.6, ls=DASH, label="Rays at $c_0$"),
               plt.Line2D([], [], color=C.INK, lw=.6, ls=(0, (1, 1.5)), label="Rays at $c_1$")]
    sm = plt.cm.ScalarMappable(cmap=cmap, norm=plt.Normalize(0, 1.2))
    cb = fig.colorbar(sm, ax=axes, fraction=.02, pad=.015)
    cb.set_label("Bond Stretch / Far-Field Stretch"); cb.outline.set_linewidth(.4)
    fig.legend(handles=handles, loc="lower center", ncol=2, bbox_to_anchor=(.45, -.12))
    C.save(fig, OUT, "fig6_space_time")


# ------------------------------------------------------------------ Fig 7: viscous wake
C.INCLUDE["fig7_viscous_wake"] = .68


def fig7():
    P = np.load(os.path.join(DATA, "profiles.npy"), allow_pickle=True)
    eon = 8e-4
    fig, axes = plt.subplots(1, 2, figsize=(C.WIDTH * .68, 2.2), gridspec_kw={"wspace": .38})
    ax, bx = axes
    for p, col in zip(P[3:6], (C.SKY, C.BLUE, C.NIGHT)):
        nu = p['args'][5]
        ax.plot(p['n'] + .5, p['stretch'] / eon, color=col, lw=.9,
                label=(f"Bond Viscosity {nu:g}" + (" (Undamped)" if nu == 0 else "")) + f", Speed {p['alpha']:.4f} $c_0$")
        bx.plot(p['n'] + .5, p['stretch'] / eon, color=col, lw=.9)
    for a in (ax, bx):
        a.axhline(1, color=C.INK, lw=.7, ls=DASH)
        a.axvline(0, color=C.GRAY, lw=.6)
        a.set_xlabel("Bond Position Relative to Tip")
    ax.set_xlim(-500, 50); ax.set_ylim(-.05, 1.25)
    ax.set_ylabel("Bond Stretch / $d_{on}$")
    ax.legend(loc="lower left", fontsize=5.2)
    C.panel(ax, "a", "Wake, Softening $k_1 = k/4$")
    bx.set_xlim(-120, 10); bx.set_ylim(.9, 1.1)
    C.callout(bx, "Undamped: Bonds Dip\nBack Below $d_{on}$", xy=(-40, .92), xytext=(-75, 1.075), colour=C.SKY, fontsize=5.6)
    C.panel(bx, "b", "Near the Tip")
    C.save(fig, OUT, "fig7_viscous_wake")


if __name__ == "__main__":
    which = sys.argv[1:] or ["fig1", "fig2", "fig3", "fig4", "fig5", "fig6", "fig7"]
    for w in which:
        r = globals()[w]()
        if r is not None:
            print(w, r)

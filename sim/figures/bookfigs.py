#!/usr/bin/env python3
"""Book figures of Sec. 6.4 (Buehler, Atomistic Modeling of Materials Failure, 2008) redone with
the MD engine (mdcore.py) and the theory, with the proved lattice results overlaid.

  python3 bookfigs.py run      # MD runs -> data/book_*.npy / .npz
  python3 bookfigs.py plot     # out/book_fig6_*.pdf/.png

Book variables: sigma0 (applied stress), E = k a0, eps0, eps_e (emitted strain), alpha = v/c0,
R(alpha)/R0, r_on (onset distance, eps_on = (r_on - a0)/a0), El/Eg = 4 (beta = -3/4),
alpha_g = v/c_g, alpha_l = v/c_l, r_hat = snapping distance of the glue, strain shown as 1 + eps.
"""
import os
import sys
import numpy as np
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from mdcore import simulate, A0, K, lattice_R_over_Gamma, lattice_speed, speed_limit  # noqa: E402

DATA, OUT = os.path.join(HERE, "data"), os.path.join(HERE, "out")
os.makedirs(DATA, exist_ok=True); os.makedirs(OUT, exist_ok=True)
EL = K * A0                       # Young's modulus of the chain, 32.07
KP_BOOK = 0.1 * K                 # 2.8573, Fig. 6.15 and 6.20
RHAT_H = 0.008                    # glue snapping distance, harmonic runs
RHAT_S = 0.001                    # supersonic runs (Fig. 6.20)
SIG_S = 0.1                       # applied stress, supersonic runs


def eps0_bilinear(sig, eon):
    """Eq. (6.55), El/Eg = 4."""
    return sig / EL if sig / EL < eon else 4 * sig / EL - 3 * eon


# ------------------------------------------------------------------ runs
def _harm(G):
    """harmonic chain, kp = 0.1 k, load given as G0/R0 (R0 = kp rhat^2/2 per bond)."""
    d0 = np.sqrt(G * KP_BOOK * RHAT_H ** 2 / K)
    o = simulate(kp=KP_BOOK, r_break=RHAT_H, eps0=d0 / A0, NF=6000, NB=9000)
    a = o.get('alpha', np.nan)
    T, NF, tip, u = o['T'], o['NF'], o['tip'], o['u']
    st = (u[1:] - u[:-1]) / A0
    lo = int(NF - 0.4 * o['c0'] * T); hi = tip - 60
    ee = np.median(st[lo:hi]) if hi > lo + 50 else np.nan
    return G, o['eps0'], a, ee


def _super(ron):
    eon = (ron - A0) / A0
    e0 = eps0_bilinear(SIG_S, eon)
    o = simulate(k1=0.25 * K, eps_on=eon, kp=KP_BOOK, r_break=RHAT_S, eps0=e0, NF=2000, NB=3000)
    a = o['alpha']; w = o['speed']; T, NF, tip = o['T'], o['NF'], o['tip']
    u, v = o['u'], o['v']
    st = (u[1:] - u[:-1]) / A0
    cg = np.sqrt(0.25 * K)                             # atoms per time
    l1, h1 = int(NF + cg * T + 0.25 * (w - cg) * T), tip - 15
    l2, h2 = int(NF - 0.5 * cg * T), int(NF + 0.5 * cg * T)
    return dict(ron=ron, eon=eon, eps0=o['eps0'], alpha=a, w=w,
                e1=np.median(st[l1:h1]), e2=np.median(st[l2:h2]),
                v1=np.median(v[l1:h1]), v2=np.median(v[l2:h2]))


def run():
    Gs = (1.12, 1.25, 1.5, 2.0, 3.0, 5.0, 8.0, 12.0, 20.0, 30.0, 50.0, 100.0, 200.0, 400.0)
    rons = (1.12265, 1.12275, 1.12285, 1.123, 1.12325, 1.1235, 1.124, 1.1245, 1.125, 1.1255, 1.126, 1.1275)
    with Pool(4) as p:
        H = p.map(_harm, Gs)
        S = p.map(_super, rons)
    np.save(os.path.join(DATA, "book_harmonic.npy"), np.array(H))
    np.save(os.path.join(DATA, "book_super.npy"), np.array(S, dtype=object), allow_pickle=True)
    for h in H:
        print("G0/R0 %6.2f eps0 %.3e alpha %.4f eps_e/eps0 %.4f" % (h[0], h[1], h[2], h[3] / h[1]))
    for s in S:
        print({k: (round(v, 6) if isinstance(v, float) else v) for k, v in s.items()})
    # Fig. 6.16: suddenly stopping crack. sigma0 = 0.15 (eps0 = 0.0047), alpha ~ 0.9; free atoms
    # 100..550, crack forced to stop at x = 790 (glue unbreakable beyond).
    NF, NB = 450, 350
    rb = np.full(NF + NB, 0.0035); rb[NF + (790 - 550):] = 1e9
    o = simulate(kp=KP_BOOK, r_break=rb, eps0=0.15 / EL, NF=NF, NB=NB, T=100.0, snap_dt=0.5)
    np.savez_compressed(os.path.join(DATA, "book_stop.npz"), u=o['frames_u'], dt=o['frame_dt'],
                        snaps=o['snaps'], NF=NF, eps0=o['eps0'])
    print("stop run: alpha", o.get('alpha'), "snapped", len(o['snaps']))
    # Fig. 6.21: supersonic crack, r_on = 1.124; free atoms 100..210, glued 210..
    ron = 1.124; eon = (ron - A0) / A0
    NF, NB = 110, 400
    o = simulate(k1=0.25 * K, eps_on=eon, kp=KP_BOOK, r_break=RHAT_S, eps0=eps0_bilinear(SIG_S, eon),
                 NF=NF, NB=NB, T=60.0, snap_dt=0.5)
    np.savez_compressed(os.path.join(DATA, "book_super_seq.npz"), u=o['frames_u'], dt=o['frame_dt'],
                        snaps=o['snaps'], NF=NF, eps0=o['eps0'], eon=eon)
    s = o['snaps']; sel = s[:, 1] > 20
    print("sequence run: alpha_g", 2 * np.polyfit(s[sel, 0], s[sel, 1], 1)[0] / np.sqrt(K))


# ------------------------------------------------------------------ plots
def plot():
    import style as C
    from style import plt
    DASH = (0, (3, 3))
    _save = C.save

    def save(fig, folder, name):
        C.INCLUDE[name] = min(1.0, fig.get_size_inches()[0] / C.WIDTH)
        _save(fig, folder, name)
    C.save = save
    RED, BLUE = C.SKY, C.NIGHT          # book: red = simulation, blue = theory; here light/dark blue

    def boxed(ax):
        for sp in ("top", "right"):
            ax.spines[sp].set_visible(True)

    # ---------- Fig 6.11: model
    fig = plt.figure(figsize=(C.WIDTH * .62, 2.2))
    ax = fig.add_axes([0, 0, 1, 1]); ax.axis("off")
    xs = np.arange(0, 16) * 1.0
    ax.add_patch(plt.Rectangle((5.6, -2.6), 10.4, 2.2, facecolor=C.MIST, edgecolor=C.NAVY, lw=.8))
    ax.text(10.8, -1.5, "Rigid Substrate", ha="center", va="center", fontsize=7, color=C.MUTED)
    for x in xs[6:]:
        yy = np.linspace(-.4, -.12, 7); ax.plot(x + .1 * (-1) ** np.arange(7), yy, color=C.GRAY, lw=.9)
    ax.plot(xs, 0 * xs, color=C.NIGHT, lw=3.2, solid_capstyle="round", zorder=2)
    ax.scatter(xs, 0 * xs, s=70, facecolor="white", edgecolor=C.NIGHT, linewidths=1.6, zorder=3)
    ax.annotate("", xy=(-1.9, 0), xytext=(-.25, 0), arrowprops=dict(arrowstyle="-|>", color=C.SKY, lw=2.2, mutation_scale=10))
    ax.text(-2.1, .45, "$\\sigma_0$", fontsize=10, color=C.SKY)
    ax.annotate("", xy=(3.0, -1.5), xytext=(-1.5, -1.5), arrowprops=dict(arrowstyle="-|>", color=C.NIGHT, lw=1.4, mutation_scale=10))
    ax.text(3.2, -1.5, "$x$", fontsize=9, va="center")
    yy = np.linspace(-3.35, -3.05, 7); ax.plot(2.0 + .1 * (-1) ** np.arange(7), yy, color=C.GRAY, lw=.9)
    ax.text(2.6, -3.2, "Weak Atomic Bonds (Glue $k_p$, Snaps at $\\hat r$)", fontsize=7, va="center")
    ax.plot([1.7, 2.3], [-3.8, -3.8], color=C.NIGHT, lw=3.2); ax.text(2.6, -3.8, "Strong Atomic Bonds ($k$, Never Break)", fontsize=7, va="center")
    ax.set_xlim(-2.6, 16.4); ax.set_ylim(-4.1, .9); ax.set_aspect("equal")
    C.save(fig, OUT, "book_fig6_11_model")

    # ---------- Fig 6.14 and 6.15
    H = np.load(os.path.join(DATA, "book_harmonic.npy"))
    G, e0, a, ee = H.T
    ok = np.isfinite(a)
    fig, ax = plt.subplots(figsize=(2.6, 2.4))
    al = np.linspace(0, 1, 200)
    ax.plot(al, 1 / (1 + al), color=BLUE, lw=1.6, label="Theory, $\\varepsilon_e/\\varepsilon_0 = 1/(1+\\alpha)$")
    ax.scatter(a[ok], (ee / e0)[ok], s=22, color=RED, zorder=3, label="Atomistic Simulation", **C.EDGE)
    ax.set_xlim(0, 1); ax.set_ylim(.5, 1.0)
    ax.set_xlabel("$\\alpha = v/c_0$"); ax.set_ylabel("Emitted Strain Wave $\\varepsilon_e/\\varepsilon_0$")
    ax.legend(loc="upper right", fontsize=6)
    C.clean(ax, "both")
    C.panel(ax, "", "Ratio of Emitted Strain Wave to Initial Strain")
    C.save(fig, OUT, "book_fig6_14_emitted_strain")

    fig, ax = plt.subplots(figsize=(2.6, 2.4))
    Rmd = G * (1 - a) / (1 + a)
    alr = np.linspace(.5, .995, 300)
    ax.plot(alr, [lattice_R_over_Gamma(x, 0.1) for x in alr], color=BLUE, lw=1.4,
            label="Lattice Theorem $(\\zeta_1/\\xi_1)^2$ (Proved)")
    ax.axhline(1, color=C.SKY, lw=1.6, ls=DASH, label="$R_0$ (Continuum)")
    ax.scatter(a[ok], Rmd[ok], s=22, color=C.NAVY, zorder=3, label="$R(\\alpha)$, MD", **C.EDGE)
    ax.set_xlim(0, 1); ax.set_ylim(.8, 2.8)
    ax.set_xlabel("Crack Speed $\\alpha = v/c_0$"); ax.set_ylabel("Dynamic Fracture Toughness $R(\\alpha)/R_0$")
    ax.legend(loc="upper left", fontsize=6)
    C.clean(ax, "both")
    C.panel(ax, "", "$R(\\alpha)$ for $k_p = 2.8573$")
    C.save(fig, OUT, "book_fig6_15_resistance")

    # ---------- Fig 6.16: suddenly stopping crack (4 x 2)
    D = np.load(os.path.join(DATA, "book_stop.npz"))
    U = D['u']; fdt = float(D['dt']); NF = int(D['NF'])
    times = (0, 10, 20, 30, 45, 60, 75, 90)
    fig, axes = plt.subplots(4, 2, figsize=(C.WIDTH * .62, 4.6), sharex=True, sharey=True,
                             gridspec_kw={"hspace": .25, "wspace": .12})
    for ax, t in zip(axes.flat, times):
        f = max(0, int(round(t / fdt)) - 1)
        u = U[f]
        eps = (u[2:] - u[:-2]) / (2 * A0)
        x = np.arange(1, len(u) - 1) + 100
        ax.plot(x, 1 + eps, color=C.SKY, lw=.8)
        ax.axvline(550, color=C.NIGHT, lw=.6)
        ax.axvline(790, color=C.GRAY, lw=.6, ls=DASH)
        ax.text(.03, .1, f"$t = {t}$", transform=ax.transAxes, fontsize=6, color=C.MUTED)
        ax.set_xlim(0, 900); ax.set_ylim(.9995, 1.006)
        ax.set_yticks([1, 1.002, 1.004, 1.006]); ax.set_yticklabels(["1", "1.002", "1.004", "1.006"])
        boxed(ax); C.clean(ax, "both")
    for ax in axes[:, 0]:
        ax.set_ylabel("$\\varepsilon$")
    for ax in axes[-1]:
        ax.set_xlabel("$x$")
    axes[0, 0].text(560, 1.0052, "Initial Tip", fontsize=5.5, color=C.NIGHT)
    axes[0, 1].text(800, 1.0052, "Stop", fontsize=5.5, color=C.MUTED)
    fig.suptitle("Strain Field near a Suddenly Stopping 1D Crack", fontsize=7.5, y=.93)
    C.save(fig, OUT, "book_fig6_16_stopping_crack")

    # ---------- Fig 6.20: alpha_g vs r_on and tip strains
    S = list(np.load(os.path.join(DATA, "book_super.npy"), allow_pickle=True))
    ron = np.array([s['ron'] for s in S]); ag = np.array([2 * s['alpha'] for s in S])
    fig, (ax, bx) = plt.subplots(2, 1, figsize=(3.0, 4.4), sharex=False, gridspec_kw={"hspace": .35})
    rr = np.linspace(1.1226, 1.1282, 400)
    lim = np.array([2 * speed_limit(0.1, r=RHAT_S, eps_on=(r - A0) / A0) for r in rr])
    lim[lim == 0] = np.nan
    ax.plot(rr, lim, color=C.NAVY, lw=1.0, label="Lattice Speed Limit (Theorem)")
    ax.axhline(2, color=C.SKY, lw=1.4, ls=DASH); ax.axhline(1, color=C.NIGHT, lw=1.4, ls=DASH)
    ax.text(1.1231, 2.03, "Local", fontsize=6, color=C.SKY); ax.text(1.1231, .87, "Global", fontsize=6, color=C.NIGHT)
    ax.scatter(ron, ag, s=24, color=C.SKY, zorder=3, label="MD", **C.EDGE)
    ax.set_xlim(1.1226, 1.1282); ax.set_ylim(.8, 2.1)
    ax.set_xlabel("$r_{on}$"); ax.set_ylabel("$\\alpha_g$")
    ax.legend(loc="lower right", fontsize=5.6)
    boxed(ax); C.clean(ax, "both"); C.panel(ax, "a")
    # theory (continuum, given the MD speed as in the book): case 2 eps1 = eps_on,
    # eps2 = (eps0 + eps_on (1 - alpha_g))/2; case 1 jump conditions (soft far field) or
    # eps_t = eps0/(1 + alpha_l) (harmonic far field)
    e1_th, e2_th, case = [], [], []
    for s in S:
        eon, e0, al = s['eon'], s['eps0'], s['alpha']
        if s['e1'] < eon * 0.999 and abs(s['e1'] - s['e2']) < 0.05 * s['e1'] + 1e-5 or e0 < eon:
            case.append(1)
            if e0 < eon:
                et = e0 / (1 + al)
            else:
                et = soft_theory(0.25, eon, e0, RHAT_S, 0.1)[1]
            e1_th.append(et); e2_th.append(et)
        else:
            case.append(2)
            e1_th.append(eon); e2_th.append((e0 + eon * (1 - 2 * al)) / 2)
    case = np.array(case); e1_th = np.array(e1_th); e2_th = np.array(e2_th)
    e1 = np.array([s['e1'] for s in S]); e2 = np.array([s['e2'] for s in S])
    c2 = (case == 2) & (ag > 1.01); c1 = case == 1
    bx.scatter(ron[c2], 1 + e1[c2], s=24, color=C.NIGHT, label="Simulation $\\varepsilon_t^{(1)}$", zorder=3, **C.EDGE)
    bx.scatter(ron[c2], 1 + e1_th[c2], s=26, marker="x", color=C.NIGHT, lw=1.0, label="Predicted $\\varepsilon_t^{(1)}$", zorder=4)
    bx.scatter(ron[c2], 1 + e2[c2], s=24, color=C.SKY, label="Simulation $\\varepsilon_t^{(2)}$", zorder=3, **C.EDGE)
    bx.scatter(ron[c2], 1 + e2_th[c2], s=26, marker="x", color=C.SKY, lw=1.0, label="Predicted $\\varepsilon_t^{(2)}$", zorder=4)
    bx.scatter(ron[c1], 1 + e1[c1], s=24, color=C.BLUE, label="Simulation $\\varepsilon_t$", zorder=3, **C.EDGE)
    bx.scatter(ron[c1], 1 + e1_th[c1], s=26, marker="x", color=C.BLUE, lw=1.0, label="Predicted $\\varepsilon_t$", zorder=4)
    xb = 0.5 * (ron[c2].max() + ron[c1].min())
    bx.axvline(xb, color=C.GRAY, lw=3, alpha=.35)
    bx.text(xb - .0002, 1.0058, "Case 2", ha="right", fontsize=6.5); bx.text(xb + .0002, 1.0058, "Case 1", ha="left", fontsize=6.5)
    bx.set_xlim(1.1226, 1.1282); bx.set_ylim(.9995, 1.0062)
    bx.set_xlabel("$r_{on}$"); bx.set_ylabel("$\\varepsilon_t$")
    bx.legend(loc="center right", fontsize=5.2, bbox_to_anchor=(1.0, .55))
    boxed(bx); C.clean(bx, "both"); C.panel(bx, "b")
    C.save(fig, OUT, "book_fig6_20_supersonic_speed_strain")

    # ---------- Fig 6.22: particle velocity vs alpha_l
    fig, ax = plt.subplots(figsize=(3.2, 2.2))
    alpha_l = np.array([s['alpha'] for s in S])
    v1 = np.array([s['v1'] for s in S]); v2 = np.array([s['v2'] for s in S])
    cg = A0 * np.sqrt(0.25 * K)
    th1, th2 = [], []
    for s, cs, et1, et2 in zip(S, case, e1_th, e2_th):
        vt = s['w'] * A0                               # crack speed, length per time
        if cs == 2:
            th1.append(-vt * s['eon']); th2.append(cg * (et2 - s['eps0']))
        else:
            th1.append(-vt * et1); th2.append(-vt * et1)
    th1, th2 = np.array(th1), np.array(th2)
    sel = (ag > 1.01) & (case == 2)
    o = np.argsort(alpha_l[sel])
    ax.plot(alpha_l[sel][o], th1[sel][o], color=C.SKY, lw=1.2, marker="x", ms=4, label="Theory, Wave (1)")
    ax.plot(alpha_l[sel][o], th2[sel][o], color=C.NIGHT, lw=1.2, marker="x", ms=4, label="Theory, Wave (2)")
    ax.scatter(alpha_l[sel], v1[sel], s=24, color=C.SKY, zorder=3, label="MD, Wave (1)", **C.EDGE)
    ax.scatter(alpha_l[sel], v2[sel], s=24, color=C.NIGHT, zorder=3, label="MD, Wave (2)", **C.EDGE)
    ax.set_xlim(.45, 1.0); ax.set_ylim(-.021, .001)
    ax.set_xlabel("Reduced Crack Speed $\\alpha_l$"); ax.set_ylabel("Particle Velocity $du/dt$")
    ax.text(.5, -.0235, "Mach 1", ha="center", fontsize=6.5); ax.text(1.0, -.0235, "Mach 2", ha="center", fontsize=6.5)
    ax.legend(loc="lower left", fontsize=5.6, bbox_to_anchor=(.02, .12))
    boxed(ax); C.clean(ax, "both")
    C.save(fig, OUT, "book_fig6_22_particle_velocity")

    # ---------- Fig 6.21: strain sequence of the Mach ~1.85 crack (3 x 2)
    D = np.load(os.path.join(DATA, "book_super_seq.npz"))
    U = D['u']; fdt = float(D['dt'])
    times = (0, 8, 16, 24, 32, 40)
    fig, axes = plt.subplots(3, 2, figsize=(C.WIDTH * .62, 3.6), sharex=True, sharey=True,
                             gridspec_kw={"hspace": .25, "wspace": .12})
    for j, (ax, t) in enumerate(zip(axes.flat, times)):
        f = max(0, int(round(t / fdt)) - 1)
        u = U[f]
        eps = (u[2:] - u[:-2]) / (2 * A0)
        x = np.arange(1, len(u) - 1) + 100
        ax.plot(x, 1 + eps, color=C.SKY, lw=.8)
        ax.axvline(210, color=C.NIGHT, lw=.6)
        ax.text(.03, .1, f"$t = {t}$", transform=ax.transAxes, fontsize=6, color=C.MUTED)
        ax.set_xlim(0, 400); ax.set_ylim(.9995, 1.01)
        ax.set_yticks([1, 1.002, 1.004, 1.006, 1.008, 1.01]); ax.set_yticklabels(["1", "1.002", "1.004", "1.006", "1.008", "1.01"])
        boxed(ax); C.clean(ax, "both")
        if j == 3:
            s = D['snaps']; tipx = s[s[:, 0] <= t][:, 1].max() + 110 + 100
            cgA = np.sqrt(0.25 * K)
            x2 = 210 + cgA * t
            ax.text(x2 - 8, 1.0052, "(2)", fontsize=7, ha="center")
            ax.text(tipx + 4, 1.0022, "(1)", fontsize=7, ha="left")
    for ax in axes[:, 0]:
        ax.set_ylabel("$\\varepsilon$")
    for ax in axes[-1]:
        ax.set_xlabel("$x$")
    C.save(fig, OUT, "book_fig6_21_supersonic_sequence")


def soft_theory(k1f, eon, e0, rhat, kpk):
    """Case 1 with soft far field: tip balance (1 - a^2) e^2 = kp rhat^2/(k a0^2) and one
    unloading shock from (e0, at rest) to (e, -v e) (units k = m = 1). Returns (alpha, e)."""
    rr = rhat / A0
    sig = lambda e: e if e <= eon else eon + k1f * (e - eon)

    def res(e):
        s2 = (sig(e0) - e) / (e0 - e)
        al = np.sqrt(s2) * (e0 - e) / e
        return (1 - al ** 2) * e ** 2 - kpk * rr ** 2, al
    xs = np.linspace(1e-7, min(eon, e0) * 0.999999, 20001)
    fs = np.array([res(x)[0] for x in xs])
    i = np.where(np.sign(fs[1:]) != np.sign(fs[:-1]))[0]
    if not len(i):
        return np.nan, np.nan
    lo, hi = xs[i[-1]], xs[i[-1] + 1]
    for _ in range(80):
        mid = .5 * (lo + hi)
        if np.sign(res(mid)[0]) == np.sign(res(lo)[0]):
            lo = mid
        else:
            hi = mid
    return res(lo)[1], lo


def extra():
    """Two new single-message figures from the earlier runs (data/profiles.npy, softening_sweep.npy)."""
    import style as C
    from style import plt
    import make_figures as MF
    DASH = (0, (3, 3))
    # (A) the radiated lattice wave: amplitude predicted by the R(v) theorem, no fit
    P = np.load(os.path.join(DATA, "profiles.npy"), allow_pickle=True)
    fig, axes = plt.subplots(1, 3, figsize=(C.WIDTH, 1.9), sharey=True, gridspec_kw={"wspace": .1})
    for ax, p in zip(axes, P[:3]):
        kpk, a = p['args'][0], p['alpha']
        f = lambda xx: a * a * xx * xx - 2 * (1 - np.cos(xx))
        xs = np.linspace(1e-3, 2 * np.pi, 200001); fv = f(xs)
        xi1 = xs[np.where(np.sign(fv[1:]) != np.sign(fv[:-1]))[0][-1]]
        Rg = lattice_R_over_Gamma(a, kpk); Gam = kpk * K * 0.008 ** 2 / 2
        A = np.sqrt(2 * Gam * (Rg - 1) / (K * (2 * (1 - np.cos(xi1)) - xi1 * np.sin(xi1))))
        Ad = 2 * A * np.sin(xi1 / 2) / (p['eps_e'] * A0)
        n, d = p['n'], p['stretch'] / p['eps_e']
        sel = (n >= -60) & (n <= 3)
        ax.plot(n[sel] + .5, d[sel], color=C.SKY, lw=.7, marker="o", ms=1.8, label="MD")
        for sgn in (1, -1):
            ax.plot([-60, 0], [1 + sgn * Ad] * 2, color=C.NIGHT, lw=1.0, ls=DASH,
                    label="Theorem: $1 \\pm$ Amplitude" if sgn == 1 else None)
        ax.set_xlim(-60, 3); ax.set_ylim(.7, 1.32); ax.set_xticks([-60, -40, -20, 0])
        ax.set_xlabel("Bond Position Relative to Tip")
        C.panel(ax, "abc"[list(P[:3]).index(p)] if False else {0.003: "a", 0.03: "b", 0.3: "c"}[kpk],
                f"$k_p = {kpk:g}\\,k$, $v = {a:.3f}\\,c_0$")
    axes[0].set_ylabel("Bond Stretch / Emitted Strain")
    axes[0].legend(loc="lower left", fontsize=5.6)
    C.save(fig, OUT, "new_wake_wave_amplitude")
    # (B) softening chain at the preprint glue: speed saturates at the proved limit
    S = np.load(os.path.join(DATA, "softening_sweep.npy"))
    eon = 8e-4; lim = speed_limit(0.003, eps_on=eon)
    fig, ax = plt.subplots(figsize=(3.2, 2.4))
    for k1f, col, mk in ((0.25, C.SKY, "o"), (0.5, C.NIGHT, "s")):
        sel = S[:, 0] == k1f
        ax.scatter(S[sel, 2] / eon, S[sel, 3], marker=mk, s=18, color=col, zorder=4,
                   label=f"MD, $k_1 = {'k/4' if k1f == 0.25 else 'k/2'}$", **C.EDGE)
        e0s = np.geomspace(1.0001 * eon, 1.3e-2, 120)
        ax.plot(e0s / eon, [MF.soft_continuum(k1f, eon, e)[0] for e in e0s], color=col, lw=.9)
    ax.plot([], [], color=C.INK, lw=.9, label="Continuum, Stiff Tip Zone")
    ax.axhline(lim, color=C.INK, lw=1.0, ls=DASH, label=f"Speed Limit {lim:.4f} (Theorem)")
    ax.set_xscale("log"); ax.set_xlim(1, 14); ax.set_ylim(.6, .92)
    ax.set_xticks([1, 2, 5, 10]); ax.set_xticklabels(["1", "2", "5", "10"])
    ax.set_xlabel("Far-Field Strain $\\varepsilon_0/\\varepsilon_{on}$"); ax.set_ylabel("Crack Speed $v/c_0$")
    ax.legend(loc="lower right", fontsize=5.6)
    C.panel(ax, "", "Softening Chain: Speed Saturates at the Proved Limit")
    C.INCLUDE["new_speed_saturation"] = 3.2 / C.WIDTH
    C.save(fig, OUT, "new_speed_saturation")


if __name__ == "__main__":
    {"run": run, "plot": plot, "extra": extra}[sys.argv[1]]()

#!/usr/bin/env python3
"""Speed law of the supersonic crack: the linear tip-to-crossing problem against MD.

  python3 speedlaw.py run      # theory curve -> data/speed_law_theory.npy
  python3 speedlaw.py plot     # out/new_supersonic_speed_law.pdf/.png

Theory: for each speed the linear problem of `supersonic_crack_of_uniqueness_and_signs`
(two_switch.py) is solved and the crossing point is fixed by e(eta_s) = d_on. This gives
r_hat/d_on and the wake strain as functions of the speed alone. MD: data/book_super.npy
(bookfigs.py run), book parameters k_p = 0.1 k, r_hat = 0.001, E_l/E_g = 4.
"""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
DATA, OUT = os.path.join(HERE, "data"), os.path.join(HERE, "out")
A0 = 2 ** (1 / 6); RHAT = 0.001


def consistent(b, N, lo=-6.0, hi=-0.3):
    from two_switch import report
    prev = None
    for js in range(int(hi * N), int(lo * N) - 1, -1):
        d = report(b, js / N, N=N, mu=0.15)
        if prev is not None and (prev['e_s'] - 1) * (d['e_s'] - 1) <= 0:
            t = (1 - prev['e_s']) / (d['e_s'] - prev['e_s'])
            return {k: prev[k] + t * (d[k] - prev[k]) for k in d}
        prev = d
    return None


def _one(mach):
    s = consistent((mach / 2) ** 2, 20)
    return (mach, np.nan, np.nan, np.nan) if s is None else (mach, s['etas'], s['r'], s['wake'])


def run():
    from multiprocessing import Pool
    machs = np.concatenate([np.arange(1.03, 1.10, 0.01), np.arange(1.10, 1.80, 0.05), np.arange(1.80, 1.971, 0.01)])
    with Pool(4) as p:
        T = np.array(p.map(_one, machs))
    np.save(os.path.join(DATA, "speed_law_theory.npy"), T)
    for row in T:
        print("Mach %.3f eta_s %7.3f r/d_on %.4f wake/d_on %.4f" % tuple(row))


def plot():
    import style as C
    from style import plt
    from mdcore import speed_limit
    DASH = (0, (3, 3))
    T = np.load(os.path.join(DATA, "speed_law_theory.npy")); T = T[~np.isnan(T[:, 2])]
    S = list(np.load(os.path.join(DATA, "book_super.npy"), allow_pickle=True))
    ron = np.array([s['ron'] for s in S]); ag = np.array([2 * s['alpha'] for s in S])
    e1 = np.array([s['e1'] / s['eon'] for s in S])
    sat = e1 > 1.0                                   # wake beyond d_on: the saturation case
    ron_th = A0 + RHAT / T[:, 2]
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(C.WIDTH, 2.5), gridspec_kw={"wspace": .28})
    rr = np.linspace(1.1226, 1.1262, 300)
    lim = np.array([2 * speed_limit(0.1, r=RHAT, eps_on=(r - A0) / A0) for r in rr]); lim[lim == 0] = np.nan
    ax.plot(rr, lim, color=C.GRAY, lw=1.0, ls=DASH, label="Speed Limit (Theorem)")
    ax.plot(ron_th, T[:, 0], color=C.NIGHT, lw=1.3, label="Linear Tip Problem (No Fit)")
    ax.scatter(ron[sat], ag[sat], s=26, color=C.SKY, zorder=4, label="MD, Wake Beyond $r_{on}$", **C.EDGE)
    ax.scatter(ron[~sat], ag[~sat], s=26, facecolor="white", edgecolor=C.SKY, linewidth=.9, zorder=3,
               label="MD, Wake Below $r_{on}$")
    ax.set_xlim(1.1226, 1.1262); ax.set_ylim(.9, 2.08)
    ax.set_xlabel("Onset Distance $r_{on}$"); ax.set_ylabel("Crack Speed $\\alpha_g = v/c_g$")
    ax.legend(loc="lower right", fontsize=5.6)
    C.panel(ax, "a", "Speed Set by $\\hat r/(r_{on}-a_0)$ Alone")
    bx.axhline(1, color=C.GRAY, lw=1.0, ls=DASH)
    bx.plot(ron_th, T[:, 3], color=C.NIGHT, lw=1.3, label="Linear Tip Problem (No Fit)")
    bx.scatter(ron[sat], e1[sat], s=26, color=C.SKY, zorder=4, label="MD", **C.EDGE)
    bx.set_xlim(1.1226, 1.1262); bx.set_ylim(.95, 1.75)
    bx.set_xlabel("Onset Distance $r_{on}$"); bx.set_ylabel("Strain Behind Tip / Onset Strain")
    bx.legend(loc="upper right", fontsize=5.6)
    C.panel(bx, "b", "Flat Wake Just Beyond Onset")
    C.save(fig, OUT, "new_supersonic_speed_law")


if __name__ == "__main__":
    {"run": run, "plot": plot}[sys.argv[1]]()

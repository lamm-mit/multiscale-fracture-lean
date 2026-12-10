#!/usr/bin/env python3
"""Short movies of the 1D fracture MD for social posts (1080 x 1080, 30 fps, H.264).

Uses the recorded runs in data/xt_*.npz (runs.py xt, runs.py movie_runs).
  python3 movies.py [harmonic supersonic stiffglue regimes]
"""
import os
import sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import style as C  # noqa: E402
from style import plt  # noqa: E402
import matplotlib  # noqa: E402
from matplotlib.collections import LineCollection  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402
from matplotlib.animation import FFMpegWriter  # noqa: E402
from mdcore import A0, RB, continuum_speed, lattice_speed, speed_limit  # noqa: E402

DATA, OUT = os.path.join(HERE, "data"), os.path.join(HERE, "movies")
os.makedirs(OUT, exist_ok=True)

BG = C.NIGHT
FG = "#EAF1FF"
DIM = "#8FA6CF"
CMAP = LinearSegmentedColormap.from_list("orbit_dark", ["#0E1A3A", C.NAVY, C.BLUE, C.SKY, C.PALE, "white"])
plt.rcParams.update({"font.size": 15, "text.color": FG, "axes.labelcolor": FG, "axes.edgecolor": DIM,
                     "xtick.color": DIM, "ytick.color": DIM, "xtick.labelsize": 12, "ytick.labelsize": 12,
                     "axes.labelsize": 14, "axes.linewidth": 1.0, "xtick.major.width": 1.0,
                     "ytick.major.width": 1.0, "xtick.major.size": 4, "ytick.major.size": 4,
                     "savefig.bbox": None, "legend.facecolor": BG, "legend.edgecolor": DIM,
                     "legend.fontsize": 12, "lines.linewidth": 2.0})


def load(name):
    D = dict(np.load(os.path.join(DATA, f"xt_{name}.npz")))
    D['NF'] = int(D['NF']); D['c0'] = float(D['c0']); D['frame_dt'] = float(D['frame_dt'])
    s = D['snaps']
    snap_t = np.full(D['u'].shape[1] + 10, np.inf)
    snap_t[(s[:, 1] + D['NF']).astype(int)] = s[:, 0]
    D['snap_t'] = snap_t
    return D


def tip_at(D, t):
    """index of the first atom still glued at time t (the glued part starts at NF)."""
    st = D['snap_t'][D['NF']:]
    i = np.argmax(st > t)
    return D['NF'] + i


def movie(name, title, subtitle, theory_lines, step=2, n_behind=40, n_ahead=25, xt_lo=-700, xt_hi=1400,
          note=None, rays=(), cnorm=(0, 1.3)):
    D = load(name)
    NF, c0, fdt = D['NF'], D['c0'], D['frame_dt']
    U, ST = D['u'], D['stretch']
    nfr = U.shape[0]
    d0 = float(D["eps0"])  # stretch arrays are already strains (divided by a0)
    fig = plt.figure(figsize=(10.8, 10.8), dpi=100, facecolor=BG)
    fig.text(.05, .965, title, fontsize=24, color=FG, va="top")
    fig.text(.05, .925, subtitle, fontsize=14, color=DIM, va="top")
    # --- A: atomistic close-up following the tip
    ax = fig.add_axes([.07, .58, .88, .25], facecolor=BG)
    ax.set_title("Atoms Near the Tip (Displacement Drawn Upward)", loc="left", fontsize=13, color=DIM, pad=6)
    for sp in ("top", "right", "left"):
        ax.spines[sp].set_visible(False)
    ax.set_yticks([])
    ax.set_xlabel("Atoms Relative to the Crack Tip")
    # y scale: |u|/r at the far left of the window in the steady state
    tip_end = tip_at(D, (nfr - 1) * fdt)
    ymax = 1.15 * np.abs(U[-1, tip_end - n_behind]) / RB
    ax.set_xlim(-n_behind - 1, n_ahead + 1); ax.set_ylim(-.12 * ymax, ymax)
    ax.axhline(-.02 * ymax, color=DIM, lw=1.2)
    ax.fill_between([-n_behind - 2, n_ahead + 2], -.12 * ymax, -.02 * ymax, color="#16244A", lw=0)
    bonds = LineCollection([], linewidths=5.0, cmap=CMAP, norm=plt.Normalize(*cnorm))
    glue = LineCollection([], linewidths=1.6, colors="#7FA8FF", alpha=.9)
    ax.add_collection(glue); ax.add_collection(bonds)
    atoms = ax.scatter([], [], s=60, c=[], cmap=CMAP, norm=plt.Normalize(*cnorm), edgecolor="white", linewidths=.5, zorder=4)
    tipline = ax.axvline(0, color=C.SKY, lw=1.0, ls=(0, (3, 3)))
    # --- B: stretch along the whole chain
    bx = fig.add_axes([.07, .335, .88, .18], facecolor=BG)
    for sp in ("top", "right"):
        bx.spines[sp].set_visible(False)
    bx.set_title("Bond Stretch Along the Chain", loc="left", fontsize=14, color=DIM, pad=6)
    nn = np.arange(ST.shape[1]) - NF
    prof, = bx.plot([], [], color=C.SKY, lw=1.2)
    for y, lab, ls in theory_lines:
        bx.axhline(y, color=C.PALE, lw=1.0, ls=ls)
        bx.text(xt_hi - 10, y + .03, lab, ha="right", va="bottom", fontsize=11, color=C.PALE)
    bx.set_xlim(xt_lo, xt_hi); bx.set_ylim(-.1, 1.45)
    bx.set_ylabel("Stretch / Far Field")
    tipdot, = bx.plot([], [], "o", color="white", ms=6)
    # --- C: space-time map, revealed in time
    cx = fig.add_axes([.07, .06, .88, .22], facecolor=BG)
    for sp in ("top", "right"):
        cx.spines[sp].set_visible(False)
    lo, hi = NF + xt_lo, NF + xt_hi
    T = nfr * fdt * c0
    img = np.full((nfr, hi - lo), np.nan, np.float32)
    im = cx.imshow(img, origin="lower", aspect="auto", cmap=CMAP, vmin=0, vmax=1.3,
                   extent=[xt_lo, xt_hi, 0, T], interpolation="nearest")
    cx.set_xlim(xt_lo, xt_hi); cx.set_ylim(0, T)
    cx.set_xlabel("Atom Index"); cx.set_ylabel("Time $t\\,c_0$")
    for sp, lab, ls in rays:
        tt = np.linspace(0, T, 5)
        cx.plot(sp * tt, tt, color=C.PALE, lw=1.0, ls=ls, alpha=.8)
        xl = np.clip(sp * T * .9, xt_lo + 20, xt_hi - 20)
        cx.text(xl, min(T * .9, abs(xl / sp)) if sp else T * .9, lab, fontsize=11, color=C.PALE, ha="left" if sp < 0 else "right", va="bottom")
    clock = fig.text(.95, .845, "", fontsize=13, color=FG, va="bottom", ha="right")
    if note:
        fig.text(.05, .895, note, fontsize=13, color=C.PALE, va="top")

    def draw(f):
        t = (f + 1) * fdt
        tip = tip_at(D, t)
        i0, i1 = tip - n_behind, tip + n_ahead + 1
        u = U[f, i0:i1]
        x = np.arange(i0, i1) - tip
        y = np.abs(u) / RB
        pts = np.column_stack([x, y])
        segs = np.stack([pts[:-1], pts[1:]], 1)
        bonds.set_segments(segs); bonds.set_array(ST[f, i0:i1 - 1] / d0)
        intact = np.arange(i0, i1) >= tip
        gs = [[(xx, -.02 * ymax), (xx, yy)] for xx, yy, ok in zip(x, y, intact) if ok]
        glue.set_segments(gs)
        atoms.set_offsets(pts)
        sa = ST[f, i0 - 1:i1] / d0
        atoms.set_array(sa[1:])
        prof.set_data(nn + .5, ST[f] / d0)
        tipdot.set_data([tip - NF], [ST[f, tip - 1] / d0])
        img[f, :] = ST[f, lo:hi] / d0
        if f > 0:
            img[max(0, f - step):f, :] = ST[max(0, f - step):f, lo:hi] / d0
        im.set_data(img)
        clock.set_text(f"time {t * c0:5.0f} / $c_0$    crack length {tip - NF:4d} atoms")

    path = os.path.join(OUT, f"{name}.mp4")
    writer = FFMpegWriter(fps=30, codec="libx264", bitrate=6000,
                          extra_args=["-pix_fmt", "yuv420p", "-preset", "slow", "-crf", "20"])
    with writer.saving(fig, path, dpi=100):
        for f in range(0, nfr, step):
            draw(f)
            writer.grab_frame(facecolor=BG)
        for _ in range(45):        # hold the last frame
            writer.grab_frame(facecolor=BG)
    plt.close(fig)
    print("wrote", path, flush=True)


def regimes(step=2):
    """Three space-time maps building up side by side."""
    names = [("harmonic", "Harmonic"), ("supersonic", "Softening:\nFaster Than $c_1$"),
             ("stiffening", "Stiffening:\nFaster Than $c_0$")]
    Ds = [load(n) for n, _ in names]
    fig = plt.figure(figsize=(10.8, 10.8), dpi=100, facecolor=BG)
    fig.text(.05, .965, "Three Ways a Crack Runs Through a Chain", fontsize=24, color=FG, va="top")
    fig.text(.05, .925, "Molecular dynamics: bond stretch in space and time. Same glue, different bond laws.",
             fontsize=14, color=DIM, va="top")
    axes, ims, imgs = [], [], []
    Tmax = max(D['u'].shape[0] * D['frame_dt'] * D['c0'] for D in Ds)
    for j, ((nm, lab), D) in enumerate(zip(names, Ds)):
        ax = fig.add_axes([.07 + j * .31, .1, .27, .72], facecolor=BG)
        for sp in ("top", "right"):
            ax.spines[sp].set_visible(False)
        NF = D['NF']; lo, hi = NF - 700, NF + 1500
        nfr = D['u'].shape[0]; T = nfr * D['frame_dt'] * D['c0']
        img = np.full((nfr, hi - lo), np.nan, np.float32)
        im = ax.imshow(img, origin="lower", aspect="auto", cmap=CMAP, vmin=0, vmax=1.3,
                       extent=[-700, 1500, 0, T], interpolation="nearest")
        ax.set_xlim(-700, 1500); ax.set_ylim(0, Tmax)
        tt = np.linspace(0, Tmax, 5)
        ax.plot(tt, tt, color=C.PALE, lw=1.0, ls=(0, (3, 3)))
        ax.plot(-tt, tt, color=C.PALE, lw=1.0, ls=(0, (3, 3)))
        k1 = float(D['k1']); kk = float(D['k'])
        if abs(k1 - kk) > 1e-9:
            c1 = np.sqrt(k1 / kk)
            ax.plot(c1 * tt, tt, color=C.PALE, lw=1.0, ls=(0, (1, 2)))
        ax.set_title(lab, loc="left", fontsize=15, color=FG, pad=8)
        ax.set_xlabel("Atom Index")
        if j == 0:
            ax.set_ylabel("Time $t\\,c_0$")
        ax.text(.95, .03, f"$v = {float(D['alpha']):.2f}\\,c_0$", transform=ax.transAxes, ha="right",
                fontsize=14, color=FG)
        axes.append(ax); ims.append(im); imgs.append(img)
    fig.text(.07, .035, "Dashed: sound speed $c_0$ of small stretches.   Dotted: sound speed $c_1$ of large stretches.",
             fontsize=12, color=DIM)
    nmax = max(D['u'].shape[0] for D in Ds)
    path = os.path.join(OUT, "regimes.mp4")
    writer = FFMpegWriter(fps=30, codec="libx264", bitrate=6000,
                          extra_args=["-pix_fmt", "yuv420p", "-preset", "slow", "-crf", "20"])
    with writer.saving(fig, path, dpi=100):
        for f in range(0, nmax, step):
            tglob = (f + 1) * Ds[0]['frame_dt']
            for D, im, img in zip(Ds, ims, imgs):
                g = min(int(round(tglob / D['frame_dt'])) - 1, img.shape[0] - 1)
                NF = D['NF']; d0 = float(D["eps0"])  # stretch arrays are already strains (divided by a0)
                img[:g + 1] = D['stretch'][:g + 1, NF - 700: NF + 1500] / d0
                im.set_data(img)
            writer.grab_frame(facecolor=BG)
        for _ in range(45):
            writer.grab_frame(facecolor=BG)
    plt.close(fig)
    print("wrote", path, flush=True)


def harmonic():
    D = load("harmonic")
    a = float(D['alpha']); e0 = float(D['eps0'])
    g = (e0 * A0) ** 2 / (0.003 * RB ** 2)
    movie("harmonic", "A Crack Running Through a Chain of Atoms",
          f"Molecular dynamics, harmonic bonds, glue $k_p = 0.003\\,k$.  Speed {a:.3f} $c_0$, continuum theory {continuum_speed(g, 1.0):.3f} $c_0$",
          [(1 / (1 + continuum_speed(g, 1.0)), "Continuum: wake strain $\\varepsilon_0/(1+v/c_0)$", (0, (3, 3)))],
          rays=((-1.0, "relief wave $c_0$", (0, (3, 3))), (1.0, "$c_0$", (0, (3, 3)))))


def supersonic():
    D = load("supersonic")
    a = float(D['alpha']); e0 = float(D['eps0'])
    lim = speed_limit(0.003, eps_on=8e-4)
    movie("supersonic", "Faster Than the Sound of the Stretched Chain",
          f"Softening bonds ($k_1 = k/4$, $c_1 = 0.5\\,c_0$).  Crack at {a:.3f} $c_0$; proved speed limit {lim:.4f} $c_0$",
          [(8e-4 / e0, "onset stretch $d_{on}$: wake pinned here", (0, (3, 3)))],
          rays=((-1.0, "$c_0$", (0, (3, 3))), (0.5, "$c_1$", (0, (1, 2))), (1.0, "", (0, (3, 3)))),
          note="The crack outruns every wave that the stretched material can carry.")


def stiffglue():
    D = load("stiffglue")
    a = float(D['alpha']); e0 = float(D['eps0'])
    g = (e0 * A0) ** 2 / (0.3 * RB ** 2)
    movie("stiffglue", "The Tip Radiates a Lattice Wave",
          f"Stiff glue $k_p = 0.3\\,k$.  Speed {a:.4f} $c_0$; exact lattice theory {lattice_speed(g, 1.0, 0.3):.4f} $c_0$",
          [(1.0 / (1 + a), "mean wake strain", (0, (3, 3)))], n_behind=30, n_ahead=18,
          rays=((-1.0, "relief wave $c_0$", (0, (3, 3))), (1.0, "$c_0$", (0, (3, 3)))),
          note="Bonds alternate long-short behind the tip: the wave at wavenumber $\\xi_1$ that the theorem predicts.",
          cnorm=(0.42, 0.78))


if __name__ == "__main__":
    which = sys.argv[1:] or ["harmonic", "supersonic", "stiffglue", "regimes"]
    for w in which:
        globals()[w]()

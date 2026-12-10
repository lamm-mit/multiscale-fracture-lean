#!/usr/bin/env python3
"""Clean social movie, no text: the book supersonic crack (Fig. 6.21 case).

Left: the chain seen from the side. Atoms ride on glue springs anchored to the substrate;
displacements along the pulling direction are drawn magnified (x = n + B u / a0). Glue springs
glow hotter as they stretch toward the snapping distance, then snap. Faint dashed line: the
right edge of the Mach cone, falling behind the tip.
Right: space-time map of the bond strain, filled in as time runs; the crack front (steep, bright)
outruns the stress wave of the stretched chain. Dashed white: the Mach cone x = +-c_g t
(sound of the soft stretched chain from the crack start); the crack tip runs outside it.
  python3 movie_clean_run.py   (MD, about 1 min)
  python3 movie_clean.py       -> movies/clean_supersonic.mp4 (1920 x 1080, 30 fps)
"""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.animation import FFMpegWriter
from matplotlib.colors import PowerNorm
import matplotlib.patheffects as pe
from mdcore import A0, K

B = 2200.0           # display magnification of the displacements
STEP = 2             # MD frames per video frame (MD frame = 0.02 time units)
TMAX = 39.9
BEHIND, AHEAD = 24.0, 10.0
YCH, HGLUE = 3.2, 3.2
CM = plt.get_cmap("hot")
BG = "black"

D = np.load(os.path.join(HERE, "data", "clean_super.npz"))
U = D['u'].astype(float); fdt = float(D['dt']); NF = int(D['NF']); rhat = float(D['rhat'])
s = D['snaps']; snap_t = np.full(U.shape[1], np.inf)
snap_t[(s[:, 1] + NF).astype(int)] = s[:, 0]
nfr = min(U.shape[0], int(TMAX / fdt))
# time map: slow motion over the first snaps, then speed up (MD time per video second)
FPS = 30
tau = np.arange(0, 27.5, 1 / FPS)
spd = np.interp(tau, [0, 5, 11, 30], [0.45, 0.45, 1.8, 1.8])
T = np.minimum(fdt + np.concatenate([[0], np.cumsum(spd[:-1]) / FPS]), (nfr - 1) * fdt)
FF = T / fdt - 1                                     # fractional MD frame
frames = np.rint(FF).astype(int)
EPS = (U[:, 1:] - U[:, :-1]) / A0                     # bond strain
EMAX = 0.0095

# smooth camera: tip position vs time, smoothed
tipx = np.array([np.searchsorted(np.sort(s[:, 0]), t) for t in T], float)
ker = np.exp(-0.5 * (np.arange(-60, 61) / 20.0) ** 2); ker /= ker.sum()
cam = np.convolve(np.pad(tipx, 60, mode="edge"), ker, mode="valid")


def spring(p0, p1, n=7, w=0.22, tail=0.15):
    p0, p1 = np.asarray(p0, float), np.asarray(p1, float)
    d = p1 - p0; L = np.hypot(*d); t = d / L; nrm = np.array([-t[1], t[0]])
    a = tail * L; pts = [p0, p0 + t * a]
    for j in range(2 * n):
        f = a + (L - 2 * a) * (j + .5) / (2 * n)
        pts.append(p0 + t * f + nrm * w * (1 if j % 2 == 0 else -1))
    pts += [p1 - t * a, p1]
    return np.array(pts)


fig = plt.figure(figsize=(19.2, 10.8), dpi=100, facecolor=BG)
axL = fig.add_axes([0.0, 0.0, 0.56, 1.0]); axR = fig.add_axes([0.6, 0.07, 0.37, 0.86])
for ax in (axL, axR):
    ax.set_facecolor(BG); ax.set_axis_off()
axL.set_xlim(-BEHIND, AHEAD); axL.set_ylim(-2.2, 5.8)

# right panel: space-time strain image, revealed row by row
X0, X1 = -120, 210
RS = np.arange(0, nfr, 2); TR = (RS + 1) * fdt     # right panel rows, uniform in MD time
img_full = EPS[RS][:, NF + X0:NF + X1]
img = np.full_like(img_full, np.nan)
cmapR = CM.copy(); cmapR.set_bad(BG)
im = axR.imshow(img, origin="lower", aspect="auto", cmap=cmapR, norm=PowerNorm(0.55, 0, EMAX),
                extent=(X0, X1, 0, TR[-1]), interpolation="bilinear")
axR.set_xlim(X0, X1); axR.set_ylim(0, TR[-1])
glowR = axR.scatter([], [], s=600, color=CM(0.95), alpha=0.25, lw=0)
dotR = axR.scatter([], [], s=60, color="white", lw=0, zorder=5)

# left panel artists
sub = axL.fill_between([-100, 400], -3.2, 0.0, color="#1a0603", zorder=0)
axL.plot([-100, 400], [0, 0], color=CM(0.35), lw=2, zorder=1)
glue = LineCollection([], lw=2.6, zorder=2, capstyle="round")
stubs = LineCollection([], lw=2.0, zorder=2, capstyle="round")
bonds = LineCollection([], lw=3.0, zorder=3, capstyle="round")
for c in (glue, stubs, bonds):
    axL.add_collection(c)
anch = axL.scatter([], [], s=40, marker="s", color=CM(0.3), zorder=2)
glowA = axL.scatter([], [], s=700, lw=0, zorder=4)
atoms = axL.scatter([], [], s=220, lw=1.5, edgecolor="white", zorder=5)
CG = float(np.sqrt(0.25 * K))                    # soft (global) sound speed, atoms per time
cone = LineCollection([], lw=2.4, color=(1, 1, 1, 0.85), zorder=4, linestyle=(0, (6, 4)))
fronts = LineCollection([], lw=2.0, color=(1, 1, 1, 0.3), zorder=1, linestyle=(0, (6, 4)))
plt.rcParams["font.family"] = ["Arial"]
ALPHA = 2 * np.polyfit(s[s[:, 1] > 20, 0], s[s[:, 1] > 20, 1], 1)[0] / (2 * CG)
lab_cone = axR.text(0, 0, "Mach cone", color="white", fontsize=26, rotation=np.degrees(np.arctan2(1, CG)),
                    rotation_mode="anchor", transform_rotates_text=True, ha="center", va="bottom", alpha=0,
                    path_effects=[pe.withStroke(linewidth=4, foreground="black")])
lab_tip = axR.text(0, 0, f"crack tip, Mach {ALPHA:.1f}", color="white", fontsize=26, ha="right", va="bottom", alpha=0,
                   path_effects=[pe.withStroke(linewidth=4, foreground="black")])
axL.add_collection(fronts); axR.add_collection(cone)
fade = np.zeros((2, 256, 4)); r = np.linspace(0, 1, 256)
fade[..., 3] = np.clip(np.maximum(1 - r / 0.12, (r - 0.88) / 0.12), 0, 1)
axL.imshow(fade, extent=(-BEHIND, AHEAD, -2.2, 5.8), aspect="auto", zorder=10, interpolation="bilinear")


def draw(i):
    f = frames[i]; t = T[i]
    f0 = int(np.floor(FF[i])); wf = FF[i] - f0; f1 = min(f0 + 1, U.shape[0] - 1)
    u = (1 - wf) * U[f0] + wf * U[f1]
    c = cam[i]
    lo = int(np.floor(c - BEHIND - 6)) + NF; hi = int(np.ceil(c + AHEAD + 2)) + NF
    idx = np.arange(max(lo, 1), min(hi, U.shape[1] - 1))
    n = idx - NF - c
    X = n + B * u[idx] / A0
    glued = (idx >= NF) & (snap_t[idx] > t)
    # glue springs
    segs, cols = [], []
    for j in np.where(glued)[0]:
        segs.append(spring((n[j], 0.0), (X[j], YCH), n=6, w=0.22))
        cols.append(CM(0.2 + 0.78 * min(1.0, abs(u[idx[j]]) / rhat)))
    glue.set_segments(segs); glue.set_color(cols)
    # broken stubs where glue snapped
    bs, bc = [], []
    for j in np.where((idx >= NF) & ~glued)[0]:
        age = t - snap_t[idx[j]]
        h = 0.55 + 0.6 * np.exp(-age / 0.4)
        bs.append(spring((n[j], 0.0), (n[j] + 0.08, h), n=2, w=0.18, tail=0.2))
        bc.append(CM(0.25 + 0.6 * np.exp(-age / 0.6)))
    stubs.set_segments(bs); stubs.set_color(bc)
    anch.set_offsets(np.column_stack([n[idx >= NF], np.zeros((idx >= NF).sum())]))
    # chain bonds
    e = (u[idx[1:]] - u[idx[:-1]]) / A0
    bsegs = [spring((X[j], YCH), (X[j + 1], YCH), n=4, w=0.16, tail=0.22) for j in range(len(idx) - 1)]
    bonds.set_segments(bsegs); bonds.set_color(CM(0.15 + 0.85 * np.clip(e / EMAX, 0, 1) ** 0.55))
    ea = np.concatenate([[e[0]], 0.5 * (e[1:] + e[:-1]), [e[-1]]])
    ac = CM(0.25 + 0.75 * np.clip(ea / EMAX, 0, 1) ** 0.55)
    P = np.column_stack([X, np.full_like(X, YCH)])
    atoms.set_offsets(P); atoms.set_facecolor(ac)
    age = np.where(np.isfinite(snap_t[idx]), t - snap_t[idx], -1.0)
    pulse = np.where((age >= 0) & (age < 1.0) & (snap_t[idx] > 0.8), np.exp(-np.clip(age, 0, None) / 0.18), 0.0)
    gc = ac.copy(); gc[:, :3] = (1 - pulse[:, None]) * ac[:, :3] + pulse[:, None]
    gc[:, 3] = 0.18 + 0.5 * pulse
    glowA.set_offsets(P); glowA.set_facecolor(gc); glowA.set_sizes(700 + 6000 * pulse)
    # Mach cone: sound from the crack start spreads at +-c_g; the crack tip runs outside it
    cone.set_segments([[(0, 0), (CG * t, t)], [(0, 0), (-CG * t, t)]])
    xf = CG * t - c                                   # sound front in the camera frame (left panel)
    fronts.set_segments([[(xf, -0.6), (xf, YCH + 1.2)]])
    al = float(np.clip((t - 6.0) / 3.0, 0, 1))
    lab_cone.set_position((CG * t * 0.62, t * 0.62)); lab_cone.set_alpha(al)
    lab_tip.set_position((tipx[i] - 4, t + 0.8)); lab_tip.set_alpha(al)
    # right panel
    k = int(np.searchsorted(TR, t, side="right"))
    img[:k] = img_full[:k]
    im.set_data(img)
    tp = tipx[i]
    dotR.set_offsets([[tp, t]]); glowR.set_offsets([[tp, t]])


if __name__ == "__main__":
    import sys as _s
    if len(_s.argv) > 1 and _s.argv[1] == "test":
        for k in (0.1, 0.5, 0.9):
            i = int(k * (len(frames) - 1)); draw(i)
            fig.savefig(f"/tmp/work/clean_{k}.png", facecolor=BG)
    else:
        w = FFMpegWriter(fps=FPS, codec="libx264", bitrate=12000,
                         extra_args=["-pix_fmt", "yuv420p", "-crf", "18", "-preset", "slow"])
        out = os.path.join(HERE, "movies", "clean_supersonic.mp4")
        with w.saving(fig, out, dpi=100):
            for i in range(len(frames)):
                draw(i); w.grab_frame(facecolor=BG)
        print("wrote", out, len(frames), "frames")

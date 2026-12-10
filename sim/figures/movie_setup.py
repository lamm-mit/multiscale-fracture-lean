#!/usr/bin/env python3
"""Setup movie (macro to nano), to stitch in front of clean_supersonic.mp4.

A film glued to a substrate, the left part already debonded and pulled by the load; labels name
the parts; the camera zooms into the crack tip, atoms and glue bonds appear, and the last frames
dip to black and fade into the first frame of clean_supersonic.mp4 (same size, colors and layout).
  python3 movie_setup.py   -> movies/setup_macro_to_nano.mp4 (1920 x 1080, 30 fps, 12 s)
"""
import os, sys, subprocess
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patheffects as pe
from matplotlib.patches import Rectangle, FancyArrow
from matplotlib.collections import LineCollection
import movie_clean as MC                     # builds the clean movie's figure; we take its frame 0

FPS, NFR = 30, 360
W_PX, H_PX = 1920, 1080
CM = plt.get_cmap("hot")
plt.rcParams["font.family"] = ["Arial"]

# target: first frame of the clean movie
MC.draw(0); MC.fig.canvas.draw()
TARGET = np.asarray(MC.fig.canvas.buffer_rgba())[..., :3].astype(float)
plt.close(MC.fig)

fig = plt.figure(figsize=(19.2, 10.8), dpi=100, facecolor="black")
ax = fig.add_axes([0, 0, 1, 1]); ax.set_facecolor("black"); ax.set_axis_off()

HF, HG = 60.0, 10.0                         # film thickness, glue layer thickness
XL, XR = -980.0, 1400.0
# substrate
ax.add_patch(Rectangle((-4000, -4000), 8000, 4000 - HG, color="#1a0603", zorder=0))
ax.plot([-3000, 3000], [-HG, -HG], color=CM(0.35), lw=2, zorder=1)
# glue layer under the bonded part
GLUE = ax.add_patch(Rectangle((0, -HG), XR, HG, color=CM(0.28), zorder=1))
# film: strain colour, hot where debonded and stretched, cool where bonded
xs = np.linspace(XL, XR, 1200)
strain = np.where(xs < 0, 0.85, 0.18) + 0.0 * xs
strain = np.where((xs > -40) & (xs < 0), 0.18 + (0.85 - 0.18) * np.sqrt(np.clip(-xs / 40, 0, 1)), strain)
img = CM(strain)[None, :, :]
FILM = ax.imshow(img, extent=(XL, XR, 0, HF), aspect="auto", zorder=2, interpolation="bilinear")
tipglow = ax.scatter([0], [HF / 2], s=4000, color=CM(0.95), alpha=0.35, lw=0, zorder=3)
# load arrow
arrow = FancyArrow(XL - 20, HF / 2, -230, 0, width=24, head_width=80, head_length=110,
                   color=CM(0.9), zorder=3, length_includes_head=True)
ax.add_patch(arrow)

# atoms and glue bonds, faded in at the end of the zoom
xa = np.arange(-30, 31) * 5.0
ya = np.full_like(xa, HF / 2)
atoms = ax.scatter(xa, ya, s=300, c=[CM(0.85) if x < 0 else CM(0.3) for x in xa], edgecolors="white",
                   linewidths=1.2, zorder=6, alpha=0)
bond_segs = [MC.spring((x, -HG), (x, HF / 2), n=5, w=1.0) for x in xa if x >= 0]
bonds = LineCollection(bond_segs, colors=[CM(0.4)], lw=2.0, zorder=5, alpha=0)
ax.add_collection(bonds)

SH = [pe.withStroke(linewidth=5, foreground="black")]
def label(x, y, s, **kw):
    return ax.text(x, y, s, color="white", fontsize=34, alpha=0, zorder=10, path_effects=SH, **kw)
L = [(label(-600, -260, "substrate", ha="center", va="center"), 1.2),
     (label(600, HF + 40, "film", ha="center", va="bottom"), 1.7),
     (label(600, -HG - 40, "glue layer", ha="center", va="top"), 2.2),
     (label(XL - 140, HF / 2 + 60, "load", ha="center", va="bottom"), 2.7),
     (label(0, HF + 40, "crack tip", ha="center", va="bottom"), 3.2)]
lab_atoms = label(-40, HF / 2 + 6, "atoms", ha="center", va="bottom")
lab_glue = label(40, -HG - 3, "glue bonds", ha="center", va="top")
fade_in = lambda t, t0, d=0.5: float(np.clip((t - t0) / d, 0, 1))
smooth = lambda x: x * x * (3 - 2 * x)

def view(t):
    z = smooth(float(np.clip((t - 5.0) / 5.0, 0, 1)))
    w = np.exp(np.log(2600.0) + z * (np.log(150.0) - np.log(2600.0)))
    cx = -150 * (1 - z); cy = (-150) * (1 - z) + (HF / 2 - 10) * z
    return cx, cy, w

def frame(i):
    t = i / FPS
    cx, cy, w = view(t); h = w * H_PX / W_PX
    ax.set_xlim(cx - w / 2, cx + w / 2); ax.set_ylim(cy - h / 2, cy + h / 2)
    for lab, t0 in L:
        lab.set_alpha(fade_in(t, t0) * (1 - fade_in(t, 4.6)))
    a = fade_in(t, 8.6, 1.0)
    atoms.set_alpha(a); bonds.set_alpha(a); FILM.set_alpha(1 - 0.8 * a); GLUE.set_alpha(1 - 0.8 * a)
    lab_atoms.set_alpha(a * (1 - fade_in(t, 10.0, 0.4))); lab_glue.set_alpha(lab_atoms.get_alpha())
    fig.canvas.draw()
    rgb = np.asarray(fig.canvas.buffer_rgba())[..., :3].astype(float)
    rgb *= fade_in(t, 0.0, 0.8) * (1 - fade_in(t, 10.3, 0.5))    # fade in, then out to black
    rgb += TARGET * smooth(fade_in(t, 10.8, 0.8))                 # fade in the clean movie's first frame
    return rgb.clip(0, 255).astype(np.uint8)

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "test":
        from PIL import Image
        for tt in (3.5, 7.0, 9.6, 11.0):
            Image.fromarray(frame(int(tt * FPS))).save(f"/tmp/work/setup_{tt}.png")
    else:
        out = os.path.join(HERE, "movies", "setup_macro_to_nano.mp4")
        p = subprocess.Popen(["ffmpeg", "-loglevel", "error", "-y", "-f", "rawvideo", "-pix_fmt", "rgb24",
                              "-s", f"{W_PX}x{H_PX}", "-r", str(FPS), "-i", "-", "-c:v", "libx264",
                              "-pix_fmt", "yuv420p", "-crf", "18", "-preset", "slow", out], stdin=subprocess.PIPE)
        for i in range(NFR):
            p.stdin.write(frame(i).tobytes())
        p.stdin.close(); p.wait()
        print("wrote", out)

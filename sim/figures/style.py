"""House figure style for the lattice-fracture figures.

Copied from Markus Buehler's own plotting helpers (Protein-Signature-paper/scripts/common.py,
read-only reference): ORBIT palette of five blues, Arial for all text (rule from Markus) and LaTeX
(Computer Modern) for equations and symbols, small regular-weight type, panel letter plus short title, framed legends,
boxed call-outs, left and bottom spines only, no grid, every text 5.5 pt as printed, PDF + PNG.
Protein-specific helpers removed.
"""
import logging
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
logging.getLogger("matplotlib.font_manager").setLevel(logging.ERROR)

# One palette for every figure (ORBIT, five blues from night to pale) with its tints. Categories that used to differ in
# hue differ in lightness, and where needed in line style, marker or hatch. House style: Arial, small type, a regular-weight panel
# letter with at most a short title in regular weight (descriptions belong in the caption), all other text in regular
# weight, framed legends, boxed call-outs, left and bottom spines only, no grid.
NIGHT, NAVY, BLUE, SKY, PALE = "#080E25", "#142C58", "#2257A5", "#447BFA", "#A3C4FF"
MIST, PALEST, RULE = "#E0EAFF", "#F3F7FF", "#C7D7F1"         # tints for fills, table cells and frames
INK, MUTED, GRID = NIGHT, "#556583", "#DFEAFB"
TEAL, ORANGE, PURPLE, GOLD, RED = NAVY, SKY, PALE, PALE, NIGHT   # names of the earlier palette, kept for the plotting code
AQUA = TEAL
DARK, GRAY, LIGHT = NIGHT, "#8A9EC0", MIST
CREAM, PALE_TEAL, PALE_BLUE, PALE_ORANGE, PALE_PURPLE = PALEST, MIST, MIST, "#C3D6FF", PALEST
SS_COLOUR = {"H": SKY, "E": NAVY, "C": MIST}
SS_NAME = {"H": "Helix", "E": "Strand", "C": "Coil"}
AREA_COLOUR = {-1: "#D2E0FF", 0: PALEST, 1: "#B9C8E3"}
AREA_NAME = {-1: "Fifth Below", 0: "Home", 1: "Fifth Above"}
PART_COLOUR = {"melody": NAVY, "canon": SKY, "chords": GRAY, "choir": GRAY, "bass": NIGHT}
NOTE = ["C", "C♯", "D", "E♭", "E", "F", "F♯", "G", "A♭", "A", "B♭", "B"]

# Arial lacks the flat sign and a few symbols; Arial Unicode MS (the same design) is the fallback.
plt.rcParams.update({
    "font.family": ["Arial"], "font.size": 7, "mathtext.fontset": "cm", "mathtext.default": "it",  # Markus: text Arial, math LaTeX (Computer Modern)
    "axes.edgecolor": INK, "axes.labelcolor": INK, "text.color": INK, "xtick.color": INK, "ytick.color": INK,
    "axes.linewidth": .6, "xtick.major.width": .6, "ytick.major.width": .6, "xtick.major.size": 2.5, "ytick.major.size": 2.5,
    "xtick.major.pad": 2, "ytick.major.pad": 2, "xtick.labelsize": 6.5, "ytick.labelsize": 6.5,
    "axes.labelsize": 7, "axes.labelweight": "normal", "axes.labelpad": 2.5,
    "axes.spines.top": False, "axes.spines.right": False, "axes.titlesize": 8, "axes.titleweight": "normal", "axes.titlepad": 4,
    "axes.titlelocation": "left", "legend.frameon": True, "legend.fancybox": True, "legend.edgecolor": RULE, "legend.facecolor": "white",
    "legend.framealpha": .95, "legend.fontsize": 6.2, "legend.handletextpad": .5, "legend.labelspacing": .3, "legend.borderpad": .45,
    "legend.borderaxespad": .4, "patch.linewidth": .5, "figure.dpi": 150, "savefig.bbox": "tight", "savefig.pad_inches": .03,
    "pdf.fonttype": 42, "lines.linewidth": 1.2, "lines.markersize": 3.2,
})

# LaTeX look for math: matplotlib's mathtext sets digits and parentheses in italic
# (cmti10); LaTeX sets them upright (cmr10). Wrap them in \mathrm inside $...$.
import re as _re
import matplotlib.text as _mtext
_DIG = _re.compile(r"(?<![\\a-zA-Z])(\d+(?:\.\d+)?|[()])")
def _latexify(s):
    if not isinstance(s, str) or "$" not in s:
        return s
    parts = s.split("$")
    for i in range(1, len(parts), 2):
        parts[i] = _DIG.sub(lambda m: r"\mathrm{" + m.group(1) + "}", parts[i])
    return "$".join(parts)
if not getattr(_mtext.Text, "_latex_digits", False):
    _orig_set_text = _mtext.Text.set_text
    def _set_text(self, s):
        return _orig_set_text(self, _latexify(s) if isinstance(s, str) else s)
    _mtext.Text.set_text = _set_text
    _mtext.Text._latex_digits = True

WIDTH = 7.0                                                   # text width of the paper, inches
PRINT = .75                                                   # plots are saved at 1 / PRINT of their print size, so 7 pt prints at 5.25 pt
TITLE = 7.5                                                   # panel letter and title, points before PRINT
EDGE = dict(edgecolor=INK, linewidth=.3)                      # outline of scatter markers


def on(colour):
    """Text colour that reads on a fill of this colour: white on the dark blues, ink on the pale ones."""
    r, g, b = matplotlib.colors.to_rgb(colour)
    return "white" if .2126 * r + .7152 * g + .0722 * b < .42 else INK


def tint(colour, amount=.86):
    """The colour mixed with white (amount 1 is white)."""
    rgb = np.array(matplotlib.colors.to_rgb(colour))
    return tuple(rgb + (1 - rgb) * amount)


def callout(ax, text, xy=None, xytext=None, colour=TEAL, fontsize=6, ha="center", va="center", transform=None, rad=.0, **kwargs):
    """A boxed note in the colour of what it explains, with an arrow to xy when given."""
    box = dict(boxstyle="round,pad=0.3,rounding_size=0.25", facecolor=tint(colour, .9), edgecolor=colour, linewidth=.6)
    options = dict(fontsize=fontsize, fontweight="normal", color=INK, ha=ha, va=va, bbox=box, linespacing=1.15, zorder=6)
    options.update(kwargs)
    if xy is None:
        return ax.text(*xytext, text, transform=transform or ax.transData, **options)
    return ax.annotate(text, xy=xy, xytext=xytext, textcoords=transform or "data",
                       arrowprops=dict(arrowstyle="-|>", color=colour, lw=.8, shrinkA=2, shrinkB=2, mutation_scale=7,
                                       connectionstyle=f"arc3,rad={rad}"), **options)


def panel(ax, letter, text="", pad=None):
    """Panel label above the axes: a letter and, when needed, a short title, both in regular weight."""
    pad = plt.rcParams["axes.titlepad"] if pad is None else pad
    ax.set_title(letter, loc="left", fontsize=TITLE, fontweight="normal", pad=pad)
    if text:
        ax.annotate(text, xy=(0, 1), xycoords="axes fraction", xytext=(TITLE * 1.2, pad), textcoords="offset points", fontsize=TITLE,
                    fontweight="normal", ha="left", va="baseline", annotation_clip=False)


def figpanel(fig, x, y, letter, text=""):
    """The same panel label at a position of the figure (fractions), for panels without ordinary axes."""
    fig.text(x, y, letter, fontsize=TITLE, fontweight="normal", va="top")
    if text:
        fig.text(x + TITLE * 1.2 / 72 / fig.get_size_inches()[0], y, text, fontsize=TITLE, va="top")


def statbox(ax, text, x=.03, y=.96, colour=TEAL, ha="left", va="top", fontsize=6.2):
    """A tinted statistics box in axes coordinates."""
    return ax.text(x, y, text, transform=ax.transAxes, ha=ha, va=va, fontsize=fontsize, fontweight="normal", color=INK, linespacing=1.25,
                   bbox=dict(boxstyle="round,pad=0.35,rounding_size=0.25", facecolor=tint(colour, .88), edgecolor=tint(colour, .45), linewidth=.6), zorder=6)


def clean(ax, grid=None):
    """Axes without a grid unless one is asked for (grid="x", "y" or "both")."""
    if grid:
        ax.grid(axis=grid, color=GRID, linewidth=.4)
    ax.set_axisbelow(True)


# Every text in every figure prints at one size: TYPE points once the figure is placed at its width in the paper.
TYPE = 5.5
SEQ_FONT = ["Menlo", "Courier New"]                            # amino-acid letters and sequences: monospace
INCLUDE = {}   # width in the paper, fraction of the text width


def uniform(fig, name):
    """Set every text of the figure (labels, ticks, legends, call-outs, panel letters) to TYPE points as printed.

    The printed width is the tight bounding box that savefig writes, scaled to the width of the figure in the paper, so
    the font size in figure units is TYPE times (tight width / printed width); a few passes settle the bounding box.
    """
    from matplotlib.text import Text
    printed = INCLUDE.get(name, 1.0) * WIDTH
    pad = plt.rcParams["savefig.pad_inches"]
    size = TYPE
    for _ in range(4):
        fig.canvas.draw()
        width = fig.get_tightbbox(fig.canvas.get_renderer()).width + 2 * pad
        size = TYPE * width / printed
        for ax in fig.axes:
            ax.tick_params(labelsize=size)
        for artist in fig.findobj(Text):
            artist.set_fontsize(size)
    fig.canvas.draw()
    return size


def overlaps(fig, name):
    """Report pairs of visible texts whose boxes overlap in the saved figure (a layout check, nothing is moved)."""
    from matplotlib.text import Text
    renderer = fig.canvas.get_renderer()
    boxes = []
    for artist in fig.findobj(Text):
        if not artist.get_visible() or not artist.get_text().strip() or artist.get_alpha() == 0:
            continue
        try:
            box = artist.get_window_extent(renderer)
        except Exception:
            continue
        if box.width > 0 and box.height > 0:
            boxes.append((artist.get_text().strip(), box.expanded(.96, .9)))
    for i in range(len(boxes)):
        for j in range(i + 1, len(boxes)):
            if boxes[i][1].overlaps(boxes[j][1]):
                print(f"  TEXT OVERLAP in {name}: {boxes[i][0][:40]!r} / {boxes[j][0][:40]!r}")


def save(fig, folder, name, scale=PRINT, check=None):
    """Write the figure as PDF and PNG; plots are enlarged by 1 / scale, then every text is set to TYPE points as printed."""
    path = Path(folder) / (name + ".pdf")
    fig.set_size_inches(fig.get_size_inches() / scale)
    uniform(fig, name)
    overlaps(fig, name)
    if check:
        check(fig, name)
    fig.savefig(path)
    fig.savefig(path.with_suffix(".png"), dpi=200)
    plt.close(fig)
    print("wrote", path.name, flush=True)

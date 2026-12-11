#!/usr/bin/env python3
"""A-priori strain bound of a speed piece and the piece files that only differ by numbers.
gen_A.py tag : writes abox<tag>.json, Analytic/Apriori<tag>.lean (gen_apriori), and A<tag>.lean, Root<tag>.lean,
Root<tag>F.lean from the files of piece 9750 by substituting the numbers of the piece."""
import json, sys, re, subprocess
from fractions import Fraction as Fr
tag = sys.argv[1]
ROOT = "/root/work/LatticeFracture/LatticeFracture/Analytic/"
def ex(t): return {k: v for k, v in json.load(open(f"piece{t}.json"))["exact"].items()}
P, P0 = ex(tag), ex("9750")
V = json.load(open(f"conv{tag}.json"))
f = lambda s: float(Fr(s))
def q(x):
    x = Fr(x); return f"({x.numerator} / {x.denominator} : ℝ)"
def up(x, s=Fr(1, 100000)): return -((-Fr(x)) // s) * s
bl, bu, beu, rhou, tl, tu = (Fr(P[n]) for n in ("bl", "bu", "beu", "rhou", "tl", "tu"))
hr = up((1 - bl) * (beu / (3 + beu)) / (1 - Fr(158, 1000)) / Fr(2592, 1000))
emnA = rhou + 2 * hr; emxA = 2 * tu + 1 + rhou + 2 * hr
B = dict(emn=-float(emnA), emx=float(emxA), E1=float(emxA), rq=0.0, w1=1.0302, cc=[f(P["cc"]), f(P["cc"])], mF=1.0,
         mC=2 * float(bu) + 2 + 0.05, H0p=[float(tl), float(tu)], tF=0.0302,
         cF1=0.75 / 3.5 * 0.1718, cF2=0.75 * 0.0302 / 3.5 * 0.1718, cC1=V["c1"] * 0.0302, cC2=V["c2"] * 0.0302,
         b=[float(bl), float(bu)])
json.dump(B, open(f"abox{tag}.json", "w"), indent=1)
r = subprocess.run(["python3", "gen_apriori.py", f"Apriori{tag}", f"abox{tag}.json"], capture_output=True, text=True)
assert r.returncode == 0, r.stderr
print(r.stdout.strip().splitlines()[-1])
ap = open(ROOT + f"Apriori{tag}.lean").read()
m = re.search(r"amu\n\s+\(-\((\d+ / \d+)\) : ℝ\) \((\d+ / \d+) : ℝ\) e1", ap); assert m
emnP, emxP = Fr(m.group(1).replace(" ", "")), Fr(m.group(2).replace(" ", ""))
m2 = re.search(r"WkL \(-\((\d+ / \d+)\) : ℝ\).*WnL \(-\((\d+ / \d+)\) : ℝ\).*\|rh\| ≤ \((\d+ / \d+) : ℝ\) ∧ Rest \((\d+ / \d+) : ℝ\) \((\d+ / \d+) : ℝ\)", ap); assert m2
G0, h0, ra, Fn, dcn = (Fr(x.replace(" ", "")) for x in m2.groups())
m3 = re.search(r"hH1 : \((\d+ / \d+) : ℝ\) ≤ H0p", ap); assert Fr(m3.group(1).replace(" ", "")) <= tl
assert emnP >= emnA and emxP >= emxA
import math
WB = Fr(math.ceil((Fn + dcn) * 10) + 1, 10)
SB = Fr(math.ceil(max(G0 + 1, h0 + 1, 2 * WB + ra * emxP)) + 1)
# numbers of the 9750 files
a0 = open(ROOT + "Apriori9750.lean").read()
n0 = re.search(r"WkL \(-\((\d+ / \d+)\) : ℝ\).*WnL \(-\((\d+ / \d+)\) : ℝ\).*\|rh\| ≤ \((\d+ / \d+) : ℝ\) ∧ Rest \((\d+ / \d+) : ℝ\) \((\d+ / \d+) : ℝ\)", a0).groups()
def qs(s): x = Fr(s.replace(" ", "")); return f"({x.numerator} / {x.denominator} : ℝ)"
def sub(txt, pairs):
    # simultaneous substitution through placeholders
    for i, (a, b) in enumerate(pairs):
        if a not in txt: continue
        txt = txt.replace(a, f"@@{i}@@")
    for i, (a, b) in enumerate(pairs):
        txt = txt.replace(f"@@{i}@@", b)
    return txt
base = [(q(P0["bl"]), q(bl)), (q(P0["bu"]), q(bu)), ("(221 / 5 : ℝ)", q(SB))]
tA = open(ROOT + "A9750.lean").read()
pairs = base + [("(9 / 5 : ℝ)", q(WB)), ("(9181 / 10000 : ℝ)", q(beu)), ("(541 / 100000 : ℝ)", q(hr)), ("(77519 / 100000)", f"({emnP.numerator} / {emnP.denominator})"),
                ("(53917 / 20000 : ℝ)", q(emxP)), ("(43899 / 100000 : ℝ)", q(tl)),
                (qs(n0[3]), q(Fn)), (qs(n0[4]), q(dcn)), (qs(n0[2]), q(ra))]
for a, _ in pairs: assert a in tA, a
open(ROOT + f"A{tag}.lean", "w").write(sub(tA, pairs).replace("9750", tag))
for nm in ("Root", "RootF"):
    src = "Root9750.lean" if nm == "Root" else "Root9750F.lean"
    t = open(ROOT + src).read()
    for a, _ in base: assert a in t, a
    dst = f"Root{tag}.lean" if nm == "Root" else f"Root{tag}F.lean"
    open(ROOT + dst, "w").write(sub(t, base).replace("9750", tag))
print("A, Root, RootF written; hr", float(hr), "emn", float(emnP), "emx", float(emxP), "G0", float(G0), "ra", float(ra))

#!/usr/bin/env python3
"""Plan of the phase sub-ranges of a speed piece.  plan_piece.py tag
Covers the root phases pi - c, c from 10256/10000 down to -5973/10000 (the two trial phases), greedily by
sub-ranges that are excluded (X), treated by the free-body cut (K) or by the pointwise slope method (R).
Only the exact-arithmetic checks of the generators are run (scratch label ZZ); writes plan<tag>.json."""
import subprocess, sys, json, re
from fractions import Fraction as Fr
tag = sys.argv[1]
U = 10000
START, END = 10256, -5973
PAIRS = [(8000, 10256, "-8000/10000", "641/625", "Low", "Below"),
         (-1584, 8000, "1584/10000", "8000/10000", "Mid", "Low"),
         (-5973, -1584, "5973/10000", "-1584/10000", "Above", "Mid")]
WIDTHS = [2400, 2000, 1600, 1300, 1000, 800, 650, 500, 400, 300, 220, 160, 110, 80, 50, 30, 20, 10]
MINCUT = 0.03

def pair(a):
    for lo, hi, cp, cm, HI, LO in PAIRS:
        if lo < a <= hi: return lo, cp, cm, HI, LO
    raise ValueError(a)
def fr(c): return str(Fr(c, U))
def sh(cmd, env=None):
    import os
    e = dict(os.environ); e.pop("SHARP", None)
    if env: e.update(env)
    r = subprocess.run(cmd, shell=True, capture_output=True, text=True, env=e)
    return r.returncode, r.stdout + r.stderr

def try_x(a, b, cp, cm, HI, LO, np):
    sharp = False
    rc, o = sh(f"./exclint.sh {tag} ZZ {fr(a)} {fr(b)} {np} {cp} {cm} {HI} {LO}", {"SHARP": "1"} if sharp else None)
    return rc == 0 and "result None" in o
def try_k(a, b, cp, cm, HI, LO):
    rc, o = sh(f"./cutint.sh {tag} ZZ {fr(a)} {fr(b)} 12 {cp} {cm} {HI} {LO}")
    m = re.search(r"end0 ([-0-9.]+) end1 ([-0-9.]+)", o)
    return rc == 0 and m is not None and min(float(m.group(1)), float(m.group(2))) >= MINCUT
def try_r(a, b, cp, cm, HI, LO, xs, np):
    rc, o = sh(f"./subint.sh {tag} ZZ {fr(a)} {fr(b)} {xs} 24 {np} {cp} {cm} {HI} {LO}")
    return rc == 0

plan = []; a = START
while a > END:
    lo, cp, cm, HI, LO = pair(a)
    best = None
    for w in WIDTHS:
        b = max(a - w, lo)
        if best and a - b <= best[0]: break
        cands = [("X", None, 12), ("K", None, 12)] + [("R", xs, 12) for xs in ("3/20", "1/10", "1/20")] \
            + [("X", None, 22)] + [("R", xs, 22) for xs in ("3/20", "1/10", "1/20")]
        for kind, xs, np in cands:
            if kind == "X": ok = try_x(a, b, cp, cm, HI, LO, np)
            elif kind == "K": ok = try_k(a, b, cp, cm, HI, LO)
            else: ok = try_r(a, b, cp, cm, HI, LO, xs, np)
            if ok:
                best = (a - b, kind, xs, b, np); break
        if best: break
    if not best:
        print("FAIL at", a, "phase pi -", a / U); json.dump(plan, open(f"plan{tag}.json", "w"), indent=1); sys.exit(1)
    _, kind, xs, b, np = best
    n = sum(1 for p in plan if p["kind"] == kind) + 1
    plan.append(dict(kind=kind, label=f"{kind}{n:02d}", c1=fr(a), c2=fr(b), xs=xs, np=np, cp=cp, cm=cm, HI=HI, LO=LO))
    print(plan[-1]["label"], a, b, xs or "", np, flush=True)
    a = b
json.dump(plan, open(f"plan{tag}.json", "w"), indent=1)
print("plan ok:", len(plan), "sub-ranges")

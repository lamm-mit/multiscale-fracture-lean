#!/usr/bin/env python3
"""Crossing positions with wave phase in an interval [pi - c1, pi - c2] (c1 > c2): position range,
exponential weights, strains of the harmonic crack on the bonds right of the window, and the
coefficients Ah, Ev by interpolation between two reference phases pi + cp (file C<tag><HI>), pi - cm
(file C<tag><LO>).
  gen_endr.py tag label c1 c2 cp cm [N] [HI LO]      (default HI LO = Above Below)
Reads piece<tag>.json, coef<tag>Above.json, coef<tag>Below.json; writes Analytic/E<tag><label>.lean
and end<tag><label>.json."""
import sys, json, os
SHARP = os.environ.get('SHARP', '0') == '1'   # sharp kernel constants, exact tip value
from fractions import Fraction as Fr
tag, lab = sys.argv[1], sys.argv[2]
c1, c2, cp, cm = (Fr(x) for x in sys.argv[3:7])
NI = int(sys.argv[7]) if len(sys.argv) > 7 else 16
HI, LO = (sys.argv[8], sys.argv[9]) if len(sys.argv) > 9 else ("Above", "Below")
assert c1 > c2
E = {k: Fr(v) for k, v in json.load(open(f"piece{tag}.json"))["exact"].items() if isinstance(v, str)}
bl, bu, xl, xu, bel, beu, rl, ru, tA, tB, tu = (E[n] for n in ("bl", "bu", "xl", "xu", "bel", "beu", "rhol", "rhou", "tA", "tB", "tu"))
CA = {k: [Fr(x) for x in v] for k, v in json.load(open(f"coef{tag}{HI}.json"))["exact"].items()}
CB = {k: [Fr(x) for x in v] for k, v in json.load(open(f"coef{tag}{LO}.json"))["exact"].items()}
def q(x):
    x = Fr(x)
    s = f"({abs(x.numerator)} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({abs(x.numerator)} : ℝ)"
    return s if x >= 0 else f"(-{s})"
def up(x, u): return -((-Fr(x)) // u) * u
def dn(x, u): return (Fr(x) // u) * u
U4, U6, U9 = Fr(1, 10**4), Fr(1, 10**6), Fr(1, 10**9)
cosU = lambda x: 1 - x**2/2 + x**4/24 - x**6/720 + x**8/40320
cosL = lambda x: 1 - x**2/2 + x**4/24 - x**6/720
sinU = lambda x: x - x**3/6 + x**5/120 - x**7/5040 + x**9/362880
sinL = lambda x: x - x**3/6 + x**5/120 - x**7/5040
N = 64
def expU(y, u=U9):
    t = y / N
    return up((1 / (1 + t + t*t/2))**N, u)
def expL(y, u=U6): return dn((1 - y / N)**N, u)
PL, PU = Fr(3141592, 10**6), Fr(3141593, 10**6)
p1, p2 = PL - c1, PU - c2
th = Fr(233, 10000) if SHARP else Fr(79, 1000)
elo = dn((tA - th - p2) / xl - Fr(1, 2), U4); ehi = up((tB + th - p1) / xu - Fr(1, 2), U4)
assert ehi + 2 <= 0 and elo + 2 >= -3, (float(elo), float(ehi))
ahead = ehi + 3 > 0
y35_1, y35_2 = -Fr(7, 2) * (ehi + 1), -Fr(7, 2) * (ehi + 2)
y3_1, y3_2 = -3 * (ehi + 1), -3 * (ehi + 2)
tF, mF = expU(y35_1), expU(y35_2)
X1, X2, e3 = expU(y3_1), expU(y3_2), expU(Fr(3))
Wu = up(X1 * (1 + e3), U9)
hu = up((1 - bl) * (beu / (3 + beu)) / (1 - Fr(158, 1000)) / Fr(2592, 1000), U6)
rr2 = 2 * hu; rr1 = up(hu * (X2 + X1), U9)
# bonds behind the tip: pi - theta in [A, B], theta = psi - xi (s - eta_s)
T = min(Fr(2), -1 - elo)
A1 = dn(c2 + xl, U6); B1 = up(c1 + xu * T, U6); B1e = up(c1 + xu, U6)
assert A1 >= 0 and B1 <= Fr(314, 100), (float(A1), float(B1))
cLq = dn(-1 + 2 * sinL(A1 / 2)**2, U6); cUq = up(-1 + 2 * sinU(B1 / 2)**2, U6); c1U = up(-1 + 2 * sinU(B1e / 2)**2, U6)
pmax = lambda c: max(rl * c, ru * c); pmin = lambda c: min(rl * c, ru * c)
wlo = dn(1 - pmax(cUq) - rr2, U6); whi = up(1 - pmin(cLq) + rr2, U6)
e1L = dn(1 - pmax(c1U) - rr1, U6); e1U = up(1 - pmin(cLq) + rr1, U6)
chl, chu = tA - th, tB + th
pu = up(1 / (10 * (1 - bu)), U6); e0 = expL(th); pl = dn(1 / (10 * (1 - bl)), U6)
gU_, gL_ = Fr(10239, 10000), Fr(9767, 10000); errS = Fr(1003, 10000) + Fr(2385, 100000) * beu
dm = dn(sinL(xl / 2), U6); dM = up(sinU(xu / 2), U6)
ivs = []; grid = []
if ahead:
    u0 = -(ehi + 2)
    grid = [u0] + [dn(u0 + (1 - u0) * i / NI, U4) for i in range(1, NI)] + [Fr(1)]
    for i in range(NI):
        ul, uh = grid[i], grid[i + 1]
        A, B = chl + xl * ul / 2, chu + xu * uh / 2
        assert B <= Fr(157, 100)
        cm_ = dn(cosL(B), U6); cM = up(cosU(A), U6); sm = dn(sinL(xl * ul / 2), U6); sM = up(sinU(xu * uh / 2), U6)
        el = expL(beu * (1 - ul)); br = bel * el - (Fr(3108, 10000) + Fr(853, 10000) * beu)
        assert cm_ >= 0 and sm >= 0
        gl = dn(ul - ru * (cM * sM / dm), U6); gu = up(uh - rl * (cm_ * sm / dM), U6)
        if SHARP:
            elU = min(Fr(1), expU(bel * (1 - uh), U6))
            du = up(gU_ * (beu * (1 - el) + errS) / pl, U6)
            dl = max(Fr(0), dn((gL_ * bel * (1 - elU) - gU_ * errS) / pu, U6))
            ivs.append(dict(ul=ul, uh=uh, cm=cm_, cM=cM, sm=sm, sM=sM, el=el, elU=elU, dl=dl, du=du, gl=gl, gu=gu,
                            lo=gl + dl - 2 * hu, hi=du + gu + 2 * hu))
            continue
        assert br >= 0
        hl = dn(e0 * br / pu, U6)
        ivs.append(dict(ul=ul, uh=uh, cm=cm_, cM=cM, sm=sm, sM=sM, el=el, hl=hl, gl=gl, gu=gu,
                        lo=gl - 2 * hu, hi=tu - hl + gu + 2 * hu))
emn = dn(min([wlo] + [v["lo"] for v in ivs]), U6); emx = up(max([whi] + [v["hi"] for v in ivs]), U6)
# ---- coefficients by interpolation: t1 = sin(psi+ - psi), t2 = sin(psi - psi-), S = sin(cp + cm)
def sinbox(A, B):
    assert 0 <= A <= B <= Fr(314, 100)
    lo = dn(2 * sinL(A / 2) * cosL(B / 2), U9); hi = up(2 * sinU(B / 2) * cosU(A / 2), U9)
    assert sinL(A / 2) >= 0 and cosL(B / 2) >= 0
    return lo, hi
a1A, a1B = cp + c2 - (PU - PL), cp + c1 + (PU - PL)       # psi+ - psi
a2A, a2B = cm - c1 - (PU - PL), cm - c2 + (PU - PL)       # psi - psi-
a1A, a2A = max(a1A, Fr(0)), max(a2A, Fr(0))
t1L, t1U = sinbox(a1A, a1B); SL, SU = sinbox(cp + cm, cp + cm)
T2MONO = a2B <= Fr(157, 100)          # psi - psi- in [0, pi/2]: monotone enclosure of the sine
if T2MONO: t2L, t2U = dn(sinL(a2A), U9), up(sinU(a2B), U9)
else: t2L, t2U = sinbox(a2A, a2B)
hh = (cp + cm) / 2; wlo_, whi_ = c2 + (cp - cm) / 2, c1 + (cp - cm) / 2
wB = max(abs(wlo_), abs(whi_)); wA = Fr(0) if wlo_ * whi_ <= 0 else min(abs(wlo_), abs(whi_))
assert wB <= Fr(157, 100) and sinL(hh) >= 0 and cosL(wB) >= 0
uL = dn(2 * sinL(hh) * cosL(wB), U9); uU = up(2 * sinU(hh) * cosU(wA), U9)
if wA == 0: W1 = "(abs_nonneg _)"
elif wlo_ > 0: W1 = "(by rw [le_abs]; left; linarith)"
else: W1 = "(by rw [le_abs]; right; linarith)"
def interp(C, Xm, Xp):
    (Cc, rC), (X1c, r1), (X2c, r2) = C, Xm, Xp
    a, bb = X1c - Cc, X2c - X1c
    aL, aU = dn(min(a * uL, a * uU), U9), up(max(a * uL, a * uU), U9)
    bL, bU = dn(min(bb * t2L, bb * t2U), U9), up(max(bb * t2L, bb * t2U), U9)
    qL = dn(min((aL + bL) / SL, (aL + bL) / SU), U9); qU = up(max((aU + bU) / SL, (aU + bU) / SU), U9)
    eu = max(uU - SL, SU - uL)
    er = up((rC * eu + r1 * (uU - t2L) + r2 * t2U) / SL, U9)
    return dict(aL=aL, aU=aU, bL=bL, bU=bU, qL=qL, qU=qU, eu=eu, er=er, lo=dn(Cc + qL - er, U9), hi=up(Cc + qU + er, U9))
IA = interp(CB["eCh"], CB["eAh"], CA["eAh"]); IE = interp(CB["eMv"], CB["eEv"], CA["eEv"])
json.dump(dict(eta=[float(elo), float(ehi)], tF=float(tF), mF=float(mF), Wu=float(Wu), emn=float(emn), emx=float(emx),
               e1=[float(e1L), float(e1U)], Ah=[float(IA["lo"]), float(IA["hi"])], Ev=[float(IE["lo"]), float(IE["hi"])],
               exact=dict(elo=str(elo), ehi=str(ehi), tF=str(tF), mF=str(mF), Wu=str(Wu), emn=str(emn), emx=str(emx),
                          e1L=str(e1L), e1U=str(e1U), AhL=str(IA["lo"]), AhU=str(IA["hi"]), EvL=str(IE["lo"]), EvU=str(IE["hi"]))),
          open(f"end{tag}{lab}.json", "w"), indent=1)
print("eta", float(elo), float(ehi), "ahead", ahead, "tF", float(tF), "mF", float(mF), "Wu", float(Wu), "wave", float(wlo), float(whi),
      "emn", float(emn), "emx", float(emx), "e1", float(e1L), float(e1U), "Ah", float(IA["lo"]), float(IA["hi"]), "Ev", float(IE["lo"]), float(IE["hi"]))
PB = f"PieceB k b kp ξ₁ ζ₁ β {q(bl)} {q(bu)}"
H = "(UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β)"
STR = f"-({H} (s + 1)).re - {H} s).re)"
def ex(name, expr, y, val):
    return f"""  have {name} : Real.exp ({expr}) ≤ {q(val)} :=
    exp_le_of_neg {N} (by norm_num) (y := {q(y)}) (by norm_num) (by linarith) (by norm_num)"""
def interval(i, v):
    if SHARP:
        dlp = "Or.inl (by norm_num)" if v['dl'] == 0 else "Or.inr (by norm_num)"
        return f"""  have I{i} : ∀ s : ℝ, {q(-v['uh'])} ≤ s → s ≤ {q(-v['ul'])} →
      {q(emn)} * (kp / (k - b)) ≤ {STR} ∧ {STR} ≤ {q(emx)} * (kp / (k - b)) := by
    intro s h1 h2
    obtain ⟨a1, a2⟩ := P.S.harm_bond_ahead_sharp W hπ (s := s) (ul := {q(v['ul'])}) (uh := {q(v['uh'])})
      (xl := {q(xl)}) (xu := {q(xu)}) (χl := {q(chl)}) (χu := {q(chu)}) (ρl := {q(rl)}) (ρu := {q(ru)})
      (βl := {q(bel)}) (βu := {q(beu)}) (cm := {q(v['cm'])}) (cM := {q(v['cM'])}) (sm := {q(v['sm'])}) (sM := {q(v['sM'])})
      (dm := {q(dm)}) (dM := {q(dM)}) (el := {q(v['el'])}) (elU := {q(v['elU'])}) (pl := {q(pl)}) (pu := {q(pu)})
      (dl := {q(v['dl'])}) (du := {q(v['du'])}) (hr := {q(hu)}) (gl := {q(v['gl'])}) (gu := {q(v['gu'])})
      (by linarith) (by linarith) (by norm_num) (by norm_num) x.1.le x.2.le (by norm_num) (by norm_num)
      hχ1 hχ2 (by norm_num) r.1 r.2 (by norm_num) bt.1.le bt.2.le (by norm_num) (by norm_num)
      (by norm_num [cosL]) (by norm_num) (by norm_num [cosU]) (by norm_num [sinL]) (by norm_num)
      (by norm_num [sinU]) (by norm_num [sinL]) (by norm_num) (by norm_num [sinU])
      (exp_ge_of_neg {N} (by norm_num) (by norm_num) (by norm_num))
      ({'(by norm_num)' if v['elU'] == 1 else f"exp_le_of_neg {N} (by norm_num) (y := {q(bel * (1 - v['uh']))}) (by norm_num) (by norm_num) (by norm_num)"}) (by norm_num)
      hpl (by norm_num) hpu (by norm_num) (by norm_num) ({dlp}) hh (by norm_num) (by norm_num)
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num) hp.le) a1,
      a2.trans (mul_le_mul_of_nonneg_right (by norm_num) hp.le)⟩"""
    return f"""  have I{i} : ∀ s : ℝ, {q(-v['uh'])} ≤ s → s ≤ {q(-v['ul'])} →
      {q(emn)} * (kp / (k - b)) ≤ {STR} ∧ {STR} ≤ {q(emx)} * (kp / (k - b)) := by
    intro s h1 h2
    obtain ⟨a1, a2⟩ := P.S.harm_bond_ahead W hπ (s := s) (ul := {q(v['ul'])}) (uh := {q(v['uh'])})
      (xl := {q(xl)}) (xu := {q(xu)}) (χl := {q(chl)}) (χu := {q(chu)}) (ρl := {q(rl)}) (ρu := {q(ru)})
      (βl := {q(bel)}) (βu := {q(beu)}) (cm := {q(v['cm'])}) (cM := {q(v['cM'])}) (sm := {q(v['sm'])}) (sM := {q(v['sM'])})
      (dm := {q(dm)}) (dM := {q(dM)}) (el := {q(v['el'])}) (e0 := {q(e0)}) (pu := {q(pu)}) (hl := {q(v['hl'])})
      (tu := {q(tu)}) (hr := {q(hu)}) (gl := {q(v['gl'])}) (gu := {q(v['gu'])})
      (by linarith) (by linarith) (by norm_num) (by norm_num) x.1.le x.2.le (by norm_num) (by norm_num)
      hχ1 hχ2 (by norm_num) r.1 r.2 (by norm_num) bt.1.le bt.2.le (by norm_num) (by norm_num)
      (by norm_num [cosL]) (by norm_num) (by norm_num [cosU]) (by norm_num [sinL]) (by norm_num)
      (by norm_num [sinU]) (by norm_num [sinL]) (by norm_num) (by norm_num [sinU])
      (exp_ge_of_neg {N} (by norm_num) (by norm_num) (by norm_num)) (by norm_num) he0 (by norm_num) hpu
      (by norm_num) (by norm_num) (by norm_num) ht.2 hh (by norm_num) (by norm_num)
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num) hp.le) a1,
      a2.trans (mul_le_mul_of_nonneg_right (by norm_num) hp.le)⟩"""
def chain(i, ind):
    sp = " " * ind
    if i == NI - 1:
        return f"{sp}exact I{i} s (by linarith) cs"
    return (f"{sp}rcases le_total s {q(-grid[i + 1])} with c' | c'\n"
            f"{sp}· have cs := c'\n" + chain(i + 1, ind + 2) + "\n"
            f"{sp}· exact I{i} s c' cs")
if ahead:
    aheadcase = f"    · have cs : s ≤ {q(-grid[0])} := by linarith [hη.2]\n" + chain(0, 6)
else:
    aheadcase = "    · exfalso; linarith [hη.2]"
def interp_call(I, h):
    g = lambda n: q(I[n])
    return f"""interp_encl3 {h} (SL := {q(SL)}) (SU := {q(SU)}) (uL := {q(uL)}) (uU := {q(uU)})
      (t2L := {q(t2L)}) (t2U := {q(t2U)}) (aL := {g('aL')}) (aU := {g('aU')}) (bL := {g('bL')}) (bU := {g('bU')})
      (qL := {g('qL')}) (qU := {g('qU')}) (eu := {g('eu')}) (er := {g('er')})"""
NN = " ".join(["(by norm_num)"] * 15)
PLO = f"(π - {q(cm)})" if cm >= 0 else f"(π + {q(-cm)})"
PHI = f"π + {q(cp)}" if cp >= 0 else f"π - {q(-cp)}"
HT2 = (f"""  have ht2' := trig_encl (x := ψ - {PLO}) (A := {q(a2A)}) (B := {q(a2B)}) (by norm_num) (by linarith)
    (by linarith) (by norm_num)
  have ht2 := ht2'.2.2""" if T2MONO else
       f"""  have ht2 := sin_encl_half (x := ψ - {PLO}) (A := {q(a2A)}) (B := {q(a2B)}) (by norm_num) (by linarith)
    (by linarith) (by norm_num) (by norm_num [sinL]) (by norm_num [cosL])""")
if SHARP:
    CHIBLOCK = f"""  have hχb := chiS P
  have hχ1 : {q(chl)} ≤ waveChi k b kp ξ₁ ζ₁ β := hχb.1.trans' (by norm_num)
  have hχ2 : waveChi k b kp ξ₁ ζ₁ β ≤ {q(chu)} := hχb.2.trans (by norm_num)"""
    ETA = f"eta_range_box (elo := {q(elo)}) (ehi := {q(ehi)}) hψ hχ1 hχ2"
    HPL = f"""  have hpl : {q(pl)} ≤ kp / (k - b) := by
    rw [le_div_iff₀ (by linarith)]
    have := P.S.hN
    have := P.hb1
    nlinarith
"""
    IMPS = f"import LatticeFracture.Analytic.HarmAheadSharp\nimport LatticeFracture.Analytic.Dev{tag}\n"
else:
    CHIBLOCK = f"""  obtain ⟨θ, hθ, hχ, ha1, ha2⟩ := chi P
  obtain ⟨hθ1, hθ2⟩ := abs_le.mp hθ
  have hχ1 : {q(chl)} ≤ waveChi k b kp ξ₁ ζ₁ β := by rw [hχ]; linarith
  have hχ2 : waveChi k b kp ξ₁ ζ₁ β ≤ {q(chu)} := by rw [hχ]; linarith"""
    ETA = f"eta_range (elo := {q(elo)}) (ehi := {q(ehi)}) hψ hχ hθ ha1 ha2"
    HPL = ""
    IMPS = ""
HE0 = "" if SHARP else f"""  have he0 : {q(e0)} ≤ Real.exp (-0.079) :=
    exp_ge_of_neg {N} (by norm_num) (by norm_num) (by norm_num)"""
out = f"""/-
# Piece {tag}, crossing positions with wave phase in `[π - {c1}, π - {c2}]` (sub-interval {lab})
(generated by `sim/gen/gen_endr.py {tag} {lab} {c1} {c2} {cp} {cm} {NI} {HI} {LO}`)

Position range, exponential weights, strains of the harmonic crack on the bonds right of the
window, and the coefficients `sysAh`, `sysEv` by interpolation between the two trial phases.
-/
import LatticeFracture.Analytic.P{tag}
import LatticeFracture.Analytic.TrialEnd
import LatticeFracture.Analytic.HarmAhead
import LatticeFracture.Analytic.RestWave
import LatticeFracture.Analytic.PhaseTools
import LatticeFracture.Analytic.C{tag}{HI}
import LatticeFracture.Analytic.C{tag}{LO}
{IMPS}
namespace LatticeFracture.P{tag}

open Real

variable {{k b kp ξ₁ ζ₁ β : ℝ}}

set_option maxHeartbeats 3200000 in
theorem end{lab} (P : {PB}) {{σ B : ℝ}} {{Lm : ℂ → ℂ}}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {{ηs ψ : ℝ}}
    (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    (hψ1 : π - {q(c1)} ≤ ψ) (hψ2 : ψ ≤ π - {q(c2)}) :
    ({q(elo)} ≤ ηs ∧ ηs ≤ {q(ehi)}) ∧
    (Real.exp (7 / 2 * (ηs + 1)) ≤ {q(tF)} ∧ Real.exp (7 / 2 * (ηs + 2)) ≤ {q(mF)}
      ∧ Real.exp (3 * (ηs + 1)) * (1 + Real.exp (-3)) ≤ {q(Wu)}) ∧
    (∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 →
      {q(emn)} * (kp / (k - b)) ≤ {STR}
      ∧ {STR} ≤ {q(emx)} * (kp / (k - b))) ∧
    (∀ e1 : ℝ, e1 * (kp / (k - b)) = -({H} (ηs + 2)).re - {H} (ηs + 1)).re) →
      {q(e1L)} ≤ e1 ∧ e1 ≤ {q(e1U)}) ∧
    0 ≤ {H} 0).re := by
  have x := xi P
  have bt := beta P
  have r := rho P
{CHIBLOCK}
  have hk := P.S.kd.hk
  have hkp := P.S.kd.hkp
  have hkb : b < k := P.S.kd.hbk
  have hp : 0 < kp / (k - b) := div_pos hkp (by linarith)
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  have hπ : ξ₁ ≤ π := by linarith [x.2]
  have h0 : 0 ≤ {H} 0).re :=
    (abs_nonneg _).trans (W.re_UcF_ahead_le P.S.hβ (fun x => (P.S.Up_re' x).1)
      (fun x => (P.S.Up_re' x).2) le_rfl)
  have ht := tip P W h0
  have hpu : kp / (k - b) ≤ {q(pu)} := by
    rw [div_le_iff₀ (by linarith)]
    have := P.S.hN
    have := P.hb2
    nlinarith
{HPL}  have hη := {ETA} x.1 x.2 (by norm_num)
    (ψ1 := {q(p1)}) (ψ2 := {q(p2)}) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
{ex('hT', '7 / 2 * (ηs + 1)', y35_1, tF)}
{ex('hM', '7 / 2 * (ηs + 2)', y35_2, mF)}
{ex('h31', '3 * (ηs + 1)', y3_1, X1)}
{ex('h32', '3 * (ηs + 2)', y3_2, X2)}
  have he3 : Real.exp (-3) ≤ {q(e3)} :=
    exp_le_of_neg {N} (by norm_num) (y := (3 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hW : Real.exp (3 * (ηs + 1)) * (1 + Real.exp (-3)) ≤ {q(Wu)} := by
    have h0 := (Real.exp_pos (-3)).le
    have h1 := (Real.exp_pos (3 * (ηs + 1))).le
    have := mul_le_mul h31 (by linarith : 1 + Real.exp (-3) ≤ 1 + {q(e3)}) (by linarith) (by norm_num)
    exact this.trans (by norm_num)
  have hR0 := P.S.harmR_nonneg
  have hh : harmR k kp β ≤ {q(hu)} * (kp / (k - b)) := by
    have := (harmR_div_le hk hkp hkb P.S.hβ P.hb1 bt.2.le).trans
      (by norm_num : (1 - {q(bl)}) * ({q(beu)} / (3 + {q(beu)})) / (1 - 0.158) / 2.592 ≤ {q(hu)})
    exact (div_le_iff₀ hp).mp this
  have hrr2 : harmR k kp β * 2 ≤ {q(rr2)} * (kp / (k - b)) := by linarith
  have hrr1 : harmR k kp β * (Real.exp (3 * (ηs + 2)) + Real.exp (3 * (ηs + 1)))
      ≤ {q(rr1)} * (kp / (k - b)) := by
    have h0 : 0 ≤ Real.exp (3 * (ηs + 2)) + Real.exp (3 * (ηs + 1)) := by positivity
    have := mul_le_mul hh (add_le_add h32 h31) h0 (by positivity)
    refine this.trans ?_
    have e : {q(hu)} * (kp / (k - b)) * ({q(X2)} + {q(X1)}) = {q(hu)} * ({q(X2)} + {q(X1)}) * (kp / (k - b)) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by norm_num) hp.le
  have hcos : ∀ θ', ψ - {q(xu)} * {q(T)} ≤ θ' → θ' ≤ ψ - {q(xl)} →
      {q(cLq)} ≤ Real.cos θ' ∧ Real.cos θ' ≤ {q(cUq)} := by
    intro θ' h1 h2
    obtain ⟨c1, c2⟩ := cos_pi_sub_wide (θ := θ') (A := {q(A1)}) (B := {q(B1)}) (by norm_num)
      (by linarith) (by linarith) (by norm_num) (by norm_num [sinL])
    constructor
    · refine le_trans ?_ c1; norm_num [sinL]
    · refine c2.trans ?_; norm_num [sinU]
{HE0}
{chr(10).join(interval(i, v) for i, v in enumerate(ivs))}
  refine ⟨hη, ⟨hT, hM, hW⟩, ?_, ?_, h0⟩
  · intro s h1 h2
    rcases le_total (s + 1) 0 with c | c
    · obtain ⟨a1, a2⟩ := P.S.harm_bond_phase W hπ (T := {q(T)}) x.1.le x.2.le hψ h1 (by linarith [hη.1]) c hcos hrr2
      have m1 := lin_between_hi (c := {q(cUq)}) r.1 r.2 (hi := {q(pmax(cUq))}) (by norm_num) (by norm_num)
      have m2 := lin_between_lo (c := {q(cLq)}) r.1 r.2 (lo := {q(pmin(cLq))}) (by norm_num) (by norm_num)
      constructor
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hp.le) a1
        linarith
      · refine a2.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
        linarith
{aheadcase}
  · intro e1 he1
    have key := abs_le.mp (P.S.harm_e1 W (by linarith [hη.2]) hψ hrr1 he1)
    obtain ⟨c1, c2⟩ := cos_pi_sub_wide (θ := ψ - ξ₁) (A := {q(A1)}) (B := {q(B1e)}) (by norm_num)
      (by linarith [x.1]) (by linarith [x.2]) (by norm_num) (by norm_num [sinL])
    have d1 : {q(cLq)} ≤ Real.cos (ψ - ξ₁) := by refine le_trans ?_ c1; norm_num [sinL]
    have d2 : Real.cos (ψ - ξ₁) ≤ {q(c1U)} := by refine c2.trans ?_; norm_num [sinU]
    have hρ0 : 0 ≤ waveRho k b kp ξ₁ ζ₁ β := le_trans (by norm_num) r.1
    have m1 : waveRho k b kp ξ₁ ζ₁ β * Real.cos (ψ - ξ₁) ≤ {q(pmax(c1U))} :=
      (mul_le_mul_of_nonneg_left d2 hρ0).trans
        (by have := lin_between_hi (c := {q(c1U)}) r.1 r.2 (hi := {q(pmax(c1U))}) (by norm_num) (by norm_num); linarith)
    have m2 : {q(pmin(cLq))} ≤ waveRho k b kp ξ₁ ζ₁ β * Real.cos (ψ - ξ₁) :=
      le_trans (by have := lin_between_lo (c := {q(cLq)}) r.1 r.2 (lo := {q(pmin(cLq))}) (by norm_num) (by norm_num); linarith)
        (mul_le_mul_of_nonneg_left d1 hρ0)
    constructor
    · linarith [key.1]
    · linarith [key.2]

set_option maxHeartbeats 1600000 in
theorem coef{lab} (P : {PB}) (hk : 0 < k)
    {{ω k₁ : ℝ}} (hω : 0 < ω) (hω2 : b * ω ^ 2 = k) (hk₁ : k₁ = k / 4) (ηs : ℝ) {{ψ : ℝ}}
    (hψ1 : π - {q(c1)} ≤ ψ) (hψ2 : ψ ≤ π - {q(c2)}) :
    ({q(IA['lo'])} ≤ sysAh k b ω ηs 10 1 0 (waveRho k b kp ξ₁ ζ₁ β) ψ ξ₁
      ∧ sysAh k b ω ηs 10 1 0 (waveRho k b kp ξ₁ ζ₁ β) ψ ξ₁ ≤ {q(IA['hi'])}) ∧
    ({q(IE['lo'])} ≤ sysEv k b ω ηs 10 (alphaM k b ω ηs 10) 1 (waveRho k b kp ξ₁ ζ₁ β) ψ ξ₁
      ∧ sysEv k b ω ηs 10 (alphaM k b ω ηs 10) 1 (waveRho k b kp ξ₁ ζ₁ β) ψ ξ₁ ≤ {q(IE['hi'])}) := by
  obtain ⟨-, -, eCh, -, eAp, -, eMv, eEp⟩ := coef{HI} P hk hω hω2 hk₁ ηs
  obtain ⟨-, -, -, -, eAm, -, -, eEm⟩ := coef{LO} P hk hω hω2 hk₁ ηs
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  have hS := sin_encl_half (x := {q(cp + cm)}) (A := {q(cp + cm)}) (B := {q(cp + cm)}) (by norm_num) le_rfl le_rfl
    (by norm_num) (by norm_num [sinL]) (by norm_num [cosL])
  have hu := sin_add_sin_encl (y := {PHI} - ψ) (z := ψ - {PLO}) (h := {q(hh)}) (wA := {q(wA)}) (wB := {q(wB)})
    (by ring) (by norm_num) (by norm_num) (by norm_num) {W1}
    (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num [sinL]) (by norm_num [cosL])
{HT2}
  have s1 : {q(SL)} ≤ Real.sin {q(cp + cm)} := le_trans (by norm_num [sinL, cosL]) hS.1
  have s2 : Real.sin {q(cp + cm)} ≤ {q(SU)} := hS.2.trans (by norm_num [sinU, cosU])
  have u1 : {q(uL)} ≤ Real.sin ({PHI} - ψ) + Real.sin (ψ - {PLO}) := le_trans (by norm_num [sinL, cosL]) hu.1
  have u2 : Real.sin ({PHI} - ψ) + Real.sin (ψ - {PLO}) ≤ {q(uU)} := hu.2.trans (by norm_num [sinU, cosU])
  have v1 : {q(t2L)} ≤ Real.sin (ψ - {PLO}) := le_trans (by norm_num [sinL, cosL]) ht2.1
  have v2 : Real.sin (ψ - {PLO}) ≤ {q(t2U)} := ht2.2.trans (by norm_num [sinU, cosU])
  have eS : {PHI} - {PLO} = {q(cp + cm)} := by ring
  have iA := sysAh_interp (k := k) (b := b) (ηs := ηs) (L := 10) (α := 1) (β' := 0) hω.ne'
    (waveRho k b kp ξ₁ ζ₁ β) ψ {PLO} ({PHI}) ξ₁
  have iE := sysEv_interp (k := k) (b := b) (ηs := ηs) (L := 10) (α := alphaM k b ω ηs 10) (β' := 1) hω.ne'
    (waveRho k b kp ξ₁ ζ₁ β) ψ {PLO} ({PHI}) ξ₁
  rw [eS] at iA iE
  have ht1 : 0 ≤ Real.sin ({PHI} - ψ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  constructor
  · have := {interp_call(IA, 'iA')}
      eCh eAm eAp (by norm_num) s1 s2 u1 u2 v1 v2 ht1 (by norm_num)
      {NN}
    constructor
    · exact le_trans (by norm_num) this.1
    · exact this.2.trans (by norm_num)
  · have := {interp_call(IE, 'iE')}
      eMv eEm eEp (by norm_num) s1 s2 u1 u2 v1 v2 ht1 (by norm_num)
      {NN}
    constructor
    · exact le_trans (by norm_num) this.1
    · exact this.2.trans (by norm_num)

end LatticeFracture.P{tag}
"""
open(f"/root/work/LatticeFracture/LatticeFracture/Analytic/E{tag}{lab}.lean", "w").write(out)

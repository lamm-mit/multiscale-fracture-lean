#!/usr/bin/env python3
"""The harmonic crack ahead of the tip against its continued wave form, for a speed piece:
sharp phase box `chiS`, `devLo` (-epsL p <= H - cutWv on [0, 17/10]), `devUp` (H - cutWv <= epsU p on [0, 7/10]).
  gen_dev.py tag [h]         (h = cell width, default 1/10)
Reads piece<tag>.json; writes Analytic/Dev<tag>.lean and dev<tag>.json."""
import sys, json
from fractions import Fraction as Fr
tag = sys.argv[1]
h = Fr(sys.argv[2]) if len(sys.argv) > 2 else Fr(1, 10)
E = {k: Fr(v) for k, v in json.load(open(f"piece{tag}.json"))["exact"].items() if isinstance(v, str)}
bl, bu, xl, xu, bel, beu, rl, ru, tA, tB, tl, tu = (E[n] for n in ("bl", "bu", "xl", "xu", "bel", "beu", "rhol", "rhou", "tA", "tB", "tl", "tu"))
def q(x):
    x = Fr(x)
    s = f"({abs(x.numerator)} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({abs(x.numerator)} : ℝ)"
    return s if x >= 0 else f"(-{s})"
def up(x, u): return -((-Fr(x)) // u) * u
def dn(x, u): return (Fr(x) // u) * u
U6 = Fr(1, 10**6)
cosU = lambda x: 1 - x**2/2 + x**4/24 - x**6/720 + x**8/40320
cosL = lambda x: 1 - x**2/2 + x**4/24 - x**6/720
sinU = lambda x: x - x**3/6 + x**5/120 - x**7/5040 + x**9/362880
sinL = lambda x: x - x**3/6 + x**5/120 - x**7/5040
N = 64
def expU(y, u=U6):
    t = y / N
    return up((1 / (1 + t + t*t/2))**N, u)
def expL(y, u=U6): return dn((1 - y / N)**N, u)
th = Fr(233, 10000)
chl, chu = tA - th, tB + th
pl = dn(1 / (10 * (1 - bl)), U6); pu = up(1 / (10 * (1 - bu)), U6)
dm = dn(sinL(xl / 2), U6); dM = up(sinU(xu / 2), U6)
gL, gU = Fr(9767, 10000), Fr(10239, 10000)
errU = Fr(1003, 10000) + Fr(2385, 100000) * beu
def lo_cell(xa, xb):
    a0 = chl - xu * xa / 2
    assert a0 >= 0 and xu * xa / 2 <= Fr(157, 100) and xu * xb <= 3
    cM = up(cosU(a0), U6); sM = up(sinU(xu * xa / 2), U6)
    ea = expL(beu * xa); eaU = expU(bel * xa)
    fa = dn(-(gU * beu * (1 - ea) / pl) - gU * errU / pl + (xa - ru * (cM * sM / dm)), U6)
    lo_, hi_ = chl - xu * (xa + xb) / 2, chu - xl * xa
    if lo_ > 0: A, case = dn(lo_, U6), 1
    elif hi_ < 0: A, case = dn(-hi_, U6), 2
    else: A, case = Fr(0), 0
    cU = max(Fr(0), up(cosU(A), U6))
    m = max(Fr(0), up(gU * beu**2 * eaU / pl + ru * (xu / (2 * dm)) * cU - 1, U6))
    return dict(xa=xa, xb=xb, cM=cM, sM=sM, ea=ea, eaU=eaU, fa=fa, A=A, case=case, cU=cU, m=m, eps=-(fa - m * (xb - xa)))
def up_cell(xa, xb):
    a0 = chl - xu * xa / 2; b0 = chu - xl * xa / 2
    assert a0 >= 0 and b0 <= Fr(157, 100)
    cm = dn(cosL(b0), U6); sm = dn(sinL(xl * xa / 2), U6); assert cm >= 0 and sm >= 0
    ea = expL(beu * xa); eaU = expU(bel * xa)
    assert eaU <= 1
    fa = up(gU * errU / pl - gL * bel * (1 - eaU) / pu + (xa - rl * (cm * sm / dM)), U6)
    Bq = up(max(chu - xl * xa, xu * (xa + xb) / 2 - chl, Fr(0)), U6); assert Bq <= 3
    cLo = max(Fr(0), dn(cosL(Bq), U6))
    hh = xb - xa; assert xu * hh / 2 <= 1 and beu * hh <= 1
    m = max(Fr(0), up(1 - rl * cLo * (xl / (2 * dM)) * (1 - (xu * hh / 2)**2 / 4) - gL * bel**2 * ea * (1 - beu * hh) / pu, U6))
    return dict(xa=xa, xb=xb, cm=cm, sm=sm, ea=ea, eaU=eaU, fa=fa, Bq=Bq, cLo=cLo, m=m, eps=fa + m * hh)
nlo = int(Fr(17, 10) / h); nup = int(Fr(7, 10) / h)
assert nlo * h == Fr(17, 10) and nup * h == Fr(7, 10)
LO = [lo_cell(i * h, (i + 1) * h) for i in range(nlo)]
UP = [up_cell(i * h, (i + 1) * h) for i in range(nup)]
epsL = up(max(v["eps"] for v in LO), Fr(1, 10**5)); epsU = up(max(v["eps"] for v in UP), Fr(1, 10**5))
print("chi box", float(chl), float(chu), "p box", float(pl), float(pu))
print("epsL", float(epsL), [round(float(v["eps"]), 4) for v in LO])
print("epsU", float(epsU), [round(float(v["eps"]), 4) for v in UP])
print("m lo", [round(float(v["m"]), 3) for v in LO], "m up", [round(float(v["m"]), 3) for v in UP])
json.dump(dict(epsL=str(epsL), epsU=str(epsU), chl=str(chl), chu=str(chu), pl=str(pl), pu=str(pu)), open(f"dev{tag}.json", "w"))
B_, KP = "(b' * k)", "(1 / 10 * k)"
LP = f"(LpS k {B_} {KP} ξ₁ ζ₁ β)"
H = f"(UcF k {B_} {KP} σ {LP}"
p = f"({KP} / (k - {B_}))"
CHI = f"waveChi k {B_} {KP} ξ₁ ζ₁ β"
WV = f"cutWv k {B_} {KP} ξ₁ ζ₁ β σ"
PB = f"(P : PieceB k {B_} {KP} ξ₁ ζ₁ β {q(bl)} {q(bu)})"
WH = f"(W : WHData k {B_} {KP} ξ₁ ζ₁ σ (0.08 + mobB β) {LP} Lm)"
T4 = "(by norm_num [cosU, cosL, sinU, sinL])"
def lo_lean(i, v):
    inj = ["Or.inl (by norm_num)", "Or.inr (Or.inl (by norm_num))", "Or.inr (Or.inr (by norm_num))"][v["case"]]
    return f"""  have I{i} : ∀ x : ℝ, {q(v['xa'])} ≤ x → x ≤ {q(v['xb'])} →
      -{q(epsL)} * {p} ≤ {H} x).re - {WV} x := fun x h1 h2 =>
    P.S.dev_cell_lo W hπ (x := x) (xa := {q(v['xa'])}) (xb := {q(v['xb'])}) (xl := {q(xl)}) (xu := {q(xu)})
      (χl := {q(chl)}) (χu := {q(chu)}) (ρu := {q(ru)}) (βl := {q(bel)}) (βu := {q(beu)}) (pl := {q(pl)}) (pu := {q(pu)})
      (cM := {q(v['cM'])}) (sM := {q(v['sM'])}) (dm := {q(dm)}) (ea := {q(v['ea'])}) (eaU := {q(v['eaU'])})
      (A := {q(v['A'])}) (cU := {q(v['cU'])}) (m := {q(v['m'])}) (fa := {q(v['fa'])}) (εL := {q(epsL)})
      h1 h2 (by norm_num) (by norm_num) xx.1.le xx.2.le (by norm_num) hχ.1 hχ.2 (by norm_num) r.2
      bt.1.le bt.2.le (by norm_num) hpl hpu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [cosU]) (by norm_num [sinU]) (by norm_num [sinL]) (by norm_num) (by norm_num)
      (exp_ge_of_neg {N} (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (exp_le_of_neg {N} (by norm_num) (y := {q(bel * v['xa'])}) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) ({inj}) (by norm_num [cosU]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)"""
def up_lean(i, v):
    return f"""  have I{i} : ∀ x : ℝ, {q(v['xa'])} ≤ x → x ≤ {q(v['xb'])} →
      {H} x).re - {WV} x ≤ {q(epsU)} * {p} := fun x h1 h2 =>
    P.S.dev_cell_up W hπ (x := x) (xa := {q(v['xa'])}) (xb := {q(v['xb'])}) (xl := {q(xl)}) (xu := {q(xu)})
      (χl := {q(chl)}) (χu := {q(chu)}) (ρl := {q(rl)}) (βl := {q(bel)}) (βu := {q(beu)}) (pl := {q(pl)}) (pu := {q(pu)})
      (cm := {q(v['cm'])}) (sm := {q(v['sm'])}) (dM := {q(dM)}) (ea := {q(v['ea'])}) (eaU := {q(v['eaU'])})
      (Bq := {q(v['Bq'])}) (cLo := {q(v['cLo'])}) (m := {q(v['m'])}) (fa := {q(v['fa'])}) (εU := {q(epsU)})
      h1 h2 (by norm_num) (by norm_num) xx.1.le xx.2.le (by norm_num) hχ.1 hχ.2 r.1 (by norm_num)
      bt.1.le bt.2.le (by norm_num) hpl hpu (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [cosL]) (by norm_num) (by norm_num [sinL]) (by norm_num) (by norm_num [sinU]) (by norm_num)
      (exp_ge_of_neg {N} (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (exp_le_of_neg {N} (by norm_num) (y := {q(bel * v['xa'])}) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cosL]) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)"""
def chain(cells, i, ind):
    sp = " " * ind
    if i == len(cells) - 1:
        return f"{sp}exact I{i} x cs hx2"
    return (f"{sp}rcases le_total x {q(cells[i]['xb'])} with c' | c'\n"
            f"{sp}· exact I{i} x cs c'\n"
            f"{sp}· have cs := c'\n" + chain(cells, i + 1, ind + 2))
pre = f"""  have hk := P.S.kd.hk
  have hkb := P.S.kd.hbk
  have hkp := P.S.kd.hkp
  have xx := xi P
  have bt := beta P
  have r := rho P
  have hχ := chiS P
  have hp : 0 < {p} := div_pos hkp (by linarith)
  have hπ : ξ₁ ≤ Real.pi := by linarith [xx.2, Real.pi_gt_three]
  have hpu : {p} ≤ {q(pu)} := by
    rw [div_le_iff₀ (by linarith)]
    have := P.hb2
    nlinarith
  have hpl : {q(pl)} ≤ {p} := by
    rw [le_div_iff₀ (by linarith)]
    have := P.hb1
    nlinarith
"""
out = f"""/-
# Piece {tag}: the harmonic crack ahead of the tip against its continued wave form
(generated by `sim/gen/gen_dev.py {tag} {h}`)
-/
import LatticeFracture.Analytic.P{tag}
import LatticeFracture.Analytic.DevCell
import LatticeFracture.Analytic.PhaseSharp
import LatticeFracture.Analytic.TrialEnd
import LatticeFracture.WienerHopf.SupSharp

namespace LatticeFracture.P{tag}

open Complex MeasureTheory Set Filter Topology

/-- The phase of the wave with the sharp kernel bound. -/
theorem chiS {{k b kp ξ₁ ζ₁ β : ℝ}} (P : PieceB k b kp ξ₁ ζ₁ β {q(bl)} {q(bu)}) :
    {q(chl)} ≤ waveChi k b kp ξ₁ ζ₁ β ∧ waveChi k b kp ξ₁ ζ₁ β ≤ {q(chu)} := by
  obtain ⟨θ, hθ, hχ⟩ := P.S.waveChi_eq_sharp
  obtain ⟨-, -, -, ha1, ha2⟩ := chi P
  obtain ⟨hθ1, hθ2⟩ := abs_le.mp hθ
  rw [hχ]
  constructor <;> linarith

set_option maxHeartbeats 6400000 in
/-- **The profile ahead of the tip is not below its continued wave form by more than
`{float(epsL)}` drifts**, up to `17/10` spacings ahead. -/
theorem devLo {{k b' ξ₁ ζ₁ β σ : ℝ}} {{Lm : ℂ → ℂ}}
    {PB}
    {WH} :
    ∀ x : ℝ, 0 ≤ x → x ≤ (17 / 10 : ℝ) → -{q(epsL)} * {p} ≤ {H} x).re - {WV} x := by
{pre}{chr(10).join(lo_lean(i, v) for i, v in enumerate(LO))}
  intro x cs hx2
{chain(LO, 0, 2)}

set_option maxHeartbeats 6400000 in
/-- **The profile ahead of the tip is not above its continued wave form by more than
`{float(epsU)}` drifts**, up to `7/10` spacings ahead. -/
theorem devUp {{k b' ξ₁ ζ₁ β σ : ℝ}} {{Lm : ℂ → ℂ}}
    {PB}
    {WH} :
    ∀ x : ℝ, 0 ≤ x → x ≤ (7 / 10 : ℝ) → {H} x).re - {WV} x ≤ {q(epsU)} * {p} := by
{pre}{chr(10).join(up_lean(i, v) for i, v in enumerate(UP))}
  intro x cs hx2
{chain(UP, 0, 2)}

end LatticeFracture.P{tag}
"""
open(f"/root/work/LatticeFracture/LatticeFracture/Analytic/Dev{tag}.lean", "w").write(out)
print("written")

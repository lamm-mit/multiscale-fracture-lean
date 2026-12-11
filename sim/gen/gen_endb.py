#!/usr/bin/env python3
"""Trial position of the below end (bonds right of the window reach ahead of the tip), defined by
the phase psi = pi - c: position range, exponential weights, strains of the harmonic crack on the
bonds right of the window (wave form behind the tip, `harm_bond_ahead` on N short intervals for
bonds reaching ahead).   gen_endb.py tag c [N]
Reads piece<tag>.json; writes Analytic/E<tag>Below.lean and end<tag>Below.json."""
import sys, json
from fractions import Fraction as Fr
tag, c = sys.argv[1], Fr(sys.argv[2])
NI = int(sys.argv[3]) if len(sys.argv) > 3 else 16
E = {k: Fr(v) for k, v in json.load(open(f"piece{tag}.json"))["exact"].items() if isinstance(v, str)}
bl, bu, xl, xu, bel, beu, rl, ru, tA, tB, tu = (E[n] for n in ("bl", "bu", "xl", "xu", "bel", "beu", "rhol", "rhou", "tA", "tB", "tu"))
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
p1, p2 = Fr(3141592, 10**6) - c, Fr(3141593, 10**6) - c
th = Fr(79, 1000)
elo = dn((tA - th - p2) / xl - Fr(1, 2), U4); ehi = up((tB + th - p1) / xu - Fr(1, 2), U4)
assert ehi + 2 <= 0 and elo + 2 >= -1
y35_1, y35_2 = -Fr(7, 2) * (ehi + 1), -Fr(7, 2) * (ehi + 2)
y3_1, y3_2 = -3 * (ehi + 1), -3 * (ehi + 2)
tF, mF = expU(y35_1), expU(y35_2)
X1, X2, e3 = expU(y3_1), expU(y3_2), expU(Fr(3))
Wu = up(X1 * (1 + e3), U9)
hu = up((1 - bl) * (beu / (3 + beu)) / (1 - Fr(158, 1000)) / Fr(2592, 1000), U6)
rr2 = 2 * hu; rr1 = up(hu * (X2 + X1), U9)
# bonds behind the tip: pi/2 - theta in [A, B]
T = -1 - elo
hp1, hp2 = Fr(3141592, 2 * 10**6), Fr(3141593, 2 * 10**6)
A1 = dn(c + xl - hp2, U6); B1 = up(c + xu * T - hp1, U6); B1e = up(c + xu - hp1, U6)
assert A1 >= 0 and B1 <= Fr(157, 100)
cLq = dn(sinL(A1), U6); cUq = up(sinU(B1), U6); c1U = up(sinU(B1e), U6)
wlo = dn(1 - ru * cUq - rr2, U6); whi = up(1 - rl * cLq + rr2, U6)
e1L = dn(1 - ru * c1U - rr1, U6); e1U = up(1 - rl * cLq + rr1, U6)
# bonds reaching ahead of the tip
chl, chu = tA - th, tB + th
u0 = -(ehi + 2)
grid = [u0] + [dn(u0 + (1 - u0) * i / NI, U4) for i in range(1, NI)] + [Fr(1)]
pu = up(1 / (10 * (1 - bu)), U6); e0 = expL(th)
dm = dn(sinL(xl / 2), U6); dM = up(sinU(xu / 2), U6)
ivs = []
for i in range(NI):
    ul, uh = grid[i], grid[i + 1]
    A, B = chl + xl * ul / 2, chu + xu * uh / 2
    assert B <= Fr(157, 100)
    cm = dn(cosL(B), U6); cM = up(cosU(A), U6); sm = dn(sinL(xl * ul / 2), U6); sM = up(sinU(xu * uh / 2), U6)
    el = expL(beu * (1 - ul)); br = bel * el - (Fr(3108, 10000) + Fr(853, 10000) * beu)
    assert br >= 0 and cm >= 0 and sm >= 0
    hl = dn(e0 * br / pu, U6)
    gl = dn(ul - ru * (cM * sM / dm), U6); gu = up(uh - rl * (cm * sm / dM), U6)
    ivs.append(dict(ul=ul, uh=uh, cm=cm, cM=cM, sm=sm, sM=sM, el=el, hl=hl, gl=gl, gu=gu,
                    lo=gl - 2 * hu, hi=tu - hl + gu + 2 * hu))
emn = dn(min([wlo] + [v["lo"] for v in ivs]), U6); emx = up(max([whi] + [v["hi"] for v in ivs]), U6)
json.dump(dict(eta=[float(elo), float(ehi)], tF=float(tF), mF=float(mF), Wu=float(Wu), emn=float(emn), emx=float(emx),
               e1=[float(e1L), float(e1U)],
               exact=dict(elo=str(elo), ehi=str(ehi), tF=str(tF), mF=str(mF), Wu=str(Wu), emn=str(emn), emx=str(emx),
                          e1L=str(e1L), e1U=str(e1U))), open(f"end{tag}Below.json", "w"), indent=1)
print("eta", float(elo), float(ehi), "tF", float(tF), "mF", float(mF), "Wu", float(Wu), "wave", float(wlo), float(whi),
      "emn", float(emn), "emx", float(emx), "e1", float(e1L), float(e1U))
PB = f"PieceB k b kp ξ₁ ζ₁ β {q(bl)} {q(bu)}"
H = "(UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β)"
STR = f"-({H} (s + 1)).re - {H} s).re)"
def ex(name, expr, y, val):
    return f"""  have {name} : Real.exp ({expr}) ≤ {q(val)} :=
    exp_le_of_neg {N} (by norm_num) (y := {q(y)}) (by norm_num) (by linarith) (by norm_num)"""
def interval(i, v):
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
    # s ≤ -grid[i] is known (hypothesis named cs), decide the interval
    sp = " " * ind
    if i == NI - 1:
        return f"{sp}exact I{i} s (by linarith) cs"
    return (f"{sp}rcases le_total s {q(-grid[i + 1])} with c' | c'\n"
            f"{sp}· have cs := c'\n" + chain(i + 1, ind + 2) + "\n"
            f"{sp}· exact I{i} s c' cs")
out = f"""/-
# Piece {tag}, below end: the trial position with phase `π - {c}`
(generated by `sim/gen/gen_endb.py {tag} {c} {NI}`)

The bonds right of the window reach ahead of the tip: their strain is bounded on {NI} short
intervals of the left end by `SupKData.harm_bond_ahead`.
-/
import LatticeFracture.Analytic.P{tag}
import LatticeFracture.Analytic.TrialEnd
import LatticeFracture.Analytic.HarmAhead
import LatticeFracture.Analytic.RestWave

namespace LatticeFracture.P{tag}

open Real

variable {{k b kp ξ₁ ζ₁ β : ℝ}}

set_option maxHeartbeats 3200000 in
theorem endBelow (P : {PB}) {{σ B : ℝ}} {{Lm : ℂ → ℂ}}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {{ηs : ℝ}}
    (hψ : π - {q(c)} = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) :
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
  obtain ⟨θ, hθ, hχ, ha1, ha2⟩ := chi P
  obtain ⟨hθ1, hθ2⟩ := abs_le.mp hθ
  have hχ1 : {q(chl)} ≤ waveChi k b kp ξ₁ ζ₁ β := by rw [hχ]; linarith
  have hχ2 : waveChi k b kp ξ₁ ζ₁ β ≤ {q(chu)} := by rw [hχ]; linarith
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
  have hη := eta_range (elo := {q(elo)}) (ehi := {q(ehi)}) hψ hχ hθ ha1 ha2 x.1 x.2 (by norm_num)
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
  have hcos : ∀ θ', π - {q(c)} - {q(xu)} * {q(T)} ≤ θ' → θ' ≤ π - {q(c)} - {q(xl)} →
      {q(cLq)} ≤ Real.cos θ' ∧ Real.cos θ' ≤ {q(cUq)} := by
    intro θ' h1 h2
    obtain ⟨c1, c2⟩ := cos_half_pi_sub_encl (θ := θ') (A := {q(A1)}) (B := {q(B1)}) (by norm_num)
      (by linarith) (by linarith) (by norm_num)
    constructor
    · refine le_trans ?_ c1; norm_num [sinL]
    · refine c2.trans ?_; norm_num [sinU]
  have he0 : {q(e0)} ≤ Real.exp (-0.079) :=
    exp_ge_of_neg {N} (by norm_num) (by norm_num) (by norm_num)
{chr(10).join(interval(i, v) for i, v in enumerate(ivs))}
  refine ⟨hη, ⟨hT, hM, hW⟩, ?_, ?_, h0⟩
  · intro s h1 h2
    rcases le_total (s + 1) 0 with c | c
    · obtain ⟨a1, a2⟩ := P.S.harm_bond_phase W hπ (T := {q(T)}) x.1.le x.2.le hψ h1 (by linarith [hη.1]) c hcos hrr2
      constructor
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hp.le) a1
        nlinarith [r.1, r.2]
      · refine a2.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
        nlinarith [r.1, r.2]
    · have cs : s ≤ {q(-grid[0])} := by linarith [hη.2]
{chain(0, 6)}
  · intro e1 he1
    have key := abs_le.mp (P.S.harm_e1 W (by linarith [hη.2]) hψ hrr1 he1)
    obtain ⟨c1, c2⟩ := cos_half_pi_sub_encl (θ := π - {q(c)} - ξ₁) (A := {q(A1)}) (B := {q(B1e)}) (by norm_num)
      (by linarith [x.1]) (by linarith [x.2]) (by norm_num)
    have d1 : {q(cLq)} ≤ Real.cos (π - {q(c)} - ξ₁) := by refine le_trans ?_ c1; norm_num [sinL]
    have d2 : Real.cos (π - {q(c)} - ξ₁) ≤ {q(c1U)} := by refine c2.trans ?_; norm_num [sinU]
    have m1 : waveRho k b kp ξ₁ ζ₁ β * Real.cos (π - {q(c)} - ξ₁) ≤ {q(ru)} * {q(c1U)} := by
      nlinarith [r.1, r.2]
    have m2 : {q(rl)} * {q(cLq)} ≤ waveRho k b kp ξ₁ ζ₁ β * Real.cos (π - {q(c)} - ξ₁) := by
      nlinarith [r.1, r.2]
    constructor
    · norm_num at m1 m2 key ⊢; linarith [key.1]
    · norm_num at m1 m2 key ⊢; linarith [key.2]

end LatticeFracture.P{tag}
"""
open(f"/root/work/LatticeFracture/LatticeFracture/Analytic/E{tag}Below.lean", "w").write(out)

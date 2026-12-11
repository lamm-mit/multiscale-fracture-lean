#!/usr/bin/env python3
"""Slope condition and sign pattern behind the root on a phase sub-interval [pi - c1, pi - c2].
  gen_slope.py tag label c1 c2 cp cm xs [NA]
Needs Analytic/D<tag><label>.lean (gen_rootdata.py), RootPass<tag><label>.json, piece<tag>.json.
Writes Analytic/L<tag><label>.lean with `slope<label>`."""
import sys, json, re
from fractions import Fraction as Fr
src = open(__file__.replace("gen_slope.py", "gen_endr.py")).read()
argv = sys.argv
xs = Fr(argv[7]); NA = int(argv[8]) if len(argv) > 8 else 24
sys.argv = argv[:7] + ["16"]
exec(src[:src.index("ivs = []; grid = []")])
RP = {k_: Fr(v) for k_, v in json.load(open(f"RootPass{tag}{lab}.json")).items()}
rL, rU, gU, Fn, dcn = RP["rL"], RP["rU"], RP["gU"], RP["F"], RP["dc"]
ROOT = "/root/work/LatticeFracture/LatticeFracture/Analytic/"
D = open(ROOT + f"D{tag}{lab}.lean").read()
hdr = D[D.index(f"theorem rootData{lab}"):D.index("(hroot : U (ηs + 1) - U ηs = d) :")] + "(hroot : U (ηs + 1) - U ηs = d) :"
hdr = hdr.replace(f"theorem rootData{lab}", f"theorem slope{lab}")
U5 = Fr(1, 10**5)
B_, KP, K1 = "(b' * k)", "(1 / 10 * k)", "(1 / 4 * k)"
LP = f"(LpS k {B_} {KP} ξ₁ ζ₁ β)"
H = f"(UcF k {B_} {KP} σ {LP}"
SF = f"(sfF ηs (affG1 k {K1} U) (affG2 k {K1} d U))"
p = f"({KP} / (k - {B_}))"
RHO = f"waveRho k {B_} {KP} ξ₁ ζ₁ β"; CHI = f"waveChi k {B_} {KP} ξ₁ ζ₁ β"
PSI = f"({CHI} - ξ₁ * (ηs + 1 / 2))"
CT = f"(c + (cTip k {B_} ξ₁ ζ₁ {LP} Lm {SF}).re)"
# numbers
assert ehi + 3 <= 0
y33 = -3 * (ehi + 3); X3 = expU(y33); wu = up(X3 * (1 + e3), U6)
e35 = Fr(302, 10000)
dn_ = up(Fn * (1 + e35) + 2 * dcn + rU * hu * wu, U6)            # delta / d
# bond next to the window: pi - (psi - xi) in [c2 + xl, c1 + xu]
A1_, B1_ = dn(c2 - (PU - PL) + xl, U6), up(c1 + (PU - PL) + xu, U6)
assert 0 <= A1_ and B1_ <= Fr(314, 100) and sinL(A1_ / 2) >= 0
cL1 = dn(-1 + 2 * sinL(A1_ / 2)**2, U6)
e1U = up(1 - min(rl * cL1, ru * cL1), U6)
mn = dn(1 - rU * e1U, U6); assert mn >= 0, float(mn)
Rn = max(Fr(0), up(rU * e1U + dn_ - 1 + gU / 4, U5))
nuL, nuU, snL, cc = Fr(144973, 100000), Fr(72561, 50000), Fr(992603, 1000000), Fr(3369, 10000)
sg = up(nuU * xs / snL, U6); assert sg <= 1
# drop over the first cell
sA = dn(sinL(xl * xs / 2), U6)
A2, B2 = dn(c2 - (PU - PL) + xl * (1 + xs / 2), U6), up(c1 + (PU - PL) + xu * (1 + xs / 2), U6)
assert 0 <= A2 and B2 <= Fr(314, 100) and cosL(B2 / 2) >= 0
sB = dn(2 * sinL(A2 / 2) * cosL(B2 / 2), U6)
c2n = dn(2 * rl * sA * sB, U6)
# drop between wave bonds: theta in [chi + xi, psi - 3/2 xi]
A3, B3 = dn(chl + xl, U6), up(PU - c2 - Fr(3, 2) * xl, U6)
assert 0 <= A3 <= B3 <= Fr(314, 100) and cosL(B3 / 2) >= 0
sC = dn(2 * sinL(A3 / 2) * cosL(B3 / 2), U6)
dw = dn(2 * rl * dm * sC, U6)
# bonds reaching ahead of the tip: s in [-1, eta_s + 3], u = -s in [u0, 1]
u0 = -(ehi + 3)
grid = [u0] + [dn(u0 + (1 - u0) * i / NA, U4) for i in range(1, NA)] + [Fr(1)]
ivs = []
for i in range(NA):
    ul, uh = grid[i], grid[i + 1]
    A, B = chl + xl * ul / 2, chu + xu * uh / 2
    assert B <= Fr(157, 100)
    cm_ = dn(cosL(B), U6); cM = up(cosU(A), U6); sm = dn(sinL(xl * ul / 2), U6); sM = up(sinU(xu * uh / 2), U6)
    el = expL(beu * (1 - ul)); br = bel * el - (Fr(3108, 10000) + Fr(853, 10000) * beu)
    assert br >= 0 and cm_ >= 0 and sm >= 0
    hl = dn(e0 * br / pu, U6)
    gl = dn(ul - ru * (cM * sM / dm), U6); gu = up(uh - rl * (cm_ * sm / dM), U6)
    hi = tu - hl + gu + 2 * hu
    # phase theta = chi + xi (u + 1/2): pi - theta in [Aq, Bq]
    Aq = dn(PL - (chu + xu * (uh + Fr(1, 2))), U6); Bq = up(PU - (chl + xl * (ul + Fr(1, 2))), U6)
    assert 0 <= Aq and Bq <= Fr(314, 100) and sinL(Aq / 2) >= 0
    cU = up(-1 + 2 * sinU(Bq / 2)**2, U6)
    lo = 1 - max(rl * cU, ru * cU)
    ivs.append(dict(ul=ul, uh=uh, cm=cm_, cM=cM, sm=sm, sM=sM, el=el, hl=hl, gl=gl, gu=gu, hi=hi, Aq=Aq, Bq=Bq, cU=cU, lo=lo))
da = dn(min(v["lo"] - v["hi"] for v in ivs), U6)
chk = dict(c1=2 * ((1 - sg) * mn - (1 + sg) * dn_) - Rn * cc, c2=2 * (rL * c2n - 2 * dn_) - Rn * cc,
           cw=rL * dw - 2 * dn_ - 2 * rU * hu, ca=rL * da - 2 * dn_)
print("delta", float(dn_), "e1U", float(e1U), "m", float(mn), "R", float(Rn), "sigma", float(sg), "c2n", float(c2n),
      "dw", float(dw), "da", float(da), "margins", {k_: round(float(v), 5) for k_, v in chk.items()})
assert all(v >= 0 for v in chk.values()) and da >= 0 and dw >= 0 and c2n >= 0
N = 64
def interval(i, v):
    pm = up(max(rl * v["cU"], ru * v["cU"]), U6)
    assert v["hi"] + da <= 1 - pm
    return f"""  have I{i} : ∀ s : ℝ, {q(-v['uh'])} ≤ s → s ≤ {q(-v['ul'])} →
      -({H} (s + 1)).re - {H} s).re) + {q(da)} * {p}
        ≤ {p} * (1 - {RHO} * Real.cos ({CHI} - ξ₁ * (s - 1 + 1 / 2))) := fun s h1 h2 =>
    P.S.ahead_cell W hπ (s := s) (ul := {q(v['ul'])}) (uh := {q(v['uh'])})
      (xl := {q(xl)}) (xu := {q(xu)}) (χl := {q(chl)}) (χu := {q(chu)}) (ρl := {q(rl)}) (ρu := {q(ru)})
      (βl := {q(bel)}) (βu := {q(beu)}) (cm := {q(v['cm'])}) (cM := {q(v['cM'])}) (sm := {q(v['sm'])}) (sM := {q(v['sM'])})
      (dm := {q(dm)}) (dM := {q(dM)}) (el := {q(v['el'])}) (e0 := {q(e0)}) (pu := {q(pu)}) (hl := {q(v['hl'])})
      (tu := {q(tu)}) (hr := {q(hu)}) (gl := {q(v['gl'])}) (gu := {q(v['gu'])})
      (Aq := {q(v['Aq'])}) (Bq := {q(v['Bq'])}) (cU := {q(v['cU'])}) (pm := {q(pm)}) (da := {q(da)})
      h1 h2 (by norm_num) (by norm_num) x.1.le x.2.le (by norm_num) (by norm_num)
      hχ1 hχ2 (by norm_num) r.1 r.2 (by norm_num) bt.1.le bt.2.le (by norm_num) (by norm_num)
      (by norm_num [cosL]) (by norm_num) (by norm_num [cosU]) (by norm_num [sinL]) (by norm_num)
      (by norm_num [sinU]) (by norm_num [sinL]) (by norm_num) (by norm_num [sinU])
      (exp_ge_of_neg {N} (by norm_num) (by norm_num) (by norm_num)) (by norm_num) he0 (by norm_num) hpu
      (by norm_num) (by norm_num) (by norm_num) ht.2 hh (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sinL]) (by norm_num [sinU])
      (by norm_num) (by norm_num) (by norm_num)"""
def chain(i, ind):
    sp = " " * ind
    if i == NA - 1:
        return f"{sp}exact I{i} s (by linarith) cs"
    return (f"{sp}rcases le_total s {q(-grid[i + 1])} with c' | c'\n"
            f"{sp}· have cs := c'\n" + chain(i + 1, ind + 2) + "\n"
            f"{sp}· exact I{i} s c' cs")
e1line = (f"have m2 : {q(ru)} * {q(cL1)} ≤ {RHO} * {q(cL1)} := mul_le_mul_of_nonpos_right r.2 (by norm_num)" if cL1 < 0 else
          f"have m2 : {q(rl)} * {q(cL1)} ≤ {RHO} * {q(cL1)} := mul_le_mul_of_nonneg_right r.1 (by norm_num)")
out = f"""/-
# Piece {tag}, root with phase in `[π - {c1}, π - {c2}]`: slope condition and sign pattern behind the root
(generated by `sim/gen/gen_slope.py {tag} {lab} {c1} {c2} {cp} {cm} {xs} {NA}`)
-/
import LatticeFracture.Analytic.D{tag}{lab}
import LatticeFracture.Analytic.RootWave
import LatticeFracture.Fracture.AffMonotone

namespace LatticeFracture.P{tag}

open Complex MeasureTheory Set Filter Topology

set_option maxHeartbeats 6400000 in
/-- **Bonds whose right end is ahead of the tip** are stretched less than the wave form of the bond one
spacing behind, with a margin. -/
theorem ahead{lab} {{k b' ξ₁ ζ₁ β σ : ℝ}} {{Lm : ℂ → ℂ}}
    (P : PieceB k {B_} {KP} ξ₁ ζ₁ β {q(bl)} {q(bu)})
    (W : WHData k {B_} {KP} ξ₁ ζ₁ σ (0.08 + mobB β) {LP} Lm) :
    ∀ s : ℝ, -1 ≤ s → s ≤ {q(-grid[0])} →
      -({H} (s + 1)).re - {H} s).re) + {q(da)} * {p}
        ≤ {p} * (1 - {RHO} * Real.cos ({CHI} - ξ₁ * (s - 1 + 1 / 2))) := by
  have hk := P.S.kd.hk
  have hkb := P.S.kd.hbk
  have hkp := P.S.kd.hkp
  have x := xi P
  have bt := beta P
  have r := rho P
  obtain ⟨θ, hθ, hχ, ha1, ha2⟩ := chi P
  obtain ⟨hθ1, hθ2⟩ := abs_le.mp hθ
  have hχ1 : {q(chl)} ≤ {CHI} := by rw [hχ]; linarith
  have hχ2 : {CHI} ≤ {q(chu)} := by rw [hχ]; linarith
  have hp : 0 < {p} := div_pos hkp (by linarith)
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  have hπ : ξ₁ ≤ Real.pi := by linarith [x.2]
  have hρ0 := P.S.waveRho_nonneg hπ
  have h0 : 0 ≤ {H} 0).re :=
    (abs_nonneg _).trans (W.re_UcF_ahead_le P.S.hβ (fun x => (P.S.Up_re' x).1)
      (fun x => (P.S.Up_re' x).2) le_rfl)
  have ht := tip P W h0
  have hpu : {p} ≤ {q(pu)} := by
    rw [div_le_iff₀ (by linarith)]
    have := P.S.hN
    have := P.hb2
    nlinarith
  have hh : harmR k {KP} β ≤ {q(hu)} * {p} := by
    have := (harmR_div_le hk hkp hkb P.S.hβ P.hb1 bt.2.le).trans
      (by norm_num : (1 - {q(bl)}) * ({q(beu)} / (3 + {q(beu)})) / (1 - 0.158) / 2.592 ≤ {q(hu)})
    exact (div_le_iff₀ hp).mp this
  have he0 : {q(e0)} ≤ Real.exp (-0.079) :=
    exp_ge_of_neg {N} (by norm_num) (by norm_num) (by norm_num)
{chr(10).join(interval(i, v) for i, v in enumerate(ivs))}
  intro s hs1 cs
{chain(0, 2)}

set_option maxHeartbeats 6400000 in
/-- **Slope condition and sign pattern at a root** whose phase lies in the sub-interval: the strain
slope condition holds, every bond behind the root is stretched beyond `d`, the window bonds are not. -/
{hdr}
    ηs ≤ -3 ∧ (∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0)
    ∧ (∀ η, η ≤ ηs → d ≤ U (η + 1) - U η) ∧ ∀ η, ηs ≤ η → η ≤ ηs + 1 → U (η + 1) - U η ≤ d := by
  have hk := P.S.kd.hk
  have hkb := P.S.kd.hbk
  have hkp := P.S.kd.hkp
  have hb1 := P.hb1
  have hν2 : {B_} * ν ^ 2 = 2 * k := by linarith
  have hn := nu P hν hν2
  have hνπ : ν ≤ Real.pi / 2 := by linarith [hn.2.1, Real.pi_gt_d2]
  have x := xi P
  have bt := beta P
  have r := rho P
  obtain ⟨θ, hθ, hχ, ha1, ha2⟩ := chi P
  obtain ⟨hθ1, hθ2⟩ := abs_le.mp hθ
  have hχ1 : {q(chl)} ≤ {CHI} := by rw [hχ]; linarith
  have hχ2 : {CHI} ≤ {q(chu)} := by rw [hχ]; linarith
  have hp : 0 < {p} := div_pos hkp (by linarith)
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  have hπ : ξ₁ ≤ Real.pi := by linarith [x.2]
  have hρ0 := P.S.waveRho_nonneg hπ
  have hkd : 0 < k * d := mul_pos hk hd
  obtain ⟨hη, -, -, -, h0⟩ := end{lab} P W (ψ := {PSI}) rfl hψ1 hψ2
  have ht := tip P W h0
  have hpu : {p} ≤ {q(pu)} := by
    rw [div_le_iff₀ (by linarith)]
    have := P.S.hN
    have := P.hb2
    nlinarith
  have hh : harmR k {KP} β ≤ {q(hu)} * {p} := by
    have := (harmR_div_le hk hkp hkb P.S.hβ P.hb1 bt.2.le).trans
      (by norm_num : (1 - {q(bl)}) * ({q(beu)} / (3 + {q(beu)})) / (1 - 0.158) / 2.592 ≤ {q(hu)})
    exact (div_le_iff₀ hp).mp this
  have he0 : {q(e0)} ≤ Real.exp (-0.079) :=
    exp_ge_of_neg {N} (by norm_num) (by norm_num) (by norm_num)
  have h33 : Real.exp (3 * (ηs + 3)) ≤ {q(X3)} :=
    exp_le_of_neg {N} (by norm_num) (y := {q(y33)}) (by norm_num) (by linarith) (by norm_num)
  have he3 : Real.exp (-3) ≤ {q(e3)} :=
    exp_le_of_neg {N} (by norm_num) (y := (3 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hwu : Real.exp (3 * (ηs + 3)) * (1 + Real.exp (-3)) ≤ {q(wu)} := by
    have h0 := (Real.exp_pos (-3)).le
    have h1 := (Real.exp_pos (3 * (ηs + 3))).le
    have := mul_le_mul h33 (by linarith : 1 + Real.exp (-3) ≤ 1 + {q(e3)}) (by linarith) (by norm_num)
    exact this.trans (by norm_num)
  obtain ⟨a1, a2, -, a4, -, -, a7⟩ := rootData{lab} P W hσβ h hd hω0 hω hν hνb hS hdec hψ1 hψ2 hroot
  have hδ : {q(Fn)} * d * (1 + Real.exp (-(7 / 2))) + 2 * ({q(dcn)} * d) + {q(rU)} * d * ({q(hu)} * {q(wu)})
      ≤ {q(dn_)} * d := by
    have e := exp_neg_seven_half_le
    have q1 := mul_le_mul_of_nonneg_left e (mul_nonneg (by norm_num) hd.le : (0 : ℝ) ≤ {q(Fn)} * d)
    linarith
  have hph1 : 0 ≤ {PSI} - 2 * ξ₁ := by linarith [x.2]
  have hph2 : {PSI} - ξ₁ ≤ Real.pi := by linarith [x.1]
  have he1 : 1 - {RHO} * Real.cos ({PSI} - ξ₁) ≤ {q(e1U)} := by
    obtain ⟨c1', -⟩ := cos_pi_sub_wide (θ := {PSI} - ξ₁) (A := {q(A1_)}) (B := {q(B1_)}) (by norm_num)
      (by linarith [x.1]) (by linarith [x.2]) (by norm_num) (by norm_num [sinL])
    have cl : {q(cL1)} ≤ Real.cos ({PSI} - ξ₁) := le_trans (by norm_num [sinL]) c1'
    have m1 := mul_le_mul_of_nonneg_left cl hρ0
    {e1line}
    linarith
  have hm : {q(rU)} * d * {q(e1U)} ≤ d - {q(mn)} * d := by linarith
  have hR : k * ({q(rU)} * d * {q(e1U)} + {q(dn_)} * d - d) + {K1} * ({q(gU)} * d) ≤ {q(Rn)} * (k * d) := by
    linarith
  have hσ : Real.sin (ν * {q(xs)}) ≤ {q(sg)} * Real.sin ν := by
    have s1 := Real.sin_le (show 0 ≤ ν * {q(xs)} by positivity)
    linarith [hn.2.1, hn.2.2.2.2.1]
  have hc2n : {q(c2n)} ≤ 2 * {RHO} * Real.sin (ξ₁ * {q(xs)} / 2) * Real.sin ({PSI} - ξ₁ - ξ₁ * {q(xs)} / 2) := by
    obtain ⟨-, -, s3, -⟩ := trig_encl (x := ξ₁ * {q(xs)} / 2) (A := {q(xl * xs / 2)}) (B := {q(xu * xs / 2)})
      (by norm_num) (by linarith [x.1]) (by linarith [x.2]) (by norm_num)
    obtain ⟨z1, -⟩ := sin_encl_half (x := Real.pi - ({PSI} - ξ₁ - ξ₁ * {q(xs)} / 2)) (A := {q(A2)}) (B := {q(B2)})
      (by norm_num) (by linarith [x.1]) (by linarith [x.2]) (by norm_num) (by norm_num [sinL]) (by norm_num [cosL])
    rw [Real.sin_pi_sub] at z1
    have s3' : {q(sA)} ≤ Real.sin (ξ₁ * {q(xs)} / 2) := le_trans (by norm_num [sinL]) s3
    have z1' : {q(sB)} ≤ Real.sin ({PSI} - ξ₁ - ξ₁ * {q(xs)} / 2) := le_trans (by norm_num [sinL, cosL]) z1
    have q1 : {q(rl)} * {q(sA)} ≤ {RHO} * Real.sin (ξ₁ * {q(xs)} / 2) := mul_le_mul r.1 s3' (by norm_num) hρ0
    have q2 : {q(rl)} * {q(sA)} * {q(sB)} ≤ {RHO} * Real.sin (ξ₁ * {q(xs)} / 2) * Real.sin ({PSI} - ξ₁ - ξ₁ * {q(xs)} / 2) :=
      mul_le_mul q1 z1' (by norm_num) (mul_nonneg hρ0 (le_trans (by norm_num) s3'))
    linarith
  have hdw : ∀ θ, {CHI} + ξ₁ ≤ θ → θ ≤ {PSI} - 3 / 2 * ξ₁ → {q(dw)} ≤ 2 * {RHO} * Real.sin (ξ₁ / 2) * Real.sin θ := by
    intro θ' h1 h2
    obtain ⟨-, -, s3, -⟩ := trig_encl (x := ξ₁ / 2) (A := {q(xl / 2)}) (B := {q(xu / 2)})
      (by norm_num) (by linarith [x.1]) (by linarith [x.2]) (by norm_num)
    obtain ⟨z1, -⟩ := sin_encl_half (x := θ') (A := {q(A3)}) (B := {q(B3)})
      (by norm_num) (by linarith [x.1]) (by linarith [x.1]) (by norm_num) (by norm_num [sinL]) (by norm_num [cosL])
    have s3' : {q(dm)} ≤ Real.sin (ξ₁ / 2) := le_trans (by norm_num [sinL]) s3
    have z1' : {q(sC)} ≤ Real.sin θ' := le_trans (by norm_num [sinL, cosL]) z1
    have q1 : {q(rl)} * {q(dm)} ≤ {RHO} * Real.sin (ξ₁ / 2) := mul_le_mul r.1 s3' (by norm_num) hρ0
    have q2 : {q(rl)} * {q(dm)} * {q(sC)} ≤ {RHO} * Real.sin (ξ₁ / 2) * Real.sin θ' :=
      mul_le_mul q1 z1' (by norm_num) (mul_nonneg hρ0 (le_trans (by norm_num) s3'))
    linarith
  have hah : ∀ s, -1 ≤ s → s ≤ ηs + 3 →
      -({H} (s + 1)).re - {H} s).re) + {q(da)} * {p}
        ≤ {p} * (1 - {RHO} * Real.cos ({CHI} - ξ₁ * (s - 1 + 1 / 2))) :=
    fun s hs1 hs2 => ahead{lab} P W s hs1 (by linarith [hη.2])
  have hpw := P.S.root_slope W hπ h (by linarith [hη.2]) hk (by linarith) hν hνπ hνb hn.2.2.2.2.2.2 hroot
    (cT := {CT}) (F := {q(Fn)} * d) (dc := {q(dcn)} * d) (g := {q(gU)} * d) (rL := {q(rL)} * d) (rU := {q(rU)} * d)
    (hr := {q(hu)}) (wu := {q(wu)}) (δ := {q(dn_)} * d) (e1U := {q(e1U)}) (m := {q(mn)} * d) (R := {q(Rn)} * (k * d))
    (xs := {q(xs)}) (σs := {q(sg)}) (c2n := {q(c2n)}) (dw := {q(dw)}) (da := {q(da)})
    rfl rfl rfl rfl rfl a7 a4 a1 a2 (mul_nonneg (by norm_num) hd.le) hh hwu (mul_nonneg (by norm_num) hd.le) hδ
    hph1 hph2 he1 (by norm_num) hm (mul_nonneg (by norm_num) hd.le) hR (mul_nonneg (by norm_num) hkd.le)
    (by norm_num) (by norm_num) hσ (by norm_num) hc2n (by norm_num) hdw (by norm_num) (by norm_num) hah
    (by linarith) (by linarith) (by linarith) (by linarith)
  have pat := h.pattern_of_root (by linarith) (by linarith) (by linarith) (by linarith [hη.2]) hroot hpw
  exact ⟨by linarith [hη.2], hpw, pat.1, pat.2⟩

end LatticeFracture.P{tag}
"""
open(ROOT + f"L{tag}{lab}.lean", "w").write(out)

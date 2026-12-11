#!/usr/bin/env python3
"""Upper bounds of the rest coefficients sysSm, sysSmu (cubic (1,0)) and sysAm, sysAmu (matched
cubic) on a speed piece.   gen_rest.py tag ref om0
Reads piece<tag>.json, green<tag>.json and the reference file; writes Analytic/R<tag>.lean and
rest<tag>.json."""
import sys, json, re
from fractions import Fraction as Fr

tag, ref, om0 = sys.argv[1], sys.argv[2], Fr(sys.argv[3])
pj = json.load(open(f"piece{tag}.json"))["exact"]
E = {k: Fr(v) for k, v in pj.items() if isinstance(v, str)}
oc = [Fr(v) for v in pj["oc"]]
gj = json.load(open(f"green{tag}.json"))
a0 = Fr(gj["a0"])
GI = {n: [Fr(x) for x in gj[n]] for n in ("greenE_a", "greenU_a", "greenE_b", "greenU_b")}
ROOT = "/root/work/LatticeFracture/LatticeFracture/Analytic/"
src = open(ROOT + ref + ".lean").read()
RAW = {}
def refval(name, which=0):
    m = re.search(r"theorem " + name + r"\b(.*?):= by", src, re.S)
    hits = re.findall(r"- \((-?\d+)(?: / (\d+))? : ℝ\)\| ≤ \((\d+) / (\d+) : ℝ\)", m.group(1))
    c, cd, r, rd = hits[which]
    RAW[name] = (f"({c} / {cd} : ℝ)" if cd else f"({c} : ℝ)", f"({r} / {rd} : ℝ)")
    return Fr(int(c), int(cd or 1)), Fr(int(r), int(rd))
def q(x):
    x = Fr(x)
    return f"({x.numerator} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({x.numerator} : ℝ)"
U = Fr(1, 10**9)
def rnd(c): return Fr(round(c / U)) * U
def up(x, u=U): return -((-x) // u) * u
lines = []; vals = {}
def have(name, expr, c, r, proof):
    lines.append(f"  have {name} : |{expr} - {q(c)}| ≤ {q(r)} := {proof}")
    vals[name] = (c, r, expr); return name
def between(name, expr, lo, hi, plo, phi):
    return have(name, expr, (lo + hi)/2, (hi - lo)/2, f"enc_of_between {plo} {phi} (by norm_num) (by norm_num)")
def near(name, expr, h0, hd, d):
    c, r0, _ = vals[h0]
    return have(name, expr, c, up(r0 + d), f"enc_near {h0} {hd} (by norm_num)")
def add(name, x, y, expr=None):
    (cx, rx, ex), (cy, ry, ey) = vals[x], vals[y]
    c = rnd(cx + cy); r = up(rx + ry + abs(cx + cy - c))
    return have(name, expr or f"({ex}) + ({ey})", c, r, f"enc_add {x} {y} (by norm_num)")
def sub(name, x, y, expr=None):
    (cx, rx, ex), (cy, ry, ey) = vals[x], vals[y]
    c = rnd(cx - cy); r = up(rx + ry + abs(cx - cy - c))
    return have(name, expr or f"({ex}) - ({ey})", c, r, f"enc_sub {x} {y} (by norm_num)")
def mul(name, x, y, expr=None):
    (cx, rx, ex), (cy, ry, ey) = vals[x], vals[y]
    c = rnd(cx * cy); r = up(abs(cx)*ry + abs(cy)*rx + rx*ry + abs(cx*cy - c))
    return have(name, expr or f"({ex}) * ({ey})", c, r, f"enc_mul {x} {y} (by norm_num)")
def smul(name, qq, x):
    cx, rx, ex = vals[x]
    c = rnd(qq * cx); r = up(abs(qq)*rx + abs(qq*cx - c))
    return have(name, f"{q(qq)} * ({ex})", c, r, f"enc_smul {x} (by norm_num)")
def inv(name, x):
    cx, rx, ex = vals[x]; assert rx < cx
    c = rnd(1 / cx); r = up(rx / (cx * (cx - rx)) + abs(1/cx - c))
    return have(name, f"1 / ({ex})", c, r, f"enc_inv {x} (by norm_num) (by norm_num)")
def rewrite(name, newexpr, old, how="ring"):
    c, r, ex = vals[old]
    lines.append(f"  have {name} : |{newexpr} - {q(c)}| ≤ {q(r)} := by\n    have e : {newexpr} = {ex} := by {how}\n    rw [e]; exact {old}")
    vals[name] = (c, r, newexpr); return name
def hi(n): return vals[n][0] + vals[n][1]
def lo(n): return vals[n][0] - vals[n][1]
def absb(n): return abs(vals[n][0]) + vals[n][1]

O0 = q(om0)
Va = "winV k b ω ηs 10 1 0 (ηs + 1)"; Vb = "winV k b ω ηs 10 0 1 (ηs + 1)"
V1a = "winV1 k b ω ηs 10 1 0 (ηs + 1)"; V1b = "winV1 k b ω ηs 10 0 1 (ηs + 1)"
Mva = "sMv k b ω ηs 10 1 0"; Mvb = "sMv k b ω ηs 10 0 1"
A = "sysA k b ω ηs 10 1 0"; aM = "alphaM k b ω ηs 10"
D2 = max(abs(om0**2 - E["oA"]**2), abs(om0**2 - E["oB"]**2))
oA, oB = E["oA"], E["oB"]
between("eb", "b / k * 1", E["bl"], E["bu"], "hbk1", "hbk2")
between("ebk", "b / k", E["bl"], E["bu"], "hbk1'", "hbk2'")
between("eo", "ω", oA, oB, "ho.1", "ho.2.1")
between("ec", "cos ω", oc[0], oc[1], "ho.2.2.1", "ho.2.2.2.1")
between("es", "sin ω", oc[2], oc[3], "ho.2.2.2.2.1", "ho.2.2.2.2.2")
for nm, lem, expr, hd, d in [("eVa", "compV_a", Va, "ta.1", D2/4), ("eVb", "compV_b", Vb, "tb.1", D2/4),
                             ("eMa", "mass_a", Mva, "ta.2.1", D2/12), ("eMb", "mass_b", Mvb, "tb.2.1", D2/12),
                             ("eV1a", "compV1_a", V1a, "t1a", D2/2*(1 + oB**2/2)),
                             ("eV1b", "compV1_b", V1b, "t1b", D2/2*(1 + oB**2/2))]:
    c, r = refval(lem); vals["r" + nm[1:]] = (c, r, ""); near(nm, expr, "r" + nm[1:], hd, d)
sub("eN", "eb", "eVa", f"b / k * 1 - {Va}")
inv("eI", "eN")
mul("eos", "eo", "es")
mul("eA0", "eos", "eI")
vals["eA"] = (vals["eA0"][0], vals["eA0"][1], A)
lines.append(f"  have eA : |{A} - {q(vals['eA'][0])}| ≤ {q(vals['eA'][1])} := by rw [sysA_eq hk.ne']; exact eA0")
mul("eal0", "eVb", "eI")
vals["eal"] = (vals["eal0"][0], vals["eal0"][1], aM)
lines.append(f"  have eal : |{aM} - {q(vals['eal'][0])}| ≤ {q(vals['eal'][1])} := by rw [alphaM_eq hk.ne']; exact eal0")
mul("eaM", "eal", "eMa")
add("eMv0", "eaM", "eMb", f"{aM} * {Mva} + {Mvb}")
Mv = f"sMv k b ω ηs 10 ({aM}) 1"
vals["eMv"] = (vals["eMv0"][0], vals["eMv0"][1], Mv)
lines.append(f"  have eMv : |{Mv} - {q(vals['eMv'][0])}| ≤ {q(vals['eMv'][1])} := by\n    rw [sMv_lin hω.ne', one_mul]; exact eMv0")
# sysGamN for (1,0)
vals["one"] = (Fr(1), Fr(0), "(1 : ℝ)")
lines.append("  have one : |(1 : ℝ) - (1 : ℝ)| ≤ (0 : ℝ) := by norm_num")
sub("e1c", "one", "ec", "(1 : ℝ) - cos ω")
mul("et1", "eo", "e1c", "ω * ((1 : ℝ) - cos ω)")
smul("ex0", Fr(-1, 5), "ebk")
rewrite("ex", "b / k * (0 - 2 * 1 / 10)", "ex0")
sub("eD", "eV1a", "ex", f"{V1a} - b / k * (0 - 2 * 1 / 10)")
mul("eDs", "eD", "es", f"({V1a} - b / k * (0 - 2 * 1 / 10)) * sin ω")
mul("eDsI", "eDs", "eI", f"({V1a} - b / k * (0 - 2 * 1 / 10)) * sin ω * (1 / (b / k * 1 - {Va}))")
sub("eGN0", "et1", "eDsI", f"ω * ((1 : ℝ) - cos ω) - ({V1a} - b / k * (0 - 2 * 1 / 10)) * sin ω * (1 / (b / k * 1 - {Va}))")
GN = "sysGamN k b ω ηs 10 1 0"
vals["eGN"] = (vals["eGN0"][0], vals["eGN0"][1], GN)
lines.append(f"  have eGN : |{GN} - {q(vals['eGN'][0])}| ≤ {q(vals['eGN'][1])} := by unfold sysGamN; exact eGN0")
# sysGamM for the matched cubic
smul("ey0", Fr(1, 5), "eal")
sub("ey1", "one", "ey0")
rewrite("ey", f"(1 - 2 * {aM} / 10)", "ey1")
mul("eby", "ebk", "ey", f"b / k * (1 - 2 * {aM} / 10)")
mul("eaV1", "eal", "eV1a")
add("eV1m0", "eaV1", "eV1b", f"{aM} * {V1a} + {V1b}")
V1m = f"winV1 k b ω ηs 10 ({aM}) 1 (ηs + 1)"
vals["eV1m"] = (vals["eV1m0"][0], vals["eV1m0"][1], V1m)
lines.append(f"  have eV1m : |{V1m} - {q(vals['eV1m'][0])}| ≤ {q(vals['eV1m'][1])} := by\n    rw [winV1_lin, one_mul]; exact eV1m0")
sub("eGM", "eby", "eV1m", f"b / k * (1 - 2 * {aM} / 10) - {V1m}")

U6 = Fr(1, 10**6)
Gu = up(absb("eGN"), U6); Au = up(hi("eA"), U6); su = oc[3]; iu = up(hi("eI"), U6)
We = Fr(159, 10000); Wsu = up(oB * Fr(706, 10000), U6)
def gk(n):  # Green bound per unit k
    I = GI[n]; return (1 - E["bl"]) * I[0] + I[1] + I[2] + I[3] + I[4] / 10
gEa = up(gk("greenE_a"), U6); gUa = up(gk("greenU_a"), U6)
ra = up(vals["eal"][1] + abs(vals["eal"][0] - a0), U6)
gEb = up(gk("greenE_b") + ra * gEa, U6); gUb = up(gk("greenU_b") + ra * gUa, U6)
Mau = up(hi("eMa"), U6); Msu = up((1 - oc[0]) / oA, U6)
SM = up(Gu/oA + Au*We + su*iu*gEa/oA + oB*Wsu, U6)
SMU = up(Gu/oA + Au*Mau + su*iu*gUa/oA + oB*Msu, U6)
GMu = up(absb("eGM"), U6); alu = up(hi("eal"), U6); Mvu = up(hi("eMv"), U6)
Wem = up((alu + 1) * We, U6)
AM = up(Wem + E["bu"] * (GMu + gEb), U6)
AMU = up(Mvu + E["bu"] * (GMu + gUb), U6)
res = dict(sm=float(SM), smu=float(SMU), am=float(AM), amu=float(AMU), Mv=float(vals["eMv"][0]),
           gamN=[float(vals["eGN"][0]), float(vals["eGN"][1])], gamM=[float(vals["eGM"][0]), float(vals["eGM"][1])],
           gEa=float(gEa), gUa=float(gUa), gEb=float(gEb), gUb=float(gUb),
           exact=dict(sm=str(SM), smu=str(SMU), am=str(AM), amu=str(AMU)))
json.dump(res, open(f"rest{tag}.json", "w"), indent=1)
print(json.dumps({k: v for k, v in res.items() if k != "exact"}))

body = "\n".join(lines)
def green_div(name, lem, sname, al, gnum):
    I = GI[lem]
    return f"""  have {name} : {sname} k kp b ηs 10 {al} / k ≤ {q(gnum)} := by
    rw [div_le_iff₀ hk]
    have h := G{tag}.{lem} hkb hk.le hkp0 ηs
    linarith [P.hb1, hkp]"""
def green_m(name, sname, lemb, hga, gb_num, ga_num, wt, wtc, wt0):
    return f"""  have {name} : {sname} k kp b ηs 10 ({aM}) 1 / k ≤ {q(gb_num)} := by
    rw [div_le_iff₀ hk]
    have hs := greenW_cub_subadd (k := k) (kp := kp) (b := b) (p := ηs + 1) (q := ηs + 1 + 10)
      (L := 10) (α := {aM}) (α₀ := {q(a0)}) (β := 1) (wt := {wt}) hkb hk.le hkp0 (by linarith)
      {wtc} {wt0}
    have hb' := G{tag}.{lemb} hkb hk.le hkp0 ηs
    have ha : {sname} k kp b ηs 10 1 0 ≤ {q(ga_num)} * k := by
      have := {hga}; rwa [div_le_iff₀ hk] at this
    have h1 := mul_le_mul_of_nonneg_left ha (abs_nonneg ({aM} - {q(a0)}))
    have h2 : |{aM} - {q(a0)}| * ({q(ga_num)} * k) ≤ {q(ra)} * ({q(ga_num)} * k) :=
      mul_le_mul_of_nonneg_right hra (by positivity)
    unfold {sname} at ha h1 hb' ⊢
    linarith [P.hb1, hkp]"""
out = f"""/-
# Piece {tag}: upper bounds of the rest coefficients of the bound system
(generated by `sim/gen/gen_rest.py {' '.join(sys.argv[1:])}`)
-/
import LatticeFracture.Analytic.P{tag}
import LatticeFracture.Analytic.{ref}
import LatticeFracture.Analytic.Green{tag}
import LatticeFracture.Analytic.RestCoef
import LatticeFracture.Analytic.Enclose

namespace LatticeFracture.P{tag}

open Set Real

variable {{k b kp ξ₁ ζ₁ β : ℝ}}

set_option maxHeartbeats 1600000 in
theorem rest (P : PieceB k b kp ξ₁ ζ₁ β {q(E['bl'])} {q(E['bu'])}) (hk : 0 < k)
    {{ω : ℝ}} (hω : 0 < ω) (hω2 : b * ω ^ 2 = k) (hkp : kp = k / 10) (ηs : ℝ) :
    sysSm k kp b ω ηs 10 1 0 ≤ {q(SM)} ∧ sysSmu k kp b ω ηs 10 1 0 ≤ {q(SMU)} ∧
    sysAm k kp b ω ηs 10 ({aM}) 1 ≤ {q(AM)} ∧
    sysAmu k kp b ω ηs 10 ({aM}) 1 ≤ {q(AMU)} := by
  have ho := omega P hω hω2
  have hωπ : ω ≤ π := by linarith [ho.2.1, Real.pi_gt_three]
  have hωb : ω ^ 2 * b = k := by linarith
  have hb0 : 0 < b := P.S.kd.hb
  have hkb : b ≤ k := by have := P.hb2; nlinarith
  have hkp0 : 0 ≤ kp := by rw [hkp]; positivity
  obtain ⟨b₀, hωb₀⟩ : ∃ b₀ : ℝ, {O0} ^ 2 * b₀ = k := ⟨k / {O0} ^ 2, by field_simp⟩
  have hbk1' : {q(E['bl'])} ≤ b / k := by rw [le_div_iff₀ hk]; exact P.hb1
  have hbk2' : b / k ≤ {q(E['bu'])} := by rw [div_le_iff₀ hk]; exact P.hb2
  have hbk1 : {q(E['bl'])} ≤ b / k * 1 := by rw [mul_one]; exact hbk1'
  have hbk2 : b / k * 1 ≤ {q(E['bu'])} := by rw [mul_one]; exact hbk2'
  have hD2 : |{O0} ^ 2 - ω ^ 2| ≤ {q(D2)} := by
    have h1 : {q(oA)} ^ 2 ≤ ω ^ 2 := pow_le_pow_left₀ (by norm_num) ho.1 2
    have h2 : ω ^ 2 ≤ {q(oB)} ^ 2 := pow_le_pow_left₀ hω.le ho.2.1 2
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  have hEx : |(0 : ℝ) - 0| ≤ (0 : ℝ) := by norm_num
  have ta := basis_transfer' (ηs := ηs) (L := 10) (α := 1) (β' := 0) hk.ne' hω hωπ
    (by norm_num : (0 : ℝ) < {O0}) (by linarith [Real.pi_gt_three]) hωb hωb₀ (by norm_num)
    (by norm_num) 0 hD2 hEx
  have tb := basis_transfer' (ηs := ηs) (L := 10) (α := 0) (β' := 1) hk.ne' hω hωπ
    (by norm_num : (0 : ℝ) < {O0}) (by linarith [Real.pi_gt_three]) hωb hωb₀ (by norm_num)
    (by norm_num) 0 hD2 hEx
  have t1a := winV1_transfer' (ηs := ηs) (L := 10) (α := 1) (β' := 0) hk.ne' hω hωπ
    (by norm_num : (0 : ℝ) < {O0}) (by linarith [Real.pi_gt_three]) hωb hωb₀ (by norm_num)
    (by norm_num) hD2 ho.2.1
  have t1b := winV1_transfer' (ηs := ηs) (L := 10) (α := 0) (β' := 1) hk.ne' hω hωπ
    (by norm_num : (0 : ℝ) < {O0}) (by linarith [Real.pi_gt_three]) hωb hωb₀ (by norm_num)
    (by norm_num) hD2 ho.2.1
  have rVa : |winV k b₀ {O0} ηs 10 1 0 (ηs + 1) - {RAW['compV_a'][0]}| ≤ {RAW['compV_a'][1]} :=
    {ref}.compV_a (a := ηs) hk.ne' hωb₀
  have rVb : |winV k b₀ {O0} ηs 10 0 1 (ηs + 1) - {RAW['compV_b'][0]}| ≤ {RAW['compV_b'][1]} :=
    {ref}.compV_b (a := ηs) hk.ne' hωb₀
  have rMa : |sMv k b₀ {O0} ηs 10 1 0 - {RAW['mass_a'][0]}| ≤ {RAW['mass_a'][1]} :=
    {ref}.mass_a (a := ηs) hk.ne' hωb₀
  have rMb : |sMv k b₀ {O0} ηs 10 0 1 - {RAW['mass_b'][0]}| ≤ {RAW['mass_b'][1]} :=
    {ref}.mass_b (a := ηs) hk.ne' hωb₀
  have rV1a : |winV1 k b₀ {O0} ηs 10 1 0 (ηs + 1) - {RAW['compV1_a'][0]}| ≤ {RAW['compV1_a'][1]} :=
    {ref}.compV1_a (a := ηs) hk.ne' hωb₀
  have rV1b : |winV1 k b₀ {O0} ηs 10 0 1 (ηs + 1) - {RAW['compV1_b'][0]}| ≤ {RAW['compV1_b'][1]} :=
    {ref}.compV1_b (a := ηs) hk.ne' hωb₀
{body}
  have hN : 0 < sysN k b ω ηs 10 1 0 := by
    have h0 : 0 < b / k * 1 - {Va} := enc_pos eN (by norm_num)
    rw [← sysN_div hk.ne'] at h0
    exact (div_pos_iff_of_pos_right hk).mp h0
  have hI : 1 / (sysN k b ω ηs 10 1 0 / k) ≤ {q(iu)} := by
    rw [sysN_div hk.ne']; exact (enc_hi eI).trans (by norm_num)
  have hA0 : 0 ≤ {A} := le_trans (by norm_num) (enc_lo eA)
  have hAu : {A} ≤ {q(Au)} := (enc_hi eA).trans (by norm_num)
  have hs0 : 0 ≤ sin ω := le_trans (by norm_num) ho.2.2.2.2.1
  have hGu : |{GN}| ≤ {q(Gu)} := abs_le_of_enc eGN (by norm_num)
  have hWa : sWvE k b ω ηs 10 1 0 ≤ {q(We)} :=
    (sWvE_le hk.ne' hω hωπ hωb (by norm_num)).trans (by norm_num)
  have hWs : sWsE ω ηs ≤ {q(Wsu)} := (sWsE_le hω.le ηs).trans (by linarith [ho.2.1])
  have hMs : sMs ω ηs ≤ {q(Msu)} :=
    (sMs_le (ol := {q(oA)}) (cl := {q(oc[0])}) (by norm_num) ho.1 ho.2.2.1 (by norm_num) ηs).trans
      (by norm_num)
{green_div('hgEa', 'greenE_a', 'sGRE', '1 0', gEa)}
{green_div('hgUa', 'greenU_a', 'sGR1', '1 0', gUa)}
  have hal0 : 0 ≤ {aM} := le_trans (by norm_num) (enc_lo eal)
  have hra : |{aM} - {q(a0)}| ≤ {q(ra)} := enc_recentre eal (by norm_num)
{green_m('hgEb', 'sGRE', 'greenE_b', 'hgEa', gEb, gEa, '(expW ηs)', 'expW_continuous', '(fun s => (exp_pos _).le)')}
{green_m('hgUb', 'sGR1', 'greenU_b', 'hgUa', gUb, gUa, '(fun _ => 1)', 'continuous_const', '(fun _ => zero_le_one)')}
  have hGM : |sysGamM k b ω ηs 10 ({aM}) 1| ≤ k * {q(GMu)} := by
    rw [sysGamM_abs hk]
    exact mul_le_mul_of_nonneg_left (abs_le_of_enc eGM (by norm_num)) hk.le
  have hWm : sWvE k b ω ηs 10 ({aM}) 1 ≤ {q(Wem)} := by
    refine (sWvE_le hk.ne' hω hωπ hωb (by norm_num)).trans ?_
    rw [abs_of_nonneg hal0]
    have := enc_hi eal
    norm_num at this ⊢
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sysSm
    rw [sysGam_div hk hb0 hω hN]
    exact (cross_rest_le (ol := {q(oA)}) (ou := {q(oB)}) (by norm_num) ho.1 ho.2.1 hGu hA0 hAu hWa
      (by norm_num) hs0 ho.2.2.2.2.2 hN hk hI hgEa (by norm_num) hWs (by norm_num)).trans
      (by norm_num)
  · unfold sysSmu
    rw [sysGam_div hk hb0 hω hN]
    exact (cross_rest_le (ol := {q(oA)}) (ou := {q(oB)}) (by norm_num) ho.1 ho.2.1 hGu hA0 hAu
      ((enc_hi eMa).trans (by norm_num : _ ≤ {q(Mau)}))
      (by norm_num) hs0 ho.2.2.2.2.2 hN hk hI hgUa (by norm_num) hMs (by norm_num)).trans
      (by norm_num)
  · unfold sysAm
    exact (mult_rest_le hk hb0.le hbk2' hWm hGM hgEb (by norm_num)).trans (by norm_num)
  · unfold sysAmu
    exact (mult_rest_le hk hb0.le hbk2' ((enc_hi eMv).trans (by norm_num : _ ≤ {q(Mvu)})) hGM hgUb
      (by norm_num)).trans (by norm_num)

end LatticeFracture.P{tag}
"""
open(ROOT + f"R{tag}.lean", "w").write(out)

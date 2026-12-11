#!/usr/bin/env python3
"""Coefficient enclosures at one trial end of a speed piece.
gen_coef.py tag end ref om0 xi0 sgn delta
  tag: piece tag (reads piece<tag>.json), end: name suffix (e.g. Above), ref: reference file
  (e.g. Ref975), om0, xi0: reference frequency and wave number of that file (rationals),
  trial phase psi = pi + sgn*delta (sgn = p or m, delta rational), suffix of the wave lemmas.
Writes LatticeFracture/Analytic/C<tag><end>.lean and coef<tag><end>.json.  Centre-radius
arithmetic in exact rationals; every step is one lemma of Analytic/Enclose."""
import sys, json, re
from fractions import Fraction as Fr

tag, end, ref, om0, xi0, sgn, delta = sys.argv[1:8]
om0, xi0, delta = Fr(om0), Fr(xi0), Fr(delta)
pj = json.load(open(f"piece{tag}.json"))["exact"]
E = {k: Fr(v) for k, v in pj.items() if isinstance(v, str)}
oc = [Fr(v) for v in pj["oc"]]
ROOT = "/root/work/LatticeFracture/LatticeFracture/Analytic/"
src = open(ROOT + ref + ".lean").read()

def refval(name, which=0):
    m = re.search(r"theorem " + name + r"\b(.*?):= by", src, re.S)
    hits = re.findall(r"- \((-?\d+)(?: / (\d+))? : ℝ\)\| ≤ \((\d+) / (\d+) : ℝ\)", m.group(1))
    c, cd, r, rd = hits[which]
    RAW[name] = (f"({c} / {cd} : ℝ)" if cd else f"({c} : ℝ)", f"({r} / {rd} : ℝ)")
    return Fr(int(c), int(cd or 1)), Fr(int(r), int(rd))

RAW = {}
def q(x):
    x = Fr(x)
    return f"({x.numerator} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({x.numerator} : ℝ)"

U = Fr(1, 10**9)
def rnd(c): return Fr(round(c / U)) * U
def up(x): return -((-x) // U) * U

lines = []
vals = {}
def have(name, expr, c, r, proof):
    lines.append(f"  have {name} : |{expr} - {q(c)}| ≤ {q(r)} := {proof}")
    vals[name] = (c, r, expr)
    return name

def between(name, expr, lo, hi, plo, phi):
    c = (lo + hi) / 2; r = (hi - lo) / 2
    return have(name, expr, c, r, f"enc_of_between {plo} {phi} (by norm_num) (by norm_num)")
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
def smul(name, qq, x, expr=None):
    cx, rx, ex = vals[x]
    c = rnd(qq * cx); r = up(abs(qq)*rx + abs(qq*cx - c))
    return have(name, expr or f"{q(qq)} * ({ex})", c, r, f"enc_smul {x} (by norm_num)")
def inv(name, x, expr=None):
    cx, rx, ex = vals[x]
    assert rx < cx
    c = rnd(1 / cx); r = up(rx / (cx * (cx - rx)) + abs(1/cx - c))
    return have(name, expr or f"1 / ({ex})", c, r, f"enc_inv {x} (by norm_num) (by norm_num)")
def P(e): return f"({e})"

O0, X0 = q(om0), q(xi0)
psi = f"(π + {q(delta)})" if sgn == "p" else f"(π - {q(delta)})"
Va = "winV k b ω ηs 10 1 0 (ηs + 1)"; Vb = "winV k b ω ηs 10 0 1 (ηs + 1)"
Mva = "sMv k b ω ηs 10 1 0"; Mvb = "sMv k b ω ηs 10 0 1"
Cva = f"sCv k b ω ηs 10 1 0 {psi} ξ₁"; Cvb = f"sCv k b ω ηs 10 0 1 {psi} ξ₁"
Cs = f"sCs ω ηs {psi} ξ₁"
A = "sysA k b ω ηs 10 1 0"; Ch = "sysCh k b ω ηs 10 1 0"
rho = "waveRho k b kp ξ₁ ζ₁ β"

D2 = max(abs(om0**2 - E["oA"]**2), abs(om0**2 - E["oB"]**2))
Dw = max(abs(om0 - E["oA"]), abs(om0 - E["oB"]))
Ex = max(abs(xi0 - E["xl"]), abs(E["xu"] - xi0))

# primitive enclosures
between("eb", "b / k * 1", E["bl"], E["bu"], "hbk1", "hbk2")
between("eo", "ω", E["oA"], E["oB"], "ho.1", "ho.2.1")
between("ec", "cos ω", oc[0], oc[1], "ho.2.2.1", "ho.2.2.2.1")
between("es", "sin ω", oc[2], oc[3], "ho.2.2.2.2.1", "ho.2.2.2.2.2")
between("er", rho, E["rhol"], E["rhou"], "(rho P).1", "(rho P).2")
# reference values and transfer
c, r = refval("compV_a"); vals["rVa"] = (c, r, ""); near("eVa", Va, "rVa", "ta.1", D2/4)
c, r = refval("compV_b"); vals["rVb"] = (c, r, ""); near("eVb", Vb, "rVb", "tb.1", D2/4)
c, r = refval("mass_a"); vals["rMa"] = (c, r, ""); near("eMa", Mva, "rMa", "ta.2.1", D2/12)
c, r = refval("mass_b"); vals["rMb"] = (c, r, ""); near("eMb", Mvb, "rMb", "tb.2.1", D2/12)
c, r = refval("wave_a_" + sgn); vals["rCa"] = (c, r, ""); near("eCa", Cva, "rCa", "ta.2.2", D2/12 + Ex/24)
c, r = refval("wave_b_" + sgn); vals["rCb"] = (c, r, ""); near("eCb", Cvb, "rCb", "tb.2.2", D2/12 + Ex/24)
c, r = refval("wave_s_" + sgn); vals["rCs"] = (c, r, ""); near("eCs", Cs, "rCs", "ts", Dw/2 + Ex*om0/6)
trig = {"p": "trig_dp", "m": "trig_dm"}[sgn]
cc, rc = refval(trig, 0)
vals["ecp"] = (-cc, rc, f"cos {psi}")
# assembly
sub("eN", "eb", "eVa", f"b / k * 1 - {Va}")
inv("eI", "eN")
mul("eos", "eo", "es")
mul("eA0", "eos", "eI")
vals["eA"] = (vals["eA0"][0], vals["eA0"][1], A)
lines.append(f"  have eA : |{A} - {q(vals['eA'][0])}| ≤ {q(vals['eA'][1])} := by rw [sysA_eq hk.ne']; exact eA0")
mul("eAM", "eA", "eMa")
sub("eCh0", "ec", "eAM")
vals["eCh"] = (vals["eCh0"][0], vals["eCh0"][1], Ch)
lines.append(f"  have eCh : |{Ch} - {q(vals['eCh'][0])}| ≤ {q(vals['eCh'][1])} := by rw [sysCh_eq hω.ne']; exact eCh0")
vals["one"] = (Fr(1), Fr(0), "(1 : ℝ)")
lines.append("  have one : |(1 : ℝ) - (1 : ℝ)| ≤ (0 : ℝ) := by norm_num")
sub("e1c", "one", "ec", "(1 : ℝ) - cos ω")
add("eG0", "eAM", "e1c", f"{A} * {Mva} + ((1 : ℝ) - cos ω)")
smul("eG1", Fr(1, 4), "eG0", f"(1 / 4 : ℝ) * ({A} * {Mva} + ((1 : ℝ) - cos ω))")
Gm = "sysGm k b ω ηs 10 1 0 k₁"
vals["eGm"] = (vals["eG1"][0], vals["eG1"][1], Gm)
lines.append(f"  have eGm : |{Gm} - {q(vals['eGm'][0])}| ≤ {q(vals['eGm'][1])} := by\n    rw [sysGm_eq hω.ne', hk14]; exact eG1")
mul("eAC", "eA", "eCa")
mul("eoC", "eo", "eCs")
sub("eQ1", "ecp", "eAC")
sub("eQ", "eQ1", "eoC", f"cos {psi} - {A} * {Cva} - ω * {Cs}")
mul("erQ", "er", "eQ", f"{rho} * (cos {psi} - {A} * {Cva} - ω * {Cs})")
sub("eAh0", "eCh", "erQ", f"{Ch} - {rho} * (cos {psi} - {A} * {Cva} - ω * {Cs})")
Ah = f"sysAh k b ω ηs 10 1 0 ({rho}) {psi} ξ₁"
vals["eAh"] = (vals["eAh0"][0], vals["eAh0"][1], Ah)
lines.append(f"  have eAh : |{Ah} - {q(vals['eAh'][0])}| ≤ {q(vals['eAh'][1])} := by\n    rw [sysAh_eq hω.ne']; exact eAh0")
mul("eal0", "eVb", "eI")
aM = "alphaM k b ω ηs 10"
vals["eal"] = (vals["eal0"][0], vals["eal0"][1], aM)
lines.append(f"  have eal : |{aM} - {q(vals['eal'][0])}| ≤ {q(vals['eal'][1])} := by rw [alphaM_eq hk.ne']; exact eal0")
mul("eaM", "eal", "eMa")
add("eMv0", "eaM", "eMb", f"{aM} * {Mva} + {Mvb}")
Mv = f"sMv k b ω ηs 10 ({aM}) 1"
vals["eMv"] = (vals["eMv0"][0], vals["eMv0"][1], Mv)
lines.append(f"  have eMv : |{Mv} - {q(vals['eMv'][0])}| ≤ {q(vals['eMv'][1])} := by\n    rw [sMv_lin hω.ne', one_mul]; exact eMv0")
mul("eaC", "eal", "eCa")
add("eCv0", "eaC", "eCb", f"{aM} * {Cva} + {Cvb}")
Cv = f"sCv k b ω ηs 10 ({aM}) 1 {psi} ξ₁"
vals["eCv"] = (vals["eCv0"][0], vals["eCv0"][1], Cv)
lines.append(f"  have eCv : |{Cv} - {q(vals['eCv'][0])}| ≤ {q(vals['eCv'][1])} := by\n    rw [sCv_lin hω.ne', one_mul]; exact eCv0")
mul("erC", "er", "eCv")
sub("eEv0", "eMv", "erC")
Ev = f"sysEv k b ω ηs 10 ({aM}) 1 ({rho}) {psi} ξ₁"
vals["eEv"] = (vals["eEv0"][0], vals["eEv0"][1], Ev)

outs = ["eA", "eCh", "eGm", "eAh", "eal", "eMv", "eEv"]
res = {n: [float(vals[n][0]), float(vals[n][1])] for n in outs + ["eN", "eQ", "eCv", "eCs", "eCa"]}
res["exact"] = {n: [str(vals[n][0]), str(vals[n][1])] for n in outs}
json.dump(res, open(f"coef{tag}{end}.json", "w"), indent=1)
print(json.dumps({k: v for k, v in res.items() if k != "exact"}))

concl = " ∧\n    ".join(f"|{vals[n][2]} - {q(vals[n][0])}| ≤ {q(vals[n][1])}" for n in outs)
cpsi = ("rw [add_comm, cos_add_pi]" if sgn == "p" else "rw [cos_pi_sub]")
body = "\n".join(lines)
out = f"""/-
# Piece {tag}, trial end `{end}`: enclosures of the coefficients of the bound system
(generated by `sim/gen/gen_coef.py {' '.join(sys.argv[1:])}`)

Trial phase `ψ = {psi}`; reference values from `Analytic/{ref}` (`ω₀ = {om0}`, `ξ₀ = {xi0}`),
transferred to the true parameters of the piece.
-/
import LatticeFracture.Analytic.P{tag}
import LatticeFracture.Analytic.{ref}
import LatticeFracture.Analytic.CoefTransfer
import LatticeFracture.Analytic.Enclose

namespace LatticeFracture.P{tag}

open Set Real

variable {{k b kp ξ₁ ζ₁ β : ℝ}}

set_option maxHeartbeats 1600000 in
theorem coef{end} (P : PieceB k b kp ξ₁ ζ₁ β {q(E['bl'])} {q(E['bu'])}) (hk : 0 < k)
    {{ω k₁ : ℝ}} (hω : 0 < ω) (hω2 : b * ω ^ 2 = k) (hk₁ : k₁ = k / 4) (ηs : ℝ) :
    0 < sysN k b ω ηs 10 1 0 ∧
    {concl} := by
  have ho := omega P hω hω2
  have hωπ : ω ≤ π := by linarith [ho.2.1, Real.pi_gt_three]
  have hωb : ω ^ 2 * b = k := by linarith
  have hk14 : k₁ / k = 1 / 4 := by rw [hk₁]; field_simp
  obtain ⟨b₀, hωb₀⟩ : ∃ b₀ : ℝ, {O0} ^ 2 * b₀ = k := ⟨k / {O0} ^ 2, by field_simp⟩
  have hbk1 : {q(E['bl'])} ≤ b / k * 1 := by rw [mul_one, le_div_iff₀ hk]; exact P.hb1
  have hbk2 : b / k * 1 ≤ {q(E['bu'])} := by rw [mul_one, div_le_iff₀ hk]; exact P.hb2
  have hD2 : |{O0} ^ 2 - ω ^ 2| ≤ {q(D2)} := by
    have h1 : {q(E['oA'])} ^ 2 ≤ ω ^ 2 := pow_le_pow_left₀ (by norm_num) ho.1 2
    have h2 : ω ^ 2 ≤ {q(E['oB'])} ^ 2 := pow_le_pow_left₀ hω.le ho.2.1 2
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  have hDw : |ω - {O0}| ≤ {q(Dw)} := by
    rw [abs_le]; constructor <;> linarith [ho.1, ho.2.1]
  have hEx : |ξ₁ - {X0}| ≤ {q(Ex)} := by
    rw [abs_le]; constructor <;> linarith [(xi P).1, (xi P).2]
  have ta := basis_transfer' (ηs := ηs) (L := 10) (α := 1) (β' := 0) hk.ne' hω hωπ
    (by norm_num : (0 : ℝ) < {O0}) (by linarith [Real.pi_gt_three]) hωb hωb₀ (by norm_num)
    (by norm_num) {psi} hD2 hEx
  have tb := basis_transfer' (ηs := ηs) (L := 10) (α := 0) (β' := 1) hk.ne' hω hωπ
    (by norm_num : (0 : ℝ) < {O0}) (by linarith [Real.pi_gt_three]) hωb hωb₀ (by norm_num)
    (by norm_num) {psi} hD2 hEx
  have ts := sCs_transfer' (ω₀ := {O0}) (by norm_num) ηs {psi} hDw hEx
  have rVa : |winV k b₀ {O0} ηs 10 1 0 (ηs + 1) - {RAW['compV_a'][0]}| ≤ {RAW['compV_a'][1]} :=
    {ref}.compV_a (a := ηs) hk.ne' hωb₀
  have rVb : |winV k b₀ {O0} ηs 10 0 1 (ηs + 1) - {RAW['compV_b'][0]}| ≤ {RAW['compV_b'][1]} :=
    {ref}.compV_b (a := ηs) hk.ne' hωb₀
  have rMa : |sMv k b₀ {O0} ηs 10 1 0 - {RAW['mass_a'][0]}| ≤ {RAW['mass_a'][1]} :=
    {ref}.mass_a (a := ηs) hk.ne' hωb₀
  have rMb : |sMv k b₀ {O0} ηs 10 0 1 - {RAW['mass_b'][0]}| ≤ {RAW['mass_b'][1]} :=
    {ref}.mass_b (a := ηs) hk.ne' hωb₀
  have rCa : |sCv k b₀ {O0} ηs 10 1 0 {psi} {X0} - {RAW['wave_a_'+sgn][0]}| ≤ {RAW['wave_a_'+sgn][1]} :=
    {ref}.wave_a_{sgn} (a := ηs) hk.ne' hωb₀
  have rCb : |sCv k b₀ {O0} ηs 10 0 1 {psi} {X0} - {RAW['wave_b_'+sgn][0]}| ≤ {RAW['wave_b_'+sgn][1]} :=
    {ref}.wave_b_{sgn} (a := ηs) hk.ne' hωb₀
  have rCs : |sCs {O0} ηs {psi} {X0} - {RAW['wave_s_'+sgn][0]}| ≤ {RAW['wave_s_'+sgn][1]} :=
    {ref}.wave_s_{sgn} ηs
  have ecp : |cos {psi} - {q(vals['ecp'][0])}| ≤ {q(vals['ecp'][1])} := by
    have h := {ref}.{trig}.1
    {cpsi}
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
{body}
  have hN : 0 < sysN k b ω ηs 10 1 0 := by
    have h0 : 0 < b / k * 1 - {Va} := enc_pos eN (by norm_num)
    rw [← sysN_div hk.ne'] at h0
    exact (div_pos_iff_of_pos_right hk).mp h0
  refine ⟨hN, eA, eCh, eGm, eAh, eal, eMv, ?_⟩
  unfold sysEv
  exact eEv0

end LatticeFracture.P{tag}
"""
open(ROOT + f"C{tag}{end}.lean", "w").write(out)

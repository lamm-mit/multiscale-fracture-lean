#!/usr/bin/env python3
"""Bounds of the Green weights sGRE (exponential rest weight) and sGR1 (constant weight) for the
cubics (1, 0) and (a0, 1), L = 10.   gen_green.py tag a0 [c2E c1E c2U c1U]
Writes LatticeFracture/Analytic/Green<tag>.lean and green<tag>.json.  Every pointwise bound is a
cubic in y = s - (ηs + 1) with rational coefficients computed here."""
import sys, json
from fractions import Fraction as Fr

tag = sys.argv[1]; a0 = Fr(sys.argv[2])
cs = [Fr(x) for x in sys.argv[3:7]] if len(sys.argv) > 6 else [Fr(11, 20), Fr(2, 5), Fr(2, 5), Fr(1, 5)]
L = Fr(10); g = Fr(21, 100); lam = Fr(7, 2)
U7 = Fr(1, 10**7)
def up(x): return -((-x) // U7) * U7
def q(x):
    x = Fr(x)
    return f"({x.numerator} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({x.numerator} : ℝ)"
# polynomials in y as coefficient lists
def padd(a, b):
    n = max(len(a), len(b)); a = a + [Fr(0)]*(n-len(a)); b = b + [Fr(0)]*(n-len(b))
    return [x + y for x, y in zip(a, b)]
def pmul(a, b):
    r = [Fr(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def pscale(a, c): return [x*c for x in a]
def c4(p):
    p = p + [Fr(0)]*(4-len(p)); assert len(p) == 4 or all(x == 0 for x in p[4:]); return p[:4]
def int_one(p, a, b):
    F = lambda y: sum(c*y**(i+1)/(i+1) for i, c in enumerate(p))
    return F(b) - F(a)
def exp_P0(p): return p[0]/lam + p[1]/lam**2 + 2*p[2]/lam**3 + 6*p[3]/lam**4
def exp_P1(p, h):
    return ((p[0] + p[1]*h + p[2]*h**2 + p[3]*h**3)/lam + (p[1] + 2*p[2]*h + 3*p[3]*h**2)/lam**2
            + (2*p[2] + 6*p[3]*h)/lam**3 + 6*p[3]/lam**4)
EL = Fr(10000, 331172)
Y = "(s - (ηs + 1))"
def polystr(p): return f"{q(p[0])} + {q(p[1])} * {Y} + {q(p[2])} * {Y} ^ 2 + {q(p[3])} * {Y} ^ 3"
def cargs(p): return " ".join(q(c) for c in p)

def green(name, al, be, wt, c2, c1):
    """returns Lean text and the five bounds"""
    A, B = q(al), q(be)
    psi2 = f"cubT2 10 {A} {B} (ηs + 1)"
    e0 = 2*al/L**2 - 4*be/L; e1 = 6*be/L**2
    if be == 0: c1 = abs(e0)
    if be == 0: c2 = al
    # T1 polynomial
    lin = [e0, e1]
    p1 = c4(pscale(padd(pmul(lin, lin), [c1*c1]), 1/(2*c1)))
    # T2 polynomial: u = 1 - y ; (1 + g u) * ((al - be u)^2 + c2^2)/(2 c2)
    u = [Fr(1), Fr(-1)]
    x = padd([al], pscale(u, -be))
    p2 = c4(pmul(padd([Fr(1)], pscale(u, g)), pscale(padd(pmul(x, x), [c2*c2]), 1/(2*c2))))
    # psi(y+1), psi(y-1), psi(y)
    def psi(shift):
        z = [Fr(shift), Fr(1)]
        w = padd([Fr(1)], pscale(z, -1/L))
        return c4(pmul(pmul(w, w), padd([al], pscale(z, be))))
    p3, p4, p5 = psi(1), psi(-1), psi(0)
    M = (al + 11*be)/100
    pt1 = f"""(by
      intro s h1 h2
      have e : {psi2} s = {q(e0)} + {q(e1)} * {Y} := by unfold cubT2; ring
      rw [e]
      refine (abs_le_amgm _ (by norm_num : (0 : ℝ) < {q(c1)})).trans (le_of_eq ?_)
      ring)"""
    pt2 = f"""(by
      intro s h1 h2
      have e : cubT 10 {A} {B} (ηs + 1) (s - 1)
          = (1 + (1 - {Y}) / 10) ^ 2 * ({A} - {B} * (1 - {Y})) := by unfold cubT; ring
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hu0 : 0 ≤ 1 - {Y} := by linarith
      have hu1 : 1 - {Y} ≤ 1 := by linarith
      have a1 : (1 + (1 - {Y}) / 10) ^ 2 ≤ 1 + 21 / 100 * (1 - {Y}) := by nlinarith
      have a2 := abs_le_amgm ({A} - {B} * (1 - {Y})) (by norm_num : (0 : ℝ) < {q(c2)})
      refine (mul_le_mul a1 a2 (abs_nonneg _) (by linarith)).trans (le_of_eq ?_)
      ring)"""
    def ptex(sh):
        return f"""(by
      intro s h1 h2
      have h0 : 0 ≤ cubT 10 {A} {B} (ηs + 1) (s{sh}) := by
        unfold cubT; exact mul_nonneg (sq_nonneg _) (by linarith)
      rw [abs_of_nonneg h0]
      refine le_of_eq ?_
      unfold cubT; ring)"""
    def ptfar(sh):
        z = f"(s{sh} - (ηs + 1))"
        return f"""(by
      intro s h1 h2
      have h0 : 0 ≤ cubT 10 {A} {B} (ηs + 1) (s{sh}) := by
        unfold cubT; exact mul_nonneg (sq_nonneg _) (by linarith)
      rw [abs_of_nonneg h0]
      unfold cubT
      have a1 : (1 - {z} / 10) ^ 2 ≤ 1 / 100 := by nlinarith
      have a2 : {A} + {B} * {z} ≤ {q(al + 11*be)} := by linarith
      have a3 : 0 ≤ {A} + {B} * {z} := by linarith
      exact (mul_le_mul a1 a2 a3 (by norm_num)).trans (by norm_num))"""
    fm = f"(fun s => cubT 10 {A} {B} (ηs + 1) (s - 1))"
    fp = f"(fun s => cubT 10 {A} {B} (ηs + 1) (s + 1))"
    cm = "(cubT_continuous.comp (by fun_prop))"
    if wt == "E":
        assert exp_P1(p1, L) >= 0 and exp_P1(p5, L) >= 0 and exp_P1(p2, 1) >= 0
        I1 = up(exp_P0(p1)); I5 = up(exp_P0(p5)); I2 = up(exp_P0(p2) - EL*exp_P1(p2, 1))
        I3 = I4 = up(M/10**13)
        steps = [
            f"refine (int_abs_exp_long_le (f := {psi2}) cubT2_continuous ηs (h := 10) (by norm_num)\n      {cargs(p1)}\n      {pt1} (by norm_num)).trans (by norm_num)",
            f"refine (int_abs_exp_unit_le (f := {fm}) {cm} ηs\n      {cargs(p2)}\n      {pt2} (by norm_num)).trans (by norm_num)",
            f"refine (int_abs_far_le (f := {fp}) {cm} (ηs := ηs) (M := {q(M)}) (by ring) (by linarith)\n      {ptfar(' + 1')}).trans (by norm_num)",
            f"refine (int_abs_far_le (f := {fm}) {cm} (ηs := ηs) (M := {q(M)}) (by ring) (by linarith)\n      {ptfar(' - 1')}).trans (by norm_num)",
            f"refine (int_abs_exp_long_le (f := cubT 10 {A} {B} (ηs + 1)) cubT_continuous ηs (h := 10) (by norm_num)\n      {cargs(p5)}\n      {ptex('')} (by norm_num)).trans (by norm_num)",
        ]
        sname = "sGRE"
    else:
        I1 = up(int_one(p1, 0, L)); I2 = up(int_one(p2, 0, 1)); I3 = up(int_one(p3, L-1, L))
        I4 = up(int_one(p4, L, L+1)); I5 = up(int_one(p5, 0, L))
        def one(f, cont, p, pt):
            return (f"refine (int_abs_one_le (f := {f}) {cont} (by linarith) (ηs + 1)\n      {cargs(p)}\n      {pt}).trans (by ring_nf; first | done | norm_num)")
        steps = [one(psi2, "cubT2_continuous", p1, pt1), one(fm, cm, p2, pt2), one(fp, cm, p3, ptex(' + 1')),
                 one(fm, cm, p4, ptex(' - 1')), one(f"(cubT 10 {A} {B} (ηs + 1))", "cubT_continuous", p5, ptex(''))]
        sname = "sGR1"
    Is = [I1, I2, I3, I4, I5]
    body = "\n".join("  · " + st for st in steps)
    txt = f"""set_option maxHeartbeats 800000 in
theorem {name} {{k kp b : ℝ}} (hkb : b ≤ k) (hk : 0 ≤ k) (hkp : 0 ≤ kp) (ηs : ℝ) :
    {sname} k kp b ηs 10 {A} {B}
      ≤ (k - b) * {q(I1)} + k * {q(I2)} + k * {q(I3)} + k * {q(I4)} + kp * {q(I5)} := by
  unfold {sname}
  refine greenW_le_of hkb hk hkp ?_ ?_ ?_ ?_ ?_
{body}
"""
    return txt, Is

parts = []; res = {}
for name, al, be, wt, c2, c1 in [("greenE_a", Fr(1), Fr(0), "E", None, None), ("greenU_a", Fr(1), Fr(0), "U", None, None),
                                 ("greenE_b", a0, Fr(1), "E", cs[0], cs[1]), ("greenU_b", a0, Fr(1), "U", cs[2], cs[3])]:
    t, Is = green(name, al, be, wt, c2, c1)
    parts.append(t); res[name] = [str(x) for x in Is]
    print(name, [float(x) for x in Is], "k=1,b=.95,kp=.1:", float(Fr(5, 100)*Is[0] + Is[1] + Is[2] + Is[3] + Is[4]/10))
res["a0"] = str(a0)
json.dump(res, open(f"green{tag}.json", "w"), indent=1)
out = f"""/-
# Green weights of the two test cubics (generated by `sim/gen/gen_green.py {' '.join(sys.argv[1:])}`)

Upper bounds of `sGRE` (exponential rest weight) and `sGR1` (constant weight) for the cubics
`(1, 0)` and `({a0}, 1)` with `L = 10`.
-/
import LatticeFracture.Analytic.GreenBounds

namespace LatticeFracture.G{tag}

open Set Real

""" + "\n".join(parts) + f"\nend LatticeFracture.G{tag}\n"
open(f"/root/work/LatticeFracture/LatticeFracture/Analytic/Green{tag}.lean", "w").write(out)

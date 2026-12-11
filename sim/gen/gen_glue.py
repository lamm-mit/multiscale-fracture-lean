#!/usr/bin/env python3
"""Glue admissibility for a speed piece: gen_glue.py tag   (run after gen_crack.py tag).
Reads the boxes of the piece from Analytic/P<tag>.lean (xi, beta, rho, tip) and Analytic/Dev<tag>.lean
(chiS), adds theorem P<tag>.glue (instance of SupKData.glue_admissible with X = 3/10, rL >= 49/100,
rU <= 71/100, F <= 23/2000, dc <= 1/5000) to Analytic/Crack<tag>.lean, and extends finish, signs,
crack_of and crack by `U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0`."""
import sys, re, math
from fractions import Fraction as Fr
tag = sys.argv[1]
import os
A = os.environ.get("GLUE_ROOT", "/root/work/LatticeFracture/LatticeFracture/Analytic/")
def fr(t): a, b = t.split('/'); return Fr(int(a), int(b))
Pl = open(A + f"P{tag}.lean").read(); Dl = open(A + f"Dev{tag}.lean").read()
num = r"\((\d+ / \d+) : ℝ\)"
xl, xu = re.search(r"theorem xi .*?: " + num + r" < ξ₁ ∧ ξ₁ < " + num, Pl).groups()
bl, bu = re.search(r"theorem beta .*?: " + num + r" < β ∧ β < " + num, Pl).groups()
rl, ru = re.search(r"theorem rho .*?\n\s*" + num + r" ≤ waveRho.*?≤ " + num, Pl, re.S).groups()
tL = re.search(r"theorem tip .*?\n.*?\n\s*" + num + r" \* \(kp / \(k - b\)\) ≤", Pl, re.S).group(1)
cl, cu = re.search(r"theorem chiS .*?\n\s*" + num + r" ≤ waveChi.*?≤ " + num, Dl, re.S).groups()
p = dict(bl=fr(bl), bu=fr(bu), xl=fr(xl), xu=fr(xu), rl=fr(rl), ru=fr(ru), cl=fr(cl), cu=fr(cu), tL=fr(tL))
def q(x):
    x=Fr(x); return f"({x.numerator} / {x.denominator} : ℝ)"
def up(x,den=100000): return Fr(math.ceil(x*den),den)
def dn_(x,den=100000): return Fr(math.floor(x*den),den)
X=Fr(3,10)
bl=p['bl'];xl=p['xl'];cl=p['cl'];cu=p['cu']
f=lambda z:(1/(1+z/8+(z/8)**2/2))**8
qX=up(float(f(bl*X))); qB=up(float(f(bl)))
y=cl+xl*(1-X); sL=dn_(float(y-y**3/6)); sU=up(float(cu-cu**3/6+cu**5/120)); cU=up(float(1-cl**2/2+cl**4/24))
fn=A + f"Crack{tag}.lean"
s=open(fn).read()
def rep(old,new,cnt=1):
    global s
    n=s.count(old); assert n==cnt,(old[:60],n); s=s.replace(old,new)
pp="((1 / 10 * k) / (k - (b' * k)))"
H="(fun t => (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) t).re)"
m=re.search(r"\(P : PieceB k \(b' \* k\) \(1 / 10 \* k\) ξ₁ ζ₁ β [^\n]*\)\n",s); PB=m.group(0).strip()
m=re.search(r"\(W : WHData k [^\n]*Lm\)",s); WD=m.group(0)
hrm=re.search(r"have hh : harmR k \(1 / 10 \* k\) β ≤ (\(\d+ / \d+ : ℝ\))",s); hrq=hrm.group(1)
hhblock=re.search(r"  have hh : harmR.*?exact \(div_le_iff₀ hp\)\.mp this\n",s,re.S).group(0)
h0block=re.search(r"  have h0 : 0 ≤ .*?le_rfl\)\n",s,re.S).group(0)
BL=PB.split(' β ')[1].split(') (')[0]+')'
glue=f'''set_option maxHeartbeats 1600000 in
/-- **Glue admissibility at a root**: the tip spring is stretched (`U 0 < 0`) and every glue
spring ahead of the tip is stretched less than it (`SupKData.glue_admissible` with the boxes of
this piece). -/
theorem glue {{k b' ξ₁ ζ₁ β σ ηs d ε cT rL rU Fn dn : ℝ}} {{E : Set ℝ}} {{U U1 : ℝ → ℝ}} {{Lm : ℂ → ℂ}}
    {PB}
    {WD}
    (h : AffSol k (1 / 4 * k) (1 / 10 * k) (b' * k) ηs d ε E U U1) (hηs : ηs ≤ -2) (hd : 0 < d)
    (a1 : rL * d ≤ -cT * {pp}) (a2 : -cT * {pp} ≤ rU * d)
    (a7 : restP U {H} cT ηs (Fn * d) (dn * d))
    (hrL0 : (49 / 100 : ℝ) ≤ rL) (hrU0 : rU ≤ (71 / 100 : ℝ)) (hFn0 : 0 ≤ Fn) (hFn : Fn ≤ (23 / 2000 : ℝ))
    (hdn0 : 0 ≤ dn) (hdn : dn ≤ (1 / 5000 : ℝ)) :
    U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0 := by
  have hk := P.S.kd.hk
  have hkb := P.S.kd.hbk
  have hkp := P.S.kd.hkp
  have x := xi P
  have bt := beta P
  have r := rho P
  have hχ := chiS P
  have hp : 0 < {pp} := div_pos hkp (by linarith)
{h0block}  have ht := tip P W h0
{hhblock}  have a1' : (49 / 100 : ℝ) * d ≤ -cT * {pp} := (mul_le_mul_of_nonneg_right hrL0 hd.le).trans a1
  have a2' : -cT * {pp} ≤ (71 / 100 : ℝ) * d := a2.trans (mul_le_mul_of_nonneg_right hrU0 hd.le)
  exact P.S.glue_admissible W h hηs hd rfl a7 hdn0
    (βL := {q(p['bl'])}) (βU := {q(p['bu'])}) (ξL := {q(p['xl'])}) (ξU := {q(p['xu'])})
    (ρL := {q(p['rl'])}) (ρU := {q(p['ru'])}) (χL := {q(p['cl'])}) (χU := {q(p['cu'])})
    (tL := {q(p['tL'])}) (rL := (49 / 100 : ℝ)) (rU := (71 / 100 : ℝ)) (hrU := {hrq}) (X := (3 / 10 : ℝ))
    (qX := {q(qX)}) (qB := {q(qB)}) (sL := {q(sL)}) (sU := {q(sU)}) (cU := {q(cU)})
    P.hb1 P.hb2 (by norm_num) (by norm_num) bt.1.le bt.2.le (by norm_num) x.1.le x.2.le (by norm_num)
    r.1 r.2 hχ.1 hχ.2 (by norm_num) ht.1 a1' a2' hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    hFn0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)

'''
rep("set_option maxHeartbeats 1600000 in\n/-- The sign pattern at a root", glue+"set_option maxHeartbeats 1600000 in\n/-- The sign pattern at a root")
rep("""    (hwin : ∀ η, ηs ≤ η → η ≤ ηs + 1 → U (η + 1) - U η ≤ d) :
    (∀ x, ηs ≤ x → U (x + 1) - U x ≤ d) ∧ (∀ x, x < ηs → d ≤ U (x + 1) - U x) := by""",
"""    (hwin : ∀ η, ηs ≤ η → η ≤ ηs + 1 → U (η + 1) - U η ≤ d) (hηs : ηs ≤ -2)
    (hrL0 : (49 / 100 : ℝ) ≤ rL) (hrU0 : rU ≤ (71 / 100 : ℝ)) (hFn0 : 0 ≤ Fn) (hFn' : Fn ≤ (23 / 2000 : ℝ))
    (hdn' : dn ≤ (1 / 5000 : ℝ)) :
    ((∀ x, ηs ≤ x → U (x + 1) - U x ≤ d) ∧ (∀ x, x < ηs → d ≤ U (x + 1) - U x)) ∧
      (U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0) := by""")
rep("  refine ⟨fun y hy => ?_, fun y hy => hbeh y hy.le⟩",
    "  refine ⟨⟨fun y hy => ?_, fun y hy => hbeh y hy.le⟩,\n    glue P W h hηs hd a1 a2 a7 hrL0 hrU0 hFn0 hFn' hdn0 hdn'⟩")
rep("""    (hroot : U (ηs + 1) - U ηs = d) :
    (∀ x, ηs ≤ x → U (x + 1) - U x ≤ d) ∧ (∀ x, x < ηs → d ≤ U (x + 1) - U x) := by""",
"""    (hroot : U (ηs + 1) - U ηs = d) (hηs : ηs ≤ -2) :
    ((∀ x, ηs ≤ x → U (x + 1) - U x ≤ d) ∧ (∀ x, x < ηs → d ≤ U (x + 1) - U x)) ∧
      (U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0) := by""")
n=s.count("hpw hbeh hwin\n")
s=s.replace("hpw hbeh hwin\n","hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n")
print('finish calls',n)
m=re.search(r"  obtain ⟨sa, sb⟩ := signs (.*?) hroot\n",s); 
rep(m.group(0), f"  obtain ⟨⟨sa, sb⟩, hadm⟩ := signs {m.group(1)} hroot hηs\n")
rep("at Ws hself sa sb","at Ws hself sa sb hadm")
rep("exact ⟨_, _, U2, ηs, hcr, hηs, sa, sb⟩","exact ⟨_, _, U2, ηs, hcr, hηs, sa, sb, hadm⟩")
rep("""      (∀ η, ηs ≤ η → U (η + 1) - U η ≤ d) ∧ (∀ η, η < ηs → d ≤ U (η + 1) - U η) := by""",
"""      (∀ η, ηs ≤ η → U (η + 1) - U η ≤ d) ∧ (∀ η, η < ηs → d ≤ U (η + 1) - U η) ∧
      U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0 := by""",2)
rep("import LatticeFracture.WienerHopf.SuperLinF","import LatticeFracture.WienerHopf.SuperLinF\nimport LatticeFracture.Analytic.GlueAdm")
open(fn,'w').write(s)

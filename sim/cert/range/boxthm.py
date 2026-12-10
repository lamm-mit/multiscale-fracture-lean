# The final Lean file of a box: the crack for every speed of the box.
import sys, json, math
from fractions import Fraction as F
sys.path.insert(0, '/root/work/num/range')
from boxgen import BOX, G, OUTROOT
SPEED = {'B0': (9341150, 9341220)}      # speeds of the theorem, in units of 10^-7
def thm(box):
    b = BOX[box]; kp = b['sigma'] - b['kq']; sg = b['sigma']; Tc = b['Tc']; kq = b['kq']
    tm = b['tstar'] - b['delta']; tp = b['tstar'] + b['delta']
    wlo, whi = SPEED[box]
    assert F(10**7, wlo) <= F(Tc + 3 * sg, G) and F(10**7, whi) >= F(Tc - 3 * sg, G)
    x = [json.load(open(f'/tmp/rk/info_{box}m{i}.json'))['x1'] for i in range(4)]
    a = [math.floor(v * 1e8) for v in x]
    tips = ' ∧ '.join(f'({a[i]} : ℤ) * (Nm{i}.P.S : ℤ) < 10 ^ 8 * Nm{i}.V.rsum 1\n    ∧ 10 ^ 8 * Nm{i}.V.rsum 1 < ({a[i] + 1} : ℤ) * (Nm{i}.P.S : ℤ)' for i in range(4))
    # bounds
    taulo = F(tm - 3 * abs(kq), G); tauhi = F(tp + 3 * abs(kq), G)
    eta_lo = -1 - F(whi, 10**7) * tauhi; eta_hi = -1 - F(wlo, 10**7) * taulo
    e_lo = math.floor(float(eta_lo) * 1e4) ; e_hi = math.ceil(float(eta_hi) * 1e4)
    assert F(e_lo, 10**4) < eta_lo and eta_hi < F(e_hi, 10**4)
    eps = F(19, 10**7); lip = F(105, 10**7)
    ulo = min(F(a[1], 10**8), F(a[2], 10**8)) - 2 * lip - eps
    uhi = max(F(a[1] + 1, 10**8), F(a[2] + 1, 10**8)) + 2 * lip + eps
    U_lo = math.floor(float(ulo) * 1e5); U_hi = math.ceil(float(uhi) * 1e5)
    assert F(U_lo, 10**5) < ulo and uhi < F(U_hi, 10**5)
    # ends: slow speed wlo has u near +3, fast speed whi has u near -3
    us = (F(10**7, wlo) - F(Tc, G)) / F(sg, G); uf = (F(10**7, whi) - F(Tc, G)) / F(sg, G)
    assert us >= F(299, 100) and uf <= -F(299, 100)
    slow = F(a[3] + 1, 10**8) + F(1, 100) * lip + eps; fast = F(a[0], 10**8) - F(1, 100) * lip - eps
    s_hi = math.ceil(float(slow) * 1e5); f_lo = math.floor(float(fast) * 1e5)
    assert slow < F(s_hi, 10**5) < -F(65, 100) and fast > F(f_lo, 10**5) > -F(65, 100)
    mach = lambda w: w / 10**7 * 2
    src = f'''/-
Existence of the supersonic crack for every speed of an interval: from `{wlo}/10^7` to
`{whi}/10^7`, that is from Mach `{mach(wlo):.6f}` to Mach `{mach(whi):.6f}` with respect to the sound speed
`1/2` of the stretched (soft) chain.  Parameters as in `Period/Supersonic`: bond stiffness `1`
below the stretch `1` and `1/4` above it, glue stiffness `1/10`, mass and spacing `1`.  The
interval contains the speed at which the glue bond of the tip atom breaks at the stretch
`0.65 d_on` (Fig. 6.20 of Buehler, *Atomistic Modeling of Materials Failure*): at the slow
end the breaking stretch is above `0.65`, at the fast end below.

The proof is computer assisted; the certificates `CertQA` … `CertB` of this folder are integer
and rational computations checked by the Lean kernel.
-/
import LatticeFracture.Range.{box}.CertB

namespace LatticeFracture.Range.{box}

open LatticeFracture.Cert LatticeFracture LatticeFracture.Range
open LatticeFracture.Period (E)

set_option maxRecDepth 100000 in
theorem tips :
    {tips} := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Lm_okR : Lm.okR = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem Lp_okR : Lp.okR = true := by decide +kernel

theorem Lm_Ok : Lm.Ok := ⟨Nm0_ok, Nm1_ok, Nm2_ok, Nm3_ok, Lm_okV, Lm_okR⟩

theorem Lp_Ok : Lp.Ok := ⟨Np0_ok, Np1_ok, Np2_ok, Np3_ok, Lp_okV, Lp_okR⟩

set_option maxRecDepth 100000 in
/-- The inverse of `1 - L` at the centre of the lower line is bounded by `C0`. -/
theorem resolvent :
    IsUnit (1 - Lτ ((Lm.τ1 : ℝ) + Lm.t21) Lm.τ1)
    ∧ ∀ y : E, ‖y‖ ≤ ((Bx.C0 : ℚ) : ℝ) * ‖y - Lτ ((Lm.τ1 : ℝ) + Lm.t21) Lm.τ1 y‖ := by
  have h := resolvent_of_chain Q Q_okA Qb L4 e4 L5 e5 Q_okLo Q_okS Q_okTop rfl rfl rfl Bx.C0
    (by decide +kernel) (by decide +kernel)
  have e1 : Q.toRPar.τn = Lm.τ1 := by decide +kernel
  have e2 : Q.toRPar.t2n = Lm.t21 := by decide +kernel
  rw [e1, e2] at h
  exact h

set_option maxRecDepth 100000 in
theorem eps_le : Bx.Lm.epsL Bx.hb ≤ 19 / 10 ^ 7 := by decide +kernel

set_option maxRecDepth 100000 in
theorem lip_le : Bx.Lm.X.lip ≤ 105 / 10 ^ 7 := by decide +kernel

theorem rτm : (Bx.Lm.τ1 : ℝ) = {tm} / 10 ^ 12 := by
  have : Bx.Lm.τ1 = {tm} / 10 ^ 12 := rfl
  rw [this]; norm_num

theorem rτp : (Bx.Lp.τ1 : ℝ) = {tp} / 10 ^ 12 := by
  have : Bx.Lp.τ1 = {tp} / 10 ^ 12 := rfl
  rw [this]; norm_num

theorem rκq : (Bx.Lm.κq : ℝ) = {kq} / 10 ^ 12 := by
  have : Bx.Lm.κq = {kq} / 10 ^ 12 := rfl
  rw [this]; norm_num

theorem rTc : ((Bx.Lm.τ1 + Bx.Lm.t21 : ℚ) : ℝ) = {Tc} / 10 ^ 12 := by
  have : Bx.Lm.τ1 + Bx.Lm.t21 = {tm} / 10 ^ 12 + {Tc - tm} / 10 ^ 12 := rfl
  rw [this]; norm_num

theorem rσ : ((Bx.Lm.κq + Bx.Lm.κp : ℚ) : ℝ) = {sg} / 10 ^ 12 := by
  have : Bx.Lm.κq + Bx.Lm.κp = {kq} / 10 ^ 12 + {kp} / 10 ^ 12 := rfl
  rw [this]; norm_num

/-- The crack at every speed of the interval, with the parameter `u ∈ [-3, 3]` of its period
`{Tc}/10¹² + {sg}/10¹² · u`, the switch time and the tip displacement. -/
theorem core (w : ℝ) (h1 : {wlo} / 10 ^ 7 ≤ w) (h2 : w ≤ {whi} / 10 ^ 7) :
    ∃ (u τ : ℝ) (U U1 U2 : ℝ → ℝ), |u| ≤ 3
      ∧ ({Tc} / 10 ^ 12 : ℝ) + {sg} / 10 ^ 12 * u = 1 / w
      ∧ ({tm} / 10 ^ 12 : ℝ) + {kq} / 10 ^ 12 * u ≤ τ
      ∧ τ ≤ ({tp} / 10 ^ 12 : ℝ) + {kq} / 10 ^ 12 * u
      ∧ SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) w U U1 U2
      ∧ (∀ η, -1 - w * τ < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < -1 - w * τ → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ |U 0 - Lm.xl u 1| ≤ 19 / 10 ^ 7
      ∧ (∀ v : ℝ, |v| ≤ 3 → |Lm.xl u 1 - Lm.xl v 1| ≤ |u - v| * (105 / 10 ^ 7)) := by
  have hw : 0 < w := by linarith
  have g1 : ((Bx.Lm.τ1 + Bx.Lm.t21 - 3 * (Bx.Lm.κq + Bx.Lm.κp) : ℚ) : ℝ) ≤ 1 / w := by
    have e : ((Bx.Lm.τ1 + Bx.Lm.t21 - 3 * (Bx.Lm.κq + Bx.Lm.κp) : ℚ) : ℝ)
        = {Tc} / 10 ^ 12 - 3 * ({sg} / 10 ^ 12) := by
      rw [← rTc, ← rσ]; push_cast; ring
    rw [e, le_div_iff₀ hw]
    linarith
  have g2 : 1 / w ≤ ((Bx.Lm.τ1 + Bx.Lm.t21 + 3 * (Bx.Lm.κq + Bx.Lm.κp) : ℚ) : ℝ) := by
    have e : ((Bx.Lm.τ1 + Bx.Lm.t21 + 3 * (Bx.Lm.κq + Bx.Lm.κp) : ℚ) : ℝ)
        = {Tc} / 10 ^ 12 + 3 * ({sg} / 10 ^ 12) := by
      rw [← rTc, ← rσ]; push_cast; ring
    rw [e, div_le_iff₀ hw]
    linarith
  obtain ⟨u, τ, U, U1, U2, hu, eT, t1, t2, cr, s1, s2, dec, tip, lip⟩ :=
    box_crack Bx Lm_Ok Lp_Ok resolvent.1 resolvent.2 S0_ok S1_ok S2_ok S3_ok Bx_okB
      (by decide +kernel) w hw g1 g2
  rw [rTc, rσ] at eT
  rw [rτm, rκq] at t1
  rw [rτp, rκq] at t2
  have he : ((Bx.Lm.epsL Bx.hb : ℚ) : ℝ) ≤ 19 / 10 ^ 7 := by
    have := (Rat.cast_le (K := ℝ)).mpr eps_le
    push_cast at this
    exact this
  have hl : ((Bx.Lm.X.lip : ℚ) : ℝ) ≤ 105 / 10 ^ 7 := by
    have := (Rat.cast_le (K := ℝ)).mpr lip_le
    push_cast at this
    exact this
  refine ⟨u, τ, U, U1, U2, hu, eT, t1, t2, cr, s1, s2, dec, le_trans tip he, fun v hv => ?_⟩
  exact le_trans (lip v hv) (mul_le_mul_of_nonneg_left hl (abs_nonneg _))

theorem tip0 : ({a[0]} : ℝ) / 10 ^ 8 < Lm.xl (-3) 1 ∧ Lm.xl (-3) 1 < ({a[0] + 1} : ℝ) / 10 ^ 8 := by
  rw [Lm.xl_n0]
  have := node_tip Nm0 Lm.m Lm.bx Lm.br Lm.be Lm.bs Nm0_ok ({a[0]}) ({a[0] + 1}) tips.1 tips.2.1
  push_cast at this
  exact this

theorem tip1 : ({a[1]} : ℝ) / 10 ^ 8 < Lm.xl (-1) 1 ∧ Lm.xl (-1) 1 < ({a[1] + 1} : ℝ) / 10 ^ 8 := by
  rw [Lm.xl_n1]
  have := node_tip Nm1 Lm.m Lm.bx Lm.br Lm.be Lm.bs Nm1_ok ({a[1]}) ({a[1] + 1}) tips.2.2.1
    tips.2.2.2.1
  push_cast at this
  exact this

theorem tip2 : ({a[2]} : ℝ) / 10 ^ 8 < Lm.xl 1 1 ∧ Lm.xl 1 1 < ({a[2] + 1} : ℝ) / 10 ^ 8 := by
  rw [Lm.xl_n2]
  have := node_tip Nm2 Lm.m Lm.bx Lm.br Lm.be Lm.bs Nm2_ok ({a[2]}) ({a[2] + 1}) tips.2.2.2.2.1
    tips.2.2.2.2.2.1
  push_cast at this
  exact this

theorem tip3 : ({a[3]} : ℝ) / 10 ^ 8 < Lm.xl 3 1 ∧ Lm.xl 3 1 < ({a[3] + 1} : ℝ) / 10 ^ 8 := by
  rw [Lm.xl_n3]
  have := node_tip Nm3 Lm.m Lm.bx Lm.br Lm.be Lm.bs Nm3_ok ({a[3]}) ({a[3] + 1})
    tips.2.2.2.2.2.2.1 tips.2.2.2.2.2.2.2
  push_cast at this
  exact this

/-- **Existence of the supersonic crack for every speed of an interval.**  For every speed
`w` from `{wlo}/10^7` to `{whi}/10^7` (Mach `{mach(wlo):.6f}` to `{mach(whi):.6f}` with respect to the sound
speed of the soft chain behind the tip) the lattice with bilinear softening bonds (stiffness
`1` up to the stretch `1`, then `1/4`), glued to a substrate ahead of the tip with stiffness
`1/10`, has a steady crack that runs at the speed `w`.  The bond stretch exceeds the onset
stretch exactly behind a point `ηs`, the displacement decays geometrically ahead of the tip,
and the glue bond of the tip atom breaks at a stretch `-U(0)` between `{-U_hi / 1e5}` and `{-U_lo / 1e5}`.
No hypotheses. -/
theorem supersonic_crack_exists_interval (w : ℝ) (h1 : {wlo} / 10 ^ 7 ≤ w)
    (h2 : w ≤ {whi} / 10 ^ 7) :
    ∃ (U U1 U2 : ℝ → ℝ) (ηs : ℝ),
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) w U U1 U2
      ∧ {e_lo} / 10 ^ 4 < ηs ∧ ηs < {e_hi} / 10 ^ 4
      ∧ (∀ η, ηs < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < ηs → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ {U_lo} / 10 ^ 5 < U 0 ∧ U 0 < {U_hi} / 10 ^ 5 := by
  obtain ⟨u, τ, U, U1, U2, hu, -, t1, t2, cr, s1, s2, dec, tip, lip⟩ := core w h1 h2
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have hτlo : ({float(taulo):.7f} : ℝ) ≤ τ := by linarith only [t1, u2]
  have hτhi : τ ≤ ({float(tauhi) + 1e-7:.7f} : ℝ) := by linarith only [t2, u1]
  have p1 : ({wlo} / 10 ^ 7 : ℝ) * {float(taulo):.7f} ≤ w * τ :=
    mul_le_mul h1 hτlo (by norm_num) (by linarith only [h1])
  have p2 : w * τ ≤ ({whi} / 10 ^ 7 : ℝ) * {float(tauhi) + 1e-7:.7f} :=
    mul_le_mul h2 hτhi (by linarith only [hτlo]) (by norm_num)
  obtain ⟨d1, d2⟩ := abs_le.mp tip
  refine ⟨U, U1, U2, -1 - w * τ, cr, ?_, ?_, s1, s2, dec, ?_, ?_⟩
  · norm_num at p2 ⊢; linarith only [p2]
  · norm_num at p1 ⊢; linarith only [p1]
  · by_cases hc : u ≤ 0
    · have l := lip (-1) (by norm_num)
      have a : |u - (-1)| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [u1, hc]
      have l' := (abs_le.mp (le_trans l (mul_le_mul_of_nonneg_right a (by norm_num)))).1
      linarith only [l', d1, tip1.1]
    · have l := lip 1 (by norm_num)
      have a : |u - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [u2, hc]
      have l' := (abs_le.mp (le_trans l (mul_le_mul_of_nonneg_right a (by norm_num)))).1
      linarith only [l', d1, tip2.1]
  · by_cases hc : u ≤ 0
    · have l := lip (-1) (by norm_num)
      have a : |u - (-1)| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [u1, hc]
      have l' := (abs_le.mp (le_trans l (mul_le_mul_of_nonneg_right a (by norm_num)))).2
      linarith only [l', d2, tip1.2]
    · have l := lip 1 (by norm_num)
      have a : |u - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [u2, hc]
      have l' := (abs_le.mp (le_trans l (mul_le_mul_of_nonneg_right a (by norm_num)))).2
      linarith only [l', d2, tip2.2]

/-- **The breaking stretch crosses `0.65 d_on` inside the interval.**  At the slow end of the
interval there is a steady crack whose tip glue bond breaks at a stretch above `{-s_hi / 1e5}`, and at
the fast end one whose tip glue bond breaks at a stretch below `{-f_lo / 1e5}`. -/
theorem supersonic_breaking_stretch_brackets_065 :
    (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) ({wlo} / 10 ^ 7)
        U U1 U2 ∧ U 0 < {s_hi} / 10 ^ 5)
    ∧ (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) ({whi} / 10 ^ 7)
        U U1 U2 ∧ {f_lo} / 10 ^ 5 < U 0) := by
  constructor
  · obtain ⟨u, τ, U, U1, U2, hu, eT, -, -, cr, -, -, -, tip, lip⟩ :=
      core ({wlo} / 10 ^ 7) le_rfl (by norm_num)
    refine ⟨U, U1, U2, cr, ?_⟩
    obtain ⟨u1, u2⟩ := abs_le.mp hu
    have hu3 : (299 : ℝ) / 100 ≤ u := by norm_num at eT; linarith only [eT]
    have l := lip 3 (by norm_num)
    have a : |u - 3| ≤ 1 / 100 := by rw [abs_le]; constructor <;> linarith only [u2, hu3]
    have l' := (abs_le.mp (le_trans l (mul_le_mul_of_nonneg_right a (by norm_num)))).2
    linarith only [l', (abs_le.mp tip).2, tip3.2]
  · obtain ⟨u, τ, U, U1, U2, hu, eT, -, -, cr, -, -, -, tip, lip⟩ :=
      core ({whi} / 10 ^ 7) (by norm_num) le_rfl
    refine ⟨U, U1, U2, cr, ?_⟩
    obtain ⟨u1, u2⟩ := abs_le.mp hu
    have hu3 : u ≤ -(299 : ℝ) / 100 := by norm_num at eT; linarith only [eT]
    have l := lip (-3) (by norm_num)
    have a : |u - (-3)| ≤ 1 / 100 := by rw [abs_le]; constructor <;> linarith only [u1, hu3]
    have l' := (abs_le.mp (le_trans l (mul_le_mul_of_nonneg_right a (by norm_num)))).1
    linarith only [l', (abs_le.mp tip).1, tip0.1]

end LatticeFracture.Range.{box}
'''
    open(OUTROOT + f'{box}/Box.lean', 'w').write(src)
    print('eta', e_lo, e_hi, 'U', U_lo, U_hi, 'ends', s_hi, f_lo, 'u', float(us), float(uf), 'tau', float(taulo), float(tauhi))
if __name__ == '__main__': thm(sys.argv[1])

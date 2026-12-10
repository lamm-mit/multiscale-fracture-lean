/-
Existence of the supersonic crack for every speed `w` whose period `1 / w` lies in the box
`B0`: from `1070523975757/10^12` to `1070532003757/10^12` (speeds `0.934114997` to `0.934122003`, Mach
`1.868230` to `1.868244` with respect to the sound speed `1/2` of the soft chain).
Parameters as in `Period/Supersonic`: bond stiffness `1` below the stretch `1` and `1/4` above
it, glue stiffness `1/10`, mass and spacing `1`.

The proof is computer assisted; the certificates `CertQA` … `CertB` of this folder are integer
and rational computations checked by the Lean kernel.
-/
import LatticeFracture.Range.B0.CertB

namespace LatticeFracture.Range.B0

open LatticeFracture.Cert LatticeFracture LatticeFracture.Range
open LatticeFracture.Period (E)

set_option maxRecDepth 100000 in
theorem tips :
    (-64996900 : ℤ) * (Nm0.P.S : ℤ) < 10 ^ 8 * Nm0.V.rsum 1
    ∧ 10 ^ 8 * Nm0.V.rsum 1 < (-64996899 : ℤ) * (Nm0.P.S : ℤ) ∧ (-64998980 : ℤ) * (Nm1.P.S : ℤ) < 10 ^ 8 * Nm1.V.rsum 1
    ∧ 10 ^ 8 * Nm1.V.rsum 1 < (-64998979 : ℤ) * (Nm1.P.S : ℤ) ∧ (-65001059 : ℤ) * (Nm2.P.S : ℤ) < 10 ^ 8 * Nm2.V.rsum 1
    ∧ 10 ^ 8 * Nm2.V.rsum 1 < (-65001058 : ℤ) * (Nm2.P.S : ℤ) ∧ (-65003138 : ℤ) * (Nm3.P.S : ℤ) < 10 ^ 8 * Nm3.V.rsum 1
    ∧ 10 ^ 8 * Nm3.V.rsum 1 < (-65003137 : ℤ) * (Nm3.P.S : ℤ) := by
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

theorem rτm : (Bx.Lm.τ1 : ℝ) = 934598025600 / 10 ^ 12 := by
  have : Bx.Lm.τ1 = 934598025600 / 10 ^ 12 := rfl
  rw [this]; norm_num

theorem rτp : (Bx.Lp.τ1 : ℝ) = 934599025600 / 10 ^ 12 := by
  have : Bx.Lp.τ1 = 934599025600 / 10 ^ 12 := rfl
  rw [this]; norm_num

theorem rκq : (Bx.Lm.κq : ℝ) = -20173430 / 10 ^ 12 := by
  have : Bx.Lm.κq = -20173430 / 10 ^ 12 := rfl
  rw [this]; norm_num

theorem rTc : ((Bx.Lm.τ1 + Bx.Lm.t21 : ℚ) : ℝ) = 1070527989757 / 10 ^ 12 := by
  have : Bx.Lm.τ1 + Bx.Lm.t21 = 934598025600 / 10 ^ 12 + 135929964157 / 10 ^ 12 := rfl
  rw [this]; norm_num

theorem rσ : ((Bx.Lm.κq + Bx.Lm.κp : ℚ) : ℝ) = 1338000 / 10 ^ 12 := by
  have : Bx.Lm.κq + Bx.Lm.κp = -20173430 / 10 ^ 12 + 21511430 / 10 ^ 12 := rfl
  rw [this]; norm_num

/-- The crack at every speed whose period lies in the box, with the parameter `u ∈ [-3, 3]`
of its period `1070527989757/10¹² + 1338000/10¹² · u`, the switch time and the tip displacement. -/
theorem core (w : ℝ) (hw : 0 < w) (h1 : (1070523975757 : ℝ) / 10 ^ 12 ≤ 1 / w)
    (h2 : 1 / w ≤ (1070532003757 : ℝ) / 10 ^ 12) :
    ∃ (u τ : ℝ) (U U1 U2 : ℝ → ℝ), |u| ≤ 3
      ∧ (1070527989757 / 10 ^ 12 : ℝ) + 1338000 / 10 ^ 12 * u = 1 / w
      ∧ (934598025600 / 10 ^ 12 : ℝ) + -20173430 / 10 ^ 12 * u ≤ τ
      ∧ τ ≤ (934599025600 / 10 ^ 12 : ℝ) + -20173430 / 10 ^ 12 * u
      ∧ SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) w U U1 U2
      ∧ (∀ η, -1 - w * τ < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < -1 - w * τ → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ |U 0 - Lm.xl u 1| ≤ 19 / 10 ^ 7
      ∧ (∀ v : ℝ, |v| ≤ 3 → |Lm.xl u 1 - Lm.xl v 1| ≤ |u - v| * (105 / 10 ^ 7)) := by
  have g1 : ((Bx.Lm.τ1 + Bx.Lm.t21 - 3 * (Bx.Lm.κq + Bx.Lm.κp) : ℚ) : ℝ) ≤ 1 / w := by
    have e : ((Bx.Lm.τ1 + Bx.Lm.t21 - 3 * (Bx.Lm.κq + Bx.Lm.κp) : ℚ) : ℝ)
        = (1070523975757 : ℝ) / 10 ^ 12 := by
      have : ((Bx.Lm.τ1 + Bx.Lm.t21 - 3 * (Bx.Lm.κq + Bx.Lm.κp) : ℚ) : ℝ)
          = 1070527989757 / 10 ^ 12 - 3 * (1338000 / 10 ^ 12) := by
        rw [← rTc, ← rσ]; push_cast; ring
      rw [this]; norm_num
    rw [e]; exact h1
  have g2 : 1 / w ≤ ((Bx.Lm.τ1 + Bx.Lm.t21 + 3 * (Bx.Lm.κq + Bx.Lm.κp) : ℚ) : ℝ) := by
    have e : ((Bx.Lm.τ1 + Bx.Lm.t21 + 3 * (Bx.Lm.κq + Bx.Lm.κp) : ℚ) : ℝ)
        = (1070532003757 : ℝ) / 10 ^ 12 := by
      have : ((Bx.Lm.τ1 + Bx.Lm.t21 + 3 * (Bx.Lm.κq + Bx.Lm.κp) : ℚ) : ℝ)
          = 1070527989757 / 10 ^ 12 + 3 * (1338000 / 10 ^ 12) := by
        rw [← rTc, ← rσ]; push_cast; ring
      rw [this]; norm_num
    rw [e]; exact h2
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

theorem tip0 : (-64996900 : ℝ) / 10 ^ 8 < Lm.xl (-3) 1 ∧ Lm.xl (-3) 1 < (-64996899 : ℝ) / 10 ^ 8 := by
  rw [Lm.xl_n0]
  have := node_tip Nm0 Lm.m Lm.bx Lm.br Lm.be Lm.bs Nm0_ok (-64996900) (-64996899) tips.1 tips.2.1
  push_cast at this
  exact this

theorem tip1 : (-64998980 : ℝ) / 10 ^ 8 < Lm.xl (-1) 1 ∧ Lm.xl (-1) 1 < (-64998979 : ℝ) / 10 ^ 8 := by
  rw [Lm.xl_n1]
  have := node_tip Nm1 Lm.m Lm.bx Lm.br Lm.be Lm.bs Nm1_ok (-64998980) (-64998979) tips.2.2.1
    tips.2.2.2.1
  push_cast at this
  exact this

theorem tip2 : (-65001059 : ℝ) / 10 ^ 8 < Lm.xl 1 1 ∧ Lm.xl 1 1 < (-65001058 : ℝ) / 10 ^ 8 := by
  rw [Lm.xl_n2]
  have := node_tip Nm2 Lm.m Lm.bx Lm.br Lm.be Lm.bs Nm2_ok (-65001059) (-65001058) tips.2.2.2.2.1
    tips.2.2.2.2.2.1
  push_cast at this
  exact this

theorem tip3 : (-65003138 : ℝ) / 10 ^ 8 < Lm.xl 3 1 ∧ Lm.xl 3 1 < (-65003137 : ℝ) / 10 ^ 8 := by
  rw [Lm.xl_n3]
  have := node_tip Nm3 Lm.m Lm.bx Lm.br Lm.be Lm.bs Nm3_ok (-65003138) (-65003137)
    tips.2.2.2.2.2.2.1 tips.2.2.2.2.2.2.2
  push_cast at this
  exact this

/-- **The crack for every speed whose period lies in the box.**  All properties as in the
point theorems; the glue bond of the tip atom breaks at a stretch `-U(0)` between `0.64996`
and `0.65004`. -/
theorem crack_T (w : ℝ) (hw : 0 < w) (h1 : (1070523975757 : ℝ) / 10 ^ 12 ≤ 1 / w)
    (h2 : 1 / w ≤ (1070532003757 : ℝ) / 10 ^ 12) :
    ∃ (U U1 U2 : ℝ → ℝ) (ηs : ℝ),
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) w U U1 U2
      ∧ -18731 / 10 ^ 4 < ηs ∧ ηs < -18729 / 10 ^ 4
      ∧ (∀ η, ηs < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < ηs → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ -65004 / 10 ^ 5 < U 0 ∧ U 0 < -64996 / 10 ^ 5 := by
  obtain ⟨u, τ, U, U1, U2, hu, -, t1, t2, cr, s1, s2, dec, tip, lip⟩ := core w hw h1 h2
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have w1 : (934114997 / 1000000000 : ℝ) ≤ w := by
    have := (div_le_iff₀ hw).mp h2
    linarith only [this]
  have w2 : w ≤ (934122003 / 1000000000 : ℝ) := by
    have := (le_div_iff₀ hw).mp h1
    linarith only [this]
  have hτlo : (74763 / 80000 : ℝ) ≤ τ := by linarith only [t1, u2]
  have hτhi : τ ≤ (2336649 / 2500000 : ℝ) := by linarith only [t2, u1]
  have p1 : (934114997 / 1000000000 : ℝ) * (74763 / 80000 : ℝ) ≤ w * τ :=
    mul_le_mul w1 hτlo (by norm_num) hw.le
  have p2 : w * τ ≤ (934122003 / 1000000000 : ℝ) * (2336649 / 2500000 : ℝ) :=
    mul_le_mul w2 hτhi (by linarith only [hτlo]) (by norm_num)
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

/-- **The breaking stretch crosses `0.65 d_on` inside this box.**  At the speed `9341150/10^7`
there is a steady crack whose tip glue bond breaks at a stretch above `0.65002`, and at the speed
`9341220/10^7` one whose tip glue bond breaks at a stretch below `0.64998`. -/
theorem supersonic_breaking_stretch_brackets_065 :
    (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (9341150 / 10 ^ 7)
        U U1 U2 ∧ U 0 < -65002 / 10 ^ 5)
    ∧ (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (9341220 / 10 ^ 7)
        U U1 U2 ∧ -64998 / 10 ^ 5 < U 0) := by
  constructor
  · obtain ⟨u, τ, U, U1, U2, hu, eT, -, -, cr, -, -, -, tip, lip⟩ :=
      core (9341150 / 10 ^ 7) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨U, U1, U2, cr, ?_⟩
    obtain ⟨u1, u2⟩ := abs_le.mp hu
    have hu3 : (299 : ℝ) / 100 ≤ u := by norm_num at eT; linarith only [eT]
    have l := lip 3 (by norm_num)
    have a : |u - 3| ≤ 1 / 100 := by rw [abs_le]; constructor <;> linarith only [u2, hu3]
    have l' := (abs_le.mp (le_trans l (mul_le_mul_of_nonneg_right a (by norm_num)))).2
    linarith only [l', (abs_le.mp tip).2, tip3.2]
  · obtain ⟨u, τ, U, U1, U2, hu, eT, -, -, cr, -, -, -, tip, lip⟩ :=
      core (9341220 / 10 ^ 7) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨U, U1, U2, cr, ?_⟩
    obtain ⟨u1, u2⟩ := abs_le.mp hu
    have hu3 : u ≤ -(299 : ℝ) / 100 := by norm_num at eT; linarith only [eT]
    have l := lip (-3) (by norm_num)
    have a : |u - (-3)| ≤ 1 / 100 := by rw [abs_le]; constructor <;> linarith only [u1, hu3]
    have l' := (abs_le.mp (le_trans l (mul_le_mul_of_nonneg_right a (by norm_num)))).1
    linarith only [l', (abs_le.mp tip).1, tip0.1]

end LatticeFracture.Range.B0

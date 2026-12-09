/-
# The mixed viscous chain as a linear solver

Packages the Wiener–Hopf solution of the mixed chain (`MixWH`) as a `MixSolver`: the
homogeneous solution normalized to tip value `1` and the forced solution `Yc`, with constants
that do not depend on the stiffness jump `κ ≤ 1`.  Also: the wake inequality for the
reference (`κ = 0`) crack, and the `O(κ)` deviation of the homogeneous bond stretches from
the reference ones.
-/
import LatticeFracture.WienerHopf.BilinearFixedPoint
import LatticeFracture.WienerHopf.ViscForcedBounds
import LatticeFracture.WienerHopf.ViscHomEq

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem norm_div_le_two {h0 z : ℂ} {B : ℝ} (h : 1 / 2 ≤ ‖h0‖) (hz : ‖z‖ ≤ B) :
    ‖z / h0‖ ≤ 2 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hz
  rw [norm_div, div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left h hB
  linarith

theorem mul_exp_helper {D Mf E E' eL : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ Mf) (heL : 0 ≤ eL)
    (hE : E ≤ E') : D * (Mf * eL) * E ≤ D * eL * E' * Mf := by
  have := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ D * (Mf * eL))
  linarith

/-- Decay constant of the homogeneous solution. -/
noncomputable def hPhi (kp s q0 Bt : ℝ) : ℝ :=
  phiC kp s (q0 * s ^ 2 / 16) (8 * Real.exp Bt) (Real.exp Bt)

/-- Wake constant of the homogeneous solution. -/
noncomputable def hWk (kp s q0 Bt : ℝ) : ℝ :=
  wakeC kp s (q0 * s ^ 2 / 16) (8 * Real.exp Bt) (Real.exp Bt) (Real.exp Bt)

/-- Decay constant of the forced solution. -/
noncomputable def yD (k b kp c s Bt q0 : ℝ) : ℝ :=
  yDC b kp s (q0 * s ^ 2 / 16) (nfC k b kp c s Bt q0) (cpC k b kp c s Bt q0)

/-- Wake constant of the forced solution. -/
noncomputable def yW (k b kp c s Bt q0 : ℝ) : ℝ :=
  yWC b kp s (q0 * s ^ 2 / 16) (nfC k b kp c s Bt q0) (cpC k b kp c s Bt q0)

/-- Stretch constant of the forced solution. -/
noncomputable def yS (k b kp c s Bt q0 : ℝ) : ℝ :=
  ySC b kp s (q0 * s ^ 2 / 16) (nfC k b kp c s Bt q0) (cpC k b kp c s Bt q0)

section

variable {k b kp c κ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ} (M : MixWH k b kp c κ s Bt q0 Lp Lm)
include M

theorem MixWH.hWk_nonneg (hκ1 : κ ≤ 1) : 0 ≤ hWk kp s q0 Bt := by
  have := (norm_nonneg _).trans ((M.hom_pair' hκ1).wake M.hV_upper 0 le_rfl).1
  simp only [mul_zero, Real.exp_zero, mul_one] at this
  unfold hWk
  linarith

set_option maxHeartbeats 1600000 in
/-- **The mixed chain as a linear solver.** -/
theorem MixWH.solver (hκ1 : κ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hh : 1 / 2 ≤ ‖Hc k b kp c κ s Lp 0‖) :
    MixSolver k b kp c κ L (s / 4)
      (fun x => Hc k b kp c κ s Lp x / Hc k b kp c κ s Lp 0)
      (fun x => H1c k b kp c κ s Lp x / Hc k b kp c κ s Lp 0)
      (fun f => Yc k b kp c κ s Lp Lm f) (fun f => Y1c k b kp c κ s Lp Lm f)
      (homN Lm 0 / Hc k b kp c κ s Lp 0) (deriv (homN Lm) 0 * I / Hc k b kp c κ s Lp 0)
      (fun f => ZN k b kp c κ Lm f 0) (fun f => deriv (ZN k b kp c κ Lm f) 0 * I)
      (hPhi kp s q0 Bt * Real.exp (s / 4 * (L + 1)))
      (2 * (Real.exp Bt + hWk kp s q0 Bt + 2 * hPhi kp s q0 Bt))
      (hPhi kp s q0 Bt + hWk kp s q0 Bt)
      (yD k b kp c s Bt q0 * Real.exp L * Real.exp (s / 4 * (L + 1)))
      (yS k b kp c s Bt q0 * Real.exp L)
      ((yD k b kp c s Bt q0 + yW k b kp c s Bt q0) * Real.exp L) := by
  have hs := M.hs
  have G := M.hom_pair' hκ1
  have hΦ : 0 ≤ hPhi kp s q0 Bt := G.phiC_nonneg
  have hW : 0 ≤ hWk kp s q0 Bt := M.hWk_nonneg hκ1
  have hne : Hc k b kp c κ s Lp 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have z0 : CForce (fun _ : ℝ => (0 : ℂ)) L 1 :=
    ⟨hL, measurable_const, fun t => by simp, fun t _ => rfl⟩
  have zc : ∀ η : ℝ, η ∉ (∅ : Set ℝ) → ContinuousAt (fun _ : ℝ => (0 : ℂ)) η :=
    fun η _ => continuousAt_const
  have heL := Real.exp_pos L
  have hyD : 0 ≤ yD k b kp c s Bt q0 := by
    have := (norm_nonneg _).trans (M.Yc_decay z0 Set.finite_empty zc hκ1 0).1
    simp only [mul_zero, Real.exp_zero, mul_one, one_mul] at this
    unfold yD
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact this) heL
  have hyW : 0 ≤ yW k b kp c s Bt q0 := by
    have := (norm_nonneg _).trans (M.Yc_wake z0 Set.finite_empty zc hκ1 0 le_rfl).1
    simp only [mul_zero, Real.exp_zero, mul_one, one_mul] at this
    unfold yW
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact this) heL
  have hyS : 0 ≤ yS k b kp c s Bt q0 := by
    have := (norm_nonneg _).trans (M.Yc_stretch z0 Set.finite_empty zc hκ1 0)
    simp only [one_mul] at this
    unfold yS
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact this) heL
  refine
    { hδ := by linarith
      hCH := by positivity
      hSH := by positivity
      hDH := by positivity
      hCY := by positivity
      hSY := by positivity
      hDY := by positivity
      H0 := div_self hne
      H_deriv := fun η => (M.Hc_hasDerivAt η).div_const _
      H1_cont := M.H1c_continuous.div_const _
      H_eq := fun η h0 h1 h2 => ((M.H1c_hasDerivAt h0 h1 h2).div_const _).congr_deriv (by
        simp only [mixRhs]
        split_ifs <;> ring)
      H_win := fun x hx => (norm_div_le_two hh (G.window_le (ℓ := L + 1) hx).1).trans
        (le_of_eq (by unfold hPhi; ring))
      H_str := fun x => by
        show ‖Hc k b kp c κ s Lp (x + 1) / Hc k b kp c κ s Lp 0
          - Hc k b kp c κ s Lp x / Hc k b kp c κ s Lp 0‖ ≤ _
        rw [← sub_div]
        exact norm_div_le_two hh (G.stretch_le M.hV_upper x)
      H_dec := fun η => ?_
      H_wake := fun η hη => ?_
      Y_deriv := fun h hS hc η => M.Yc_hasDerivAt h hS hc η
      Y1_cont := fun h hS hc => M.Y1c_continuous h hS hc hκ1
      Y_eq := fun h hS hc η hη h0 h1 h2 => M.Y1c_hasDerivAt h hS hc hη h0 h1 h2
      Y_win := fun {f Mf S} h hS hc x hx => ?_
      Y_str := fun {f Mf S} h hS hc x => ?_
      Y_dec := fun {f Mf S} h hS hc η => ?_
      Y_wake := fun {f Mf S} h hS hc η hη => ?_
      Y_lin := fun h hg hS hc hS' hc' η => (M.Yc_sub h hg hS hc hS' hc' η).1 }
  · obtain ⟨h1, h2⟩ := G.decay (k := k) (b := b) η
    have hE := Real.exp_nonneg (-(s / 4) * η)
    have e : 2 * (phiC kp s (q0 * s ^ 2 / 16) (8 * Real.exp Bt) (Real.exp Bt) / 2
          * Real.exp (-(s / 4) * η))
        ≤ (hPhi kp s q0 Bt + hWk kp s q0 Bt) * Real.exp (-(s / 4) * η) := by
      have := mul_nonneg hW hE
      unfold hPhi
      linarith
    exact ⟨(norm_div_le_two hh h1).trans e, (norm_div_le_two hh h2).trans e⟩
  · obtain ⟨h1, h2⟩ := G.wake M.hV_upper η hη
    have hE := Real.exp_nonneg (s / 4 * η)
    have e : 2 * (wakeC kp s (q0 * s ^ 2 / 16) (8 * Real.exp Bt) (Real.exp Bt) (Real.exp Bt) / 2
          * Real.exp (s / 4 * η))
        ≤ (hPhi kp s q0 Bt + hWk kp s q0 Bt) * Real.exp (s / 4 * η) := by
      have := mul_nonneg hΦ hE
      unfold hWk
      linarith
    constructor
    · have e1 : Hc k b kp c κ s Lp η / Hc k b kp c κ s Lp 0
          - (homN Lm 0 / Hc k b kp c κ s Lp 0 * η
            + deriv (homN Lm) 0 * I / Hc k b kp c κ s Lp 0)
          = (Hc k b kp c κ s Lp η - (homN Lm 0 * η + deriv (homN Lm) 0 * I))
            / Hc k b kp c κ s Lp 0 := by ring
      show ‖Hc k b kp c κ s Lp η / Hc k b kp c κ s Lp 0
          - (homN Lm 0 / Hc k b kp c κ s Lp 0 * η
            + deriv (homN Lm) 0 * I / Hc k b kp c κ s Lp 0)‖ ≤ _
      rw [e1]
      exact (norm_div_le_two hh h1).trans e
    · show ‖H1c k b kp c κ s Lp η / Hc k b kp c κ s Lp 0
          - homN Lm 0 / Hc k b kp c κ s Lp 0‖ ≤ _
      rw [← sub_div]
      exact (norm_div_le_two hh h2).trans e
  · have hM : 0 ≤ Mf := (norm_nonneg _).trans (h.bdd 0)
    have hE : Real.exp (-(s / 4) * x) ≤ Real.exp (s / 4 * (L + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact ((M.Yc_decay h hS hc hκ1 x).1).trans (mul_exp_helper hyD hM heL.le hE)
  · have hM : 0 ≤ Mf := (norm_nonneg _).trans (h.bdd 0)
    refine (M.Yc_stretch h hS hc hκ1 x).trans (le_of_eq ?_)
    unfold yS
    ring
  · have hM : 0 ≤ Mf := (norm_nonneg _).trans (h.bdd 0)
    obtain ⟨h1, h2⟩ := M.Yc_decay h hS hc hκ1 η
    have hE := Real.exp_nonneg (-(s / 4) * η)
    have e : yDC b kp s (q0 * s ^ 2 / 16) (nfC k b kp c s Bt q0) (cpC k b kp c s Bt q0)
          * (Mf * Real.exp L) * Real.exp (-(s / 4) * η)
        ≤ (yD k b kp c s Bt q0 + yW k b kp c s Bt q0) * Real.exp L * Mf
          * Real.exp (-(s / 4) * η) := by
      have : 0 ≤ yW k b kp c s Bt q0 * Real.exp L * Mf * Real.exp (-(s / 4) * η) := by
        positivity
      unfold yD
      linarith
    exact ⟨h1.trans e, h2.trans e⟩
  · have hM : 0 ≤ Mf := (norm_nonneg _).trans (h.bdd 0)
    obtain ⟨h1, h2⟩ := M.Yc_wake h hS hc hκ1 η hη
    have hE := Real.exp_nonneg (s / 4 * η)
    have e : yWC b kp s (q0 * s ^ 2 / 16) (nfC k b kp c s Bt q0) (cpC k b kp c s Bt q0)
          * (Mf * Real.exp L) * Real.exp (s / 4 * η)
        ≤ (yD k b kp c s Bt q0 + yW k b kp c s Bt q0) * Real.exp L * Mf
          * Real.exp (s / 4 * η) := by
      have : 0 ≤ yD k b kp c s Bt q0 * Real.exp L * Mf * Real.exp (s / 4 * η) := by
        positivity
      unfold yW
      linarith
    exact ⟨h1.trans e, h2.trans e⟩

end

set_option maxHeartbeats 1600000 in
/-- **Wake of the reference crack.**  For the chain without stiffness jump, the crack with tip
value `-r` built from the homogeneous solution obeys the Stage 1 energy inequality, which
bounds its wake strain `-r Re a_H` from below. -/
theorem MixSolver.ref_wake {k m kp w ν L δ r : ℝ} {H H1 : ℝ → ℂ}
    {Y Y1 : (ℝ → ℂ) → ℝ → ℂ} {aH cH : ℂ} {aY cY : (ℝ → ℂ) → ℂ} {CH SH DH CY SY DY : ℝ}
    (Sv : MixSolver k (m * w ^ 2) kp (ν * w) 0 L δ H H1 Y Y1 aH cH aY cY CH SH DH CY SY DY)
    (hb : m * w ^ 2 ≠ 0) (hν : 0 ≤ ν * w) :
    kp * r ^ 2 ≤ (k - m * w ^ 2) * (r * aH.re) ^ 2 := by
  have hδ := Sv.hδ
  have hDH := Sv.hDH
  obtain ⟨Uc, hUc⟩ : ∃ Uc : ℝ → ℂ, ∀ x, Uc x = -(r : ℂ) * H x := ⟨_, fun _ => rfl⟩
  obtain ⟨U1c, hU1c⟩ : ∃ U1c : ℝ → ℂ, ∀ x, U1c x = -(r : ℂ) * H1 x := ⟨_, fun _ => rfl⟩
  have hUcf : Uc = fun x => -(r : ℂ) * H x := funext hUc
  have hU1cf : U1c = fun x => -(r : ℂ) * H1 x := funext hU1c
  have hd1 : ∀ η, HasDerivAt Uc (U1c η) η := by
    intro η
    rw [hUcf, hU1c]
    exact (Sv.H_deriv η).const_mul _
  have hcont : Continuous U1c := by
    rw [hU1cf]
    exact continuous_const.mul Sv.H1_cont
  have hd2 : ∀ η, η ∉ (∅ : Set ℝ) → η ≠ 0 → η + 1 ≠ 0 → η + -1 ≠ 0 →
      HasDerivAt U1c ((k * (Uc (η + 1) - 2 * Uc η + Uc (η + -1))
        - ((ν * w : ℝ) : ℂ) * (U1c (η + 1) - 2 * U1c η + U1c (η + -1))
        - kp * (if 0 < η then Uc η else 0)
        + ((0 : ℝ) : ℂ) * ((if 0 < η + 1 then Uc (η + 1) else 0)
            - 2 * (if 0 < η then Uc η else 0) + (if 0 < η + -1 then Uc (η + -1) else 0))
        + (((fun _ : ℝ => (0 : ℝ)) η : ℝ) : ℂ)) / ((m * w ^ 2 : ℝ) : ℂ)) η := by
    intro η _ h0 h1 h2
    have := (Sv.H_eq η h0 h1 h2).const_mul (-(r : ℂ))
    simp only [hUc, hU1c]
    rw [hU1cf]
    refine this.congr_deriv ?_
    simp only [mixRhs, Complex.ofReal_zero]
    split_ifs <;> ring
  have crack := visc_assembly (k := k) (κ := 0) (don := 0) (m := m) (kp := kp) (w := w)
    (ν := ν) le_rfl hb Set.finite_empty hd1 hcont hd2 (fun η => by simp)
  have dec : ∀ η, |(Uc η).re| ≤ |r| * DH * Real.exp (-δ * η) ∧
      |(U1c η).re| ≤ |r| * DH * Real.exp (-δ * η) := by
    intro η
    obtain ⟨h1, h2⟩ := Sv.H_dec η
    constructor
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [hUc, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg r)
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [hU1c, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg r)
  have wake : ∀ η, η ≤ 0 →
      |(Uc η).re - ((-(r : ℂ) * aH).re * η + (-(r : ℂ) * cH).re)|
        ≤ |r| * DH * Real.exp (δ * η) ∧
      |(U1c η).re - (-(r : ℂ) * aH).re| ≤ |r| * DH * Real.exp (δ * η) := by
    intro η hη
    obtain ⟨h1, h2⟩ := Sv.H_wake η hη
    constructor
    · have e : (Uc η).re - ((-(r : ℂ) * aH).re * η + (-(r : ℂ) * cH).re)
          = (-(r : ℂ) * (H η - (aH * η + cH))).re := by
        have e1 : ((-(r : ℂ) * aH) * (η : ℂ) + (-(r : ℂ) * cH)).re
            = (-(r : ℂ) * aH).re * η + (-(r : ℂ) * cH).re := by
          rw [Complex.add_re, Complex.re_mul_ofReal]
        rw [← e1, ← Complex.sub_re, hUc]
        congr 1
        ring
      rw [e]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg r)
    · have e : (U1c η).re - (-(r : ℂ) * aH).re = (-(r : ℂ) * (H1 η - aH)).re := by
        rw [← Complex.sub_re, hU1c]
        congr 1
        ring
      rw [e]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg r)
  have htip : (Uc 0).re = -r := by
    rw [hUc, Sv.H0, mul_one, Complex.neg_re, Complex.ofReal_re]
  have key := crack.uniform_wake_le (r := r) (ε := (-(r : ℂ) * aH).re)
    (c₀ := (-(r : ℂ) * cH).re) hν (biharmonicForce_continuous (k + 0) k 0)
    (tendsto_zero_of_exp_atTop hδ fun η => (dec η).1)
    (tendsto_zero_of_exp_atTop hδ fun η => (dec η).2) htip
    (tendsto_zero_of_exp_atBot hδ fun η hη => (wake η hη).1)
    (tendsto_zero_of_exp_atBot hδ fun η hη => (wake η hη).2)
  have hε : (-(r : ℂ) * aH).re = -(r * aH.re) := by
    simp [Complex.mul_re]
  simp only [biharmonic, add_zero, biharmonicForce_eq_harmonic, biharmonicEnergy_eq_harmonic,
    harmonicEnergy]
    at key
  rw [hε] at key
  nlinarith

/-- Deviation constant of the homogeneous bond stretches. -/
noncomputable def devC (kp s q0 Bt A : ℝ) : ℝ :=
  2 * (2 * A * Real.exp Bt
      + wakeC kp s (q0 * s ^ 2 / 16) (8 * Real.exp Bt) (2 * A * Real.exp Bt)
        (2 * A * Real.exp Bt)
      + 2 * phiC kp s (q0 * s ^ 2 / 16) (8 * Real.exp Bt) (2 * A * Real.exp Bt))
    + (Real.exp Bt + hWk kp s q0 Bt + 2 * hPhi kp s q0 Bt)
      * phiC kp s (q0 * s ^ 2 / 16) (8 * Real.exp Bt) (2 * A * Real.exp Bt)

set_option maxHeartbeats 1600000 in
/-- **The homogeneous solution of the mixed chain is `O(κ)` close to the reference one**, in
tip value and in every bond stretch after normalization. -/
theorem hom_dev {k b kp c κ s Bt q0 A : ℝ} {Lp Lm Lp0 Lm0 : ℂ → ℂ}
    (M : MixWH k b kp c κ s Bt q0 Lp Lm) (M0 : MixWH k b kp c 0 s Bt q0 Lp0 Lm0)
    (hA : 0 ≤ A) (hAκ : A * κ ≤ 1)
    (hP : ∀ ξ : ℂ, -s < ξ.im → ‖Lp ξ - Lp0 ξ‖ ≤ A * κ)
    (hN : ∀ ξ : ℂ, ξ.im < s → ‖Lm ξ - Lm0 ξ‖ ≤ A * κ)
    (h00 : Hc k b kp c 0 s Lp0 0 = 1)
    (hsm : κ * phiC kp s (q0 * s ^ 2 / 16) (8 * Real.exp Bt) (2 * A * Real.exp Bt) ≤ 1) :
    1 / 2 ≤ ‖Hc k b kp c κ s Lp 0‖ ∧
    ∀ x, ‖(Hc k b kp c κ s Lp (x + 1) - Hc k b kp c κ s Lp x) / Hc k b kp c κ s Lp 0
        - (Hc k b kp c 0 s Lp0 (x + 1) - Hc k b kp c 0 s Lp0 x)‖
      ≤ κ * devC kp s q0 Bt A := by
  have hκ := M.hκ
  have D := hom_close M M0 hA hAκ hP hN
  have e1 : 8 * κ * Real.exp Bt = 8 * Real.exp Bt * κ := by ring
  have e2 : 2 * A * κ * Real.exp Bt = 2 * A * Real.exp Bt * κ := by ring
  rw [e1, e2] at D
  have G := M.hom_pair
  have G0 := M0.hom_pair
  have hsub : ∀ η, UcG k b kp c s
      (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * homP Lp ξ)
        - -(((0 : ℝ) : ℂ) * (2 * (1 - Complex.cos ξ)) * homP Lp0 ξ))
      (fun ξ => homP Lp ξ - homP Lp0 ξ) η
      = Hc k b kp c κ s Lp η - Hc k b kp c 0 s Lp0 η := fun η => G.UcG_sub G0 η
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ,
      Φ = phiC kp s (q0 * s ^ 2 / 16) (8 * Real.exp Bt) (2 * A * Real.exp Bt) := ⟨_, rfl⟩
  have hw := (D.window_le (ℓ := 0) (x := 0) (by simp)).1
  rw [hsub, phiC_smul, ← hΦ, h00, mul_zero, Real.exp_zero, mul_one] at hw
  have hΦ0 : 0 ≤ Φ := by
    have hq := M.hq0
    have hs := M.hs
    have hkp := M.hkp
    rw [hΦ]
    unfold phiC
    positivity
  rw [← hΦ] at hsm
  have hh1 : ‖Hc k b kp c κ s Lp 0 - 1‖ ≤ 1 / 2 := by
    refine hw.trans ?_
    linarith
  have hhalf : 1 / 2 ≤ ‖Hc k b kp c κ s Lp 0‖ := by
    have := norm_sub_norm_le (1 : ℂ) (Hc k b kp c κ s Lp 0)
    rw [norm_one, norm_sub_rev] at this
    linarith
  refine ⟨hhalf, fun x => ?_⟩
  have hne : Hc k b kp c κ s Lp 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hst := D.stretch_le M.hV_upper x
  rw [hsub, hsub, phiC_smul, wakeC_smul, ← hΦ] at hst
  have hs0 := (M0.hom_pair' (by norm_num : (0 : ℝ) ≤ 1)).stretch_le M0.hV_upper x
  have ea : (Hc k b kp c κ s Lp (x + 1) - Hc k b kp c κ s Lp x) / Hc k b kp c κ s Lp 0
        - (Hc k b kp c 0 s Lp0 (x + 1) - Hc k b kp c 0 s Lp0 x)
      = ((Hc k b kp c κ s Lp (x + 1) - Hc k b kp c 0 s Lp0 (x + 1)
          - (Hc k b kp c κ s Lp x - Hc k b kp c 0 s Lp0 x))
        - (Hc k b kp c 0 s Lp0 (x + 1) - Hc k b kp c 0 s Lp0 x)
          * (Hc k b kp c κ s Lp 0 - 1)) / Hc k b kp c κ s Lp 0 := by
    field_simp
    ring
  rw [ea]
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℝ, S0 = Real.exp Bt + hWk kp s q0 Bt + 2 * hPhi kp s q0 Bt :=
    ⟨_, rfl⟩
  have hs0' : ‖Hc k b kp c 0 s Lp0 (x + 1) - Hc k b kp c 0 s Lp0 x‖ ≤ S0 := by
    rw [hS0]; exact hs0
  have hS00 : 0 ≤ S0 := (norm_nonneg _).trans hs0'
  have hprod : ‖(Hc k b kp c 0 s Lp0 (x + 1) - Hc k b kp c 0 s Lp0 x)
      * (Hc k b kp c κ s Lp 0 - 1)‖ ≤ S0 * (Φ * κ / 2) := by
    rw [norm_mul]
    exact mul_le_mul hs0' hw (norm_nonneg _) hS00
  have hnum := (norm_sub_le _ _).trans (add_le_add hst hprod)
  refine (norm_div_le_two hhalf hnum).trans (le_of_eq ?_)
  unfold devC
  rw [← hΦ, ← hS0]
  ring

end LatticeFracture

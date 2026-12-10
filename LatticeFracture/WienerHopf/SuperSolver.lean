/-
# The forced supersonic tip problem: an explicit linear solver

Data `SupWH`: the factorization `gC k b kp = (ξ² - ζ₁²) q e^{L₊} e^{L₋}` on a strip, where
`q = qV k₁ b 0` is the symbol of the soft chain behind the tip divided by `ξ²` (no zero on the
strip, since the crack is faster than the soft sound speed) and `±ζ₁` are the real roots of
the glued stiff chain ahead.

For a forcing transform `F ∈ FClass` the pair `supP F`, `supN F` solves
`gC k b kp · P + q · N = F` on the strip, with `P` analytic above and `N` below.  The two
real roots are removed by a linear interpolant (Newton form with divided differences), so
there is no free homogeneous solution: for `F = 0` the pair vanishes.  This is the index-zero
structure behind the load-independent supersonic tip state.
-/
import LatticeFracture.WienerHopf.SuperKernel
import LatticeFracture.WienerHopf.ViscSolver

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- A divided difference of a bounded analytic function is bounded. -/
theorem dslope_norm_le {f : ℂ → ℂ} {c z : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hd : ∀ w : ℂ, ‖w - c‖ ≤ 2 * ρ → DifferentiableAt ℂ f w)
    (hb : ∀ w : ℂ, ‖w - c‖ ≤ 2 * ρ → ‖f w‖ ≤ M) (hz : ‖f z‖ ≤ M) :
    ‖dslope f c z‖ ≤ 2 * M / ρ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hz
  have tri : ∀ u w : ℂ, ‖u - w‖ ≤ ρ → ‖w - c‖ ≤ ρ → ‖u - c‖ ≤ 2 * ρ := fun u w h1 h2 => by
    have := norm_sub_le_norm_sub_add_norm_sub u w c
    linarith
  have hderiv : ∀ w : ℂ, ‖w - c‖ ≤ ρ → ‖deriv f w‖ ≤ M / ρ := by
    intro w hw
    have hdc : DiffContOnCl ℂ f (Metric.ball w ρ) := by
      refine DifferentiableOn.diffContOnCl fun u hu => ?_
      rw [closure_ball _ hρ.ne'] at hu
      have hu' : ‖u - w‖ ≤ ρ := by simpa [dist_eq_norm] using hu
      exact (hd u (tri u w hu' hw)).differentiableWithinAt
    have hsph : ∀ u ∈ Metric.sphere w ρ, ‖f u‖ ≤ M := by
      intro u hu
      have hu' : ‖u - w‖ = ρ := by simpa [dist_eq_norm] using hu
      exact hb u (tri u w hu'.le hw)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdc hsph
  have hle : M / ρ ≤ 2 * M / ρ := div_le_div_of_nonneg_right (by linarith) hρ.le
  by_cases hzc : ‖z - c‖ ≤ ρ
  · by_cases h0 : z = c
    · rw [h0, dslope_same]
      exact (hderiv c (by simpa using hρ.le)).trans hle
    · have hpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
      have hmv : ‖f z - f c‖ ≤ M / ρ * ‖z - c‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le (s := Metric.closedBall c ρ)
          (fun w hw => hd w (by
            have : ‖w - c‖ ≤ ρ := by simpa [dist_eq_norm] using hw
            linarith))
          (fun w hw => hderiv w (by simpa [dist_eq_norm] using hw))
          (convex_closedBall c ρ) (Metric.mem_closedBall_self hρ.le)
          (by simpa [dist_eq_norm] using hzc)
      rw [dslope_of_ne _ h0, slope_def_field, norm_div, div_le_iff₀ hpos]
      exact hmv.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · have hzc' : ρ < ‖z - c‖ := not_le.mp hzc
    have h0 : z ≠ c := by
      intro h; rw [h, sub_self, norm_zero] at hzc'; linarith
    have hfc : ‖f c‖ ≤ M := hb c (by simpa using (by linarith : (0 : ℝ) ≤ 2 * ρ))
    have hnum : ‖f z - f c‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith)
    rw [dslope_of_ne _ h0, slope_def_field, norm_div]
    exact div_le_div₀ (by linarith) hnum hρ hzc'.le

theorem isOpen_dom (s : ℝ) : IsOpen {ξ : ℂ | -s < ξ.im} := isOpen_lt continuous_const continuous_im

/-- Wiener–Hopf data of the supersonic tip problem. -/
structure SupWH (k k₁ b kp ζ₁ s Bt q0 : ℝ) (Lp Lm : ℂ → ℂ) : Prop where
  hk₁ : 0 < k₁
  hb : 0 < b
  hkp : 0 < kp
  hζ : 0 < ζ₁
  hs : 0 < s
  hsh : s ≤ 1 / 4
  hq0 : 0 < q0
  hBt : 0 ≤ Bt
  Lp_diff : ∀ ξ : ℂ, -s < ξ.im → DifferentiableAt ℂ Lp ξ
  Lm_diff : ∀ ξ : ℂ, ξ.im < s → DifferentiableAt ℂ Lm ξ
  Lp_bdd : ∀ ξ : ℂ, -s < ξ.im → ‖Lp ξ‖ ≤ Bt
  Lm_bdd : ∀ ξ : ℂ, ξ.im < s → ‖Lm ξ‖ ≤ Bt
  q_low : ∀ ξ : ℂ, |ξ.im| < s → q0 ≤ ‖qV k₁ b 0 ξ‖
  fac : ∀ ξ : ℂ, |ξ.im| < s → gC k b kp ξ
    = (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * qV k₁ b 0 ξ * cexp (Lp ξ) * cexp (Lm ξ)

/-- The plus part of the scaled forcing. -/
noncomputable def supA (k₁ b : ℝ) (Lm : ℂ → ℂ) (F : ℂ → ℂ) : ℂ → ℂ :=
  splitP (fun ζ => F ζ * RM k₁ b 0 Lm ζ)

/-- First divided difference of `(ξ - i) A` at `ζ₁`, written with the bounded function `A`. -/
noncomputable def supG (k₁ b ζ₁ : ℝ) (Lm : ℂ → ℂ) (F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  supA k₁ b Lm F ξ + ((ζ₁ : ℂ) - I) * dslope (supA k₁ b Lm F) (ζ₁ : ℂ) ξ

/-- Plus function of the solution (transform of the profile ahead of the tip). -/
noncomputable def supP (k₁ b ζ₁ : ℝ) (Lp Lm : ℂ → ℂ) (F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  dslope (supG k₁ b ζ₁ Lm F) (-(ζ₁ : ℂ)) ξ / cexp (Lp ξ)

/-- Minus function of the solution. -/
noncomputable def supN (k₁ b ζ₁ : ℝ) (Lm : ℂ → ℂ) (F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  ((ξ - I) * splitM (fun ζ => F ζ * RM k₁ b 0 Lm ζ) ξ
      + ((ζ₁ : ℂ) - I) * supA k₁ b Lm F (ζ₁ : ℂ)
      + (ξ - (ζ₁ : ℂ)) * supG k₁ b ζ₁ Lm F (-(ζ₁ : ℂ))) * cexp (Lm ξ)

/-- Bound of the split parts. -/
noncomputable def supK (s Bt q0 Nf : ℝ) : ℝ := 2 * Nf * Real.exp Bt / q0 * (1 + 2 / s)

/-- Bound of the first divided difference. -/
noncomputable def supGC (ζ₁ s Bt q0 Nf : ℝ) : ℝ :=
  supK s Bt q0 Nf + (ζ₁ + 1) * (2 * supK s Bt q0 Nf / (s / 4))

/-- Bound of the plus function. -/
noncomputable def supCp (ζ₁ s Bt q0 Nf : ℝ) : ℝ :=
  2 * supGC ζ₁ s Bt q0 Nf * (ζ₁ + 2) / (s / 4) * Real.exp Bt

/-- Bound of the minus function. -/
noncomputable def supCn (ζ₁ s Bt q0 Nf : ℝ) : ℝ :=
  (supK s Bt q0 Nf + (ζ₁ + 1) * supK s Bt q0 Nf + (ζ₁ + 1) * supGC ζ₁ s Bt q0 Nf) * Real.exp Bt

section

variable {k k₁ b kp ζ₁ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ} (W : SupWH k k₁ b kp ζ₁ s Bt q0 Lp Lm)
include W

theorem SupWH.qV_ne {ξ : ℂ} (h : |ξ.im| < s) : qV k₁ b 0 ξ ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le W.hq0 (W.q_low ξ h))

theorem SupWH.RM_diff {ξ : ℂ} (h : |ξ.im| < s) : DifferentiableAt ℂ (RM k₁ b 0 Lm) ξ := by
  have hsh := W.hsh
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hI : ξ - I ≠ 0 := sub_I_ne_zero' (by linarith)
  have hd : DifferentiableAt ℂ (fun ξ : ℂ => qV k₁ b 0 ξ * (ξ - I) * cexp (Lm ξ)) ξ :=
    ((qV_differentiable k₁ b 0 ξ).mul (by fun_prop)).mul (W.Lm_diff ξ h2).cexp
  have e : RM k₁ b 0 Lm = fun ζ : ℂ => (qV k₁ b 0 ζ * (ζ - I) * cexp (Lm ζ))⁻¹ := by
    funext ζ; unfold RM; rw [one_div]
  rw [e]
  exact hd.inv (mul_ne_zero (mul_ne_zero (W.qV_ne h) hI) (Complex.exp_ne_zero _))

theorem SupWH.stripBdd {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) :
    StripBdd (fun ζ => F ζ * RM k₁ b 0 Lm ζ) s (2 * Nf * Real.exp Bt / q0) := by
  have hs := W.hs
  have hsh := W.hsh
  have hq0 := W.hq0
  have hNf := hF.nonneg hs
  refine ⟨fun ξ h => (hF.diff ξ h).mul (W.RM_diff h), fun ξ h => ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hx : 0 < 1 + ξ.re ^ 2 := by positivity
  have hpI : 0 < ‖ξ + I‖ := norm_pos_iff.mpr (add_I_ne_zero' (by linarith))
  have hmI : 0 < ‖ξ - I‖ := norm_pos_iff.mpr (sub_I_ne_zero' (by linarith))
  have hE : Real.exp (-Bt) ≤ ‖cexp (Lm ξ)‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg (W.Lm_bdd ξ h2))).trans (norm_cexp_ge _)
  have hE0 : 0 < Real.exp (-Bt) := Real.exp_pos _
  have hprod : (1 + ξ.re ^ 2) / 2 ≤ ‖ξ + I‖ * ‖ξ - I‖ := by
    have e : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by
      have : (ξ + I) * (ξ - I) = ξ ^ 2 - I ^ 2 := by ring
      rw [this, I_sq]; ring
    have := mix_norm_sq_add_one_ge (ξ := ξ) (by rw [abs_le]; constructor <;> linarith)
    rwa [e, norm_mul] at this
  have hden : q0 * ‖ξ - I‖ * Real.exp (-Bt) ≤ ‖qV k₁ b 0 ξ * (ξ - I) * cexp (Lm ξ)‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (W.q_low ξ h) hmI.le) hE hE0.le (by positivity)
  have hden0 : 0 < q0 * ‖ξ - I‖ * Real.exp (-Bt) := by positivity
  have hEE : Real.exp Bt * Real.exp (-Bt) = 1 := by rw [← Real.exp_add]; simp
  beta_reduce
  unfold RM
  rw [norm_mul, norm_div, norm_one]
  calc ‖F ξ‖ * (1 / ‖qV k₁ b 0 ξ * (ξ - I) * cexp (Lm ξ)‖)
      ≤ Nf / ‖ξ + I‖ * (1 / (q0 * ‖ξ - I‖ * Real.exp (-Bt))) :=
        mul_le_mul (hF.bdd ξ h) (one_div_le_one_div_of_le hden0 hden) (by positivity)
          (by positivity)
    _ = Nf * Real.exp Bt / q0 / (‖ξ + I‖ * ‖ξ - I‖) := by
        field_simp
        rw [mul_assoc, mul_comm (Real.exp (-Bt)), hEE]; ring
    _ ≤ Nf * Real.exp Bt / q0 / ((1 + ξ.re ^ 2) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    _ = 2 * Nf * Real.exp Bt / q0 / (1 + ξ.re ^ 2) := by field_simp


theorem SupWH.im_of_near {c : ℝ} {w : ℂ} (h : ‖w - (c : ℂ)‖ ≤ 2 * (s / 4)) : -s < w.im := by
  have hs := W.hs
  have := Complex.abs_im_le_norm (w - (c : ℂ))
  rw [sub_im, ofReal_im, sub_zero] at this
  linarith [(abs_le.mp (this.trans h)).1]

theorem SupWH.supA_diff {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : -s < ξ.im) :
    DifferentiableAt ℂ (supA k₁ b Lm F) ξ :=
  (W.stripBdd hF).splitP_diff W.hs h

theorem SupWH.supA_bdd {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : -s < ξ.im) :
    ‖supA k₁ b Lm F ξ‖ ≤ supK s Bt q0 Nf :=
  (W.stripBdd hF).splitP_bdd W.hs h

theorem SupWH.supK_nonneg {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) : 0 ≤ supK s Bt q0 Nf := by
  have hs := W.hs
  have hq0 := W.hq0
  have hNf := hF.nonneg hs
  unfold supK; positivity


theorem SupWH.supG_diff {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : -s < ξ.im) :
    DifferentiableAt ℂ (supG k₁ b ζ₁ Lm F) ξ := by
  have hs := W.hs
  have hA : DifferentiableOn ℂ (supA k₁ b Lm F) {ξ : ℂ | -s < ξ.im} := fun z hz =>
    (W.supA_diff hF hz).differentiableWithinAt
  have hmem : ((ζ₁ : ℝ) : ℂ) ∈ {ξ : ℂ | -s < ξ.im} := by
    show -s < ((ζ₁ : ℝ) : ℂ).im
    simpa using hs
  have hds := (Complex.differentiableOn_dslope ((isOpen_dom s).mem_nhds hmem)).mpr hA
  have e : supG k₁ b ζ₁ Lm F = fun ξ => supA k₁ b Lm F ξ
      + ((ζ₁ : ℂ) - I) * dslope (supA k₁ b Lm F) (ζ₁ : ℂ) ξ := by
    funext z; rfl
  rw [e]
  exact (W.supA_diff hF h).add
    ((differentiableAt_const _).mul (hds.differentiableAt ((isOpen_dom s).mem_nhds h)))

theorem SupWH.supG_bdd {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : -s < ξ.im) :
    ‖supG k₁ b ζ₁ Lm F ξ‖ ≤ supGC ζ₁ s Bt q0 Nf := by
  have hs := W.hs
  have hζ := W.hζ
  have hρ : (0 : ℝ) < s / 4 := by linarith
  have hds := dslope_norm_le (f := supA k₁ b Lm F) (c := (ζ₁ : ℂ)) (z := ξ) hρ
    (fun w hw => W.supA_diff hF (W.im_of_near hw))
    (fun w hw => W.supA_bdd hF (W.im_of_near hw)) (W.supA_bdd hF h)
  have hn : ‖(ζ₁ : ℂ) - I‖ ≤ ζ₁ + 1 := by
    have := norm_sub_le (ζ₁ : ℂ) I
    rwa [Complex.norm_I, Complex.norm_of_nonneg hζ.le] at this
  have hK := W.supK_nonneg hF
  unfold supG supGC
  refine (norm_add_le _ _).trans (add_le_add (W.supA_bdd hF h) ?_)
  rw [norm_mul]
  exact mul_le_mul hn hds (norm_nonneg _) (by linarith)

theorem SupWH.supGC_nonneg {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) :
    0 ≤ supGC ζ₁ s Bt q0 Nf := by
  have hs := W.hs
  have hζ := W.hζ
  have hK := W.supK_nonneg hF
  unfold supGC; positivity

theorem SupWH.supP_diff {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : -s < ξ.im) :
    DifferentiableAt ℂ (supP k₁ b ζ₁ Lp Lm F) ξ := by
  have hs := W.hs
  have hG : DifferentiableOn ℂ (supG k₁ b ζ₁ Lm F) {ξ : ℂ | -s < ξ.im} := fun z hz =>
    (W.supG_diff hF hz).differentiableWithinAt
  have hmem : -((ζ₁ : ℝ) : ℂ) ∈ {ξ : ℂ | -s < ξ.im} := by
    show -s < (-((ζ₁ : ℝ) : ℂ)).im
    simpa using hs
  have hds := (Complex.differentiableOn_dslope ((isOpen_dom s).mem_nhds hmem)).mpr hG
  unfold supP
  exact (hds.differentiableAt ((isOpen_dom s).mem_nhds h)).div (W.Lp_diff ξ h).cexp
    (Complex.exp_ne_zero _)

theorem SupWH.supN_diff {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : ξ.im < s) :
    DifferentiableAt ℂ (supN k₁ b ζ₁ Lm F) ξ := by
  have hsm := (W.stripBdd hF).splitM_diff W.hs h
  unfold supN
  exact ((((by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => ξ - I) ξ).mul hsm).add
    (differentiableAt_const _)).add ((by fun_prop : DifferentiableAt ℂ
      (fun ξ : ℂ => ξ - (ζ₁ : ℂ)) ξ).mul (differentiableAt_const _))).mul (W.Lm_diff ξ h).cexp

theorem SupWH.supP_bdd {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : -s < ξ.im) :
    ‖supP k₁ b ζ₁ Lp Lm F ξ‖ ≤ supCp ζ₁ s Bt q0 Nf / ‖ξ + I‖ := by
  have hs := W.hs
  have hsh := W.hsh
  have hζ := W.hζ
  have hρ : (0 : ℝ) < s / 4 := by linarith
  have hρ1 : s / 4 ≤ 1 := by linarith
  have hG := W.supGC_nonneg hF
  have hpI : 0 < ‖ξ + I‖ := norm_pos_iff.mpr (add_I_ne_zero' (by linarith))
  have hmem : ∀ w : ℂ, ‖w - -(ζ₁ : ℂ)‖ ≤ 2 * (s / 4) → -s < w.im := fun w hw =>
    W.im_of_near (c := -ζ₁) (by rwa [ofReal_neg])
  have hds := dslope_norm_le (f := supG k₁ b ζ₁ Lm F) (c := -(ζ₁ : ℂ)) (z := ξ) hρ
    (fun w hw => W.supG_diff hF (hmem w hw)) (fun w hw => W.supG_bdd hF (hmem w hw))
    (W.supG_bdd hF h)
  have hI : ‖ξ + I‖ ≤ ‖ξ + (ζ₁ : ℂ)‖ + (ζ₁ + 1) := by
    have e : ξ + I = (ξ + (ζ₁ : ℂ)) + (I - (ζ₁ : ℂ)) := by ring
    have h1 := norm_add_le (ξ + (ζ₁ : ℂ)) (I - (ζ₁ : ℂ))
    have h2 := norm_sub_le I (ζ₁ : ℂ)
    rw [Complex.norm_I, Complex.norm_of_nonneg hζ.le] at h2
    rw [e]; linarith
  have hdd : ‖dslope (supG k₁ b ζ₁ Lm F) (-(ζ₁ : ℂ)) ξ‖
      ≤ 2 * supGC ζ₁ s Bt q0 Nf * (ζ₁ + 2) / (s / 4) / ‖ξ + I‖ := by
    rw [le_div_iff₀ hpI]
    by_cases hd : 1 ≤ ‖ξ + (ζ₁ : ℂ)‖
    · have h0 : ξ ≠ -(ζ₁ : ℂ) := by
        intro h0; rw [h0, neg_add_cancel, norm_zero] at hd; linarith
      have hnum : ‖supG k₁ b ζ₁ Lm F ξ - supG k₁ b ζ₁ Lm F (-(ζ₁ : ℂ))‖
          ≤ 2 * supGC ζ₁ s Bt q0 Nf := by
        refine (norm_sub_le _ _).trans ?_
        have h1 := W.supG_bdd hF h
        have h2 := W.supG_bdd (ξ := -(ζ₁ : ℂ)) hF (by simpa using hs)
        linarith
      rw [dslope_of_ne _ h0, slope_def_field, norm_div, sub_neg_eq_add]
      have hd0 : 0 < ‖ξ + (ζ₁ : ℂ)‖ := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hd0]
      have hI2 : ‖ξ + I‖ ≤ ‖ξ + (ζ₁ : ℂ)‖ * (ζ₁ + 2) := by nlinarith
      calc ‖supG k₁ b ζ₁ Lm F ξ - supG k₁ b ζ₁ Lm F (-(ζ₁ : ℂ))‖ * ‖ξ + I‖
          ≤ 2 * supGC ζ₁ s Bt q0 Nf * (‖ξ + (ζ₁ : ℂ)‖ * (ζ₁ + 2)) :=
            mul_le_mul hnum hI2 (norm_nonneg _) (by linarith)
        _ = 2 * supGC ζ₁ s Bt q0 Nf * (ζ₁ + 2) * ‖ξ + (ζ₁ : ℂ)‖ := by ring
        _ ≤ 2 * supGC ζ₁ s Bt q0 Nf * (ζ₁ + 2) / (s / 4) * ‖ξ + (ζ₁ : ℂ)‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [le_div_iff₀ hρ]
            have : 0 ≤ 2 * supGC ζ₁ s Bt q0 Nf * (ζ₁ + 2) := by positivity
            nlinarith
    · have hd' : ‖ξ + (ζ₁ : ℂ)‖ < 1 := not_le.mp hd
      have hI2 : ‖ξ + I‖ ≤ ζ₁ + 2 := by linarith
      calc ‖dslope (supG k₁ b ζ₁ Lm F) (-(ζ₁ : ℂ)) ξ‖ * ‖ξ + I‖
          ≤ 2 * supGC ζ₁ s Bt q0 Nf / (s / 4) * (ζ₁ + 2) :=
            mul_le_mul hds hI2 (norm_nonneg _) (by positivity)
        _ = 2 * supGC ζ₁ s Bt q0 Nf * (ζ₁ + 2) / (s / 4) := by ring
  have hE : Real.exp (-Bt) ≤ ‖cexp (Lp ξ)‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg (W.Lp_bdd ξ h))).trans (norm_cexp_ge _)
  have hE0 : 0 < Real.exp (-Bt) := Real.exp_pos _
  have hEE : Real.exp Bt * Real.exp (-Bt) = 1 := by rw [← Real.exp_add]; simp
  unfold supP supCp
  rw [norm_div]
  calc ‖dslope (supG k₁ b ζ₁ Lm F) (-(ζ₁ : ℂ)) ξ‖ / ‖cexp (Lp ξ)‖
      ≤ (2 * supGC ζ₁ s Bt q0 Nf * (ζ₁ + 2) / (s / 4) / ‖ξ + I‖) / Real.exp (-Bt) :=
        div_le_div₀ (by positivity) hdd hE0 hE
    _ = 2 * supGC ζ₁ s Bt q0 Nf * (ζ₁ + 2) / (s / 4) * Real.exp Bt / ‖ξ + I‖ := by
        rw [Real.exp_neg]; field_simp

theorem SupWH.supN_bdd {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : ξ.im < s) :
    ‖supN k₁ b ζ₁ Lm F ξ‖ ≤ supCn ζ₁ s Bt q0 Nf * (‖ξ‖ + 1) := by
  have hs := W.hs
  have hζ := W.hζ
  have hK := W.supK_nonneg hF
  have hG := W.supGC_nonneg hF
  have hE : ‖cexp (Lm ξ)‖ ≤ Real.exp Bt :=
    (norm_cexp_le _).trans (Real.exp_le_exp.mpr (W.Lm_bdd ξ h))
  have hsp : ‖splitM (fun ζ => F ζ * RM k₁ b 0 Lm ζ) ξ‖ ≤ supK s Bt q0 Nf :=
    (W.stripBdd hF).splitM_bdd hs h
  have hA := W.supA_bdd (ξ := (ζ₁ : ℂ)) hF (by simpa using hs)
  have hGz := W.supG_bdd (ξ := -(ζ₁ : ℂ)) hF (by simpa using hs)
  have hn : ‖(ζ₁ : ℂ) - I‖ ≤ ζ₁ + 1 := by
    have := norm_sub_le (ζ₁ : ℂ) I
    rwa [Complex.norm_I, Complex.norm_of_nonneg hζ.le] at this
  have hn2 : ‖ξ - (ζ₁ : ℂ)‖ ≤ (ζ₁ + 1) * (‖ξ‖ + 1) := by
    have := norm_sub_le ξ (ζ₁ : ℂ)
    rw [Complex.norm_of_nonneg hζ.le] at this
    nlinarith [norm_nonneg ξ]
  have hx : 0 ≤ ‖ξ‖ := norm_nonneg _
  have hsum : ‖(ξ - I) * splitM (fun ζ => F ζ * RM k₁ b 0 Lm ζ) ξ
      + ((ζ₁ : ℂ) - I) * supA k₁ b Lm F (ζ₁ : ℂ)
      + (ξ - (ζ₁ : ℂ)) * supG k₁ b ζ₁ Lm F (-(ζ₁ : ℂ))‖
      ≤ (supK s Bt q0 Nf + (ζ₁ + 1) * supK s Bt q0 Nf + (ζ₁ + 1) * supGC ζ₁ s Bt q0 Nf)
          * (‖ξ‖ + 1) := by
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(ξ - I) * splitM (fun ζ => F ζ * RM k₁ b 0 Lm ζ) ξ‖
        ≤ (‖ξ‖ + 1) * supK s Bt q0 Nf := by
      rw [norm_mul]; exact mul_le_mul (norm_sub_I_le ξ) hsp (norm_nonneg _) (by linarith)
    have t2 : ‖((ζ₁ : ℂ) - I) * supA k₁ b Lm F (ζ₁ : ℂ)‖ ≤ (ζ₁ + 1) * supK s Bt q0 Nf := by
      rw [norm_mul]; exact mul_le_mul hn hA (norm_nonneg _) (by linarith)
    have t3 : ‖(ξ - (ζ₁ : ℂ)) * supG k₁ b ζ₁ Lm F (-(ζ₁ : ℂ))‖
        ≤ (ζ₁ + 1) * (‖ξ‖ + 1) * supGC ζ₁ s Bt q0 Nf := by
      rw [norm_mul]; exact mul_le_mul hn2 hGz (norm_nonneg _) (by positivity)
    have t12 := (norm_add_le ((ξ - I) * splitM (fun ζ => F ζ * RM k₁ b 0 Lm ζ) ξ)
      (((ζ₁ : ℂ) - I) * supA k₁ b Lm F (ζ₁ : ℂ)))
    have hp : 0 ≤ (ζ₁ + 1) * supK s Bt q0 Nf * ‖ξ‖ := by positivity
    nlinarith
  unfold supN supCn
  rw [norm_mul]
  calc _ ≤ (supK s Bt q0 Nf + (ζ₁ + 1) * supK s Bt q0 Nf + (ζ₁ + 1) * supGC ζ₁ s Bt q0 Nf)
          * (‖ξ‖ + 1) * Real.exp Bt := mul_le_mul hsum hE (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The solver solves the supersonic Wiener–Hopf equation.** -/
theorem SupWH.sol_eq {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : |ξ.im| < s) :
    gC k b kp ξ * supP k₁ b ζ₁ Lp Lm F ξ + qV k₁ b 0 ξ * supN k₁ b ζ₁ Lm F ξ = F ξ := by
  have hsh := W.hsh
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hmI : ξ - I ≠ 0 := sub_I_ne_zero' (by linarith)
  have hq := W.qV_ne h
  have hsum := (W.stripBdd hF).split_eq W.hs h
  beta_reduce at hsum
  have hep := Complex.exp_ne_zero (Lp ξ)
  have hem := Complex.exp_ne_zero (Lm ξ)
  have hF' : F ξ = (supA k₁ b Lm F ξ
      + splitM (fun ζ => F ζ * RM k₁ b 0 Lm ζ) ξ) * (qV k₁ b 0 ξ * (ξ - I) * cexp (Lm ξ)) := by
    unfold supA
    rw [← hsum]
    unfold RM
    field_simp
  have e1 := mul_dslope (supA k₁ b Lm F) (ζ₁ : ℂ) ξ
  have e2 := mul_dslope (supG k₁ b ζ₁ Lm F) (-(ζ₁ : ℂ)) ξ
  have eG : supG k₁ b ζ₁ Lm F ξ = supA k₁ b Lm F ξ
      + ((ζ₁ : ℂ) - I) * dslope (supA k₁ b Lm F) (ζ₁ : ℂ) ξ := rfl
  have key : (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * dslope (supG k₁ b ζ₁ Lm F) (-(ζ₁ : ℂ)) ξ
      + ((ζ₁ : ℂ) - I) * supA k₁ b Lm F (ζ₁ : ℂ)
      + (ξ - (ζ₁ : ℂ)) * supG k₁ b ζ₁ Lm F (-(ζ₁ : ℂ)) = (ξ - I) * supA k₁ b Lm F ξ := by
    linear_combination (ξ - (ζ₁ : ℂ)) * e2 + (ξ - (ζ₁ : ℂ)) * eG + ((ζ₁ : ℂ) - I) * e1
  have hinv : cexp (Lp ξ) * (cexp (Lp ξ))⁻¹ = 1 := mul_inv_cancel₀ hep
  rw [W.fac ξ h]
  unfold supP supN
  rw [hF', div_eq_mul_inv]
  linear_combination ((ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * qV k₁ b 0 ξ * cexp (Lm ξ)
      * dslope (supG k₁ b ζ₁ Lm F) (-(ζ₁ : ℂ)) ξ) * hinv
    + (qV k₁ b 0 ξ * cexp (Lm ξ)) * key

end

end LatticeFracture

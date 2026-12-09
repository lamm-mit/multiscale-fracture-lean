/-
# Transform of the crack profile, chain with bond viscosity

Same construction as `WienerHopf/Profile`, with the viscous symbol `hV`:
`U⁺ = c_N / ((ξ + i) exp L₊)`, `Φ = -k_p U⁺ / hV`, and `Φ - U⁺ = -c_N (ξ - i) exp(L₋) / ξ²`
is analytic in the lower half plane: the only singularity of `Φ` on the strip is the double
pole at the origin, so the wake carries no wave.
-/
import LatticeFracture.WienerHopf.ViscFactor
import LatticeFracture.WienerHopf.Profile

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Transform of the whole profile, viscous chain. -/
noncomputable def PhiV (k b kp c : ℝ) (Lp : ℂ → ℂ) (ξ : ℂ) : ℂ := -(kp * Up Lp ξ) / hV k b c ξ

/-- Transform of the profile behind the tip, analytic in the lower half plane. -/
noncomputable def UmV (Lp Lm : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  -(cN Lp * (ξ - I) * cexp (Lm ξ)) / ξ ^ 2

/-- Lower bound for the free viscous symbol far from the origin. -/
theorem hV_lower {k b c : ℝ} (hk : 0 < k) (hb : 0 < b) (hc : 0 ≤ c) {ξ : ℂ}
    (him : |ξ.im| ≤ 1 / 2) (hfar : 32 * k ≤ b * ‖ξ‖ ^ 2) (hfar2 : 32 * c ≤ b * ‖ξ‖) :
    b / 2 * ‖ξ‖ ^ 2 ≤ ‖hV k b c ξ‖ := by
  set n : ℝ := ‖ξ‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hcosb : ‖2 * ((k : ℂ) + I * c * ξ) * (1 - Complex.cos ξ)‖ ≤ 8 * k + 8 * c * n := by
    rw [norm_mul, norm_mul]
    have h1 : ‖(2 : ℂ)‖ = 2 := by simp
    have h2 : ‖(k : ℂ) + I * c * ξ‖ ≤ k + c * n := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hk.le,
        Complex.norm_of_nonneg hc]
    have h3 : ‖1 - Complex.cos ξ‖ ≤ 4 := by
      have := norm_sub_le (1 : ℂ) (Complex.cos ξ)
      have := norm_cos_le_three him
      simp only [norm_one] at *
      linarith
    rw [h1]
    have h4 : 0 ≤ k + c * n := by positivity
    nlinarith [norm_nonneg ((k : ℂ) + I * c * ξ), norm_nonneg (1 - Complex.cos ξ),
      mul_le_mul h2 h3 (norm_nonneg _) h4]
  have hbξ : ‖(b : ℂ) * ξ ^ 2‖ = b * n ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hb.le]
  have : ‖(b : ℂ) * ξ ^ 2‖ - ‖2 * ((k : ℂ) + I * c * ξ) * (1 - Complex.cos ξ)‖
      ≤ ‖hV k b c ξ‖ := by
    unfold hV
    have := norm_sub_norm_le ((b : ℂ) * ξ ^ 2) (2 * ((k : ℂ) + I * c * ξ) * (1 - Complex.cos ξ))
    rw [← norm_neg (2 * ((k : ℂ) + I * c * ξ) * (1 - Complex.cos ξ) - (b : ℂ) * ξ ^ 2), neg_sub]
    exact this
  rw [hbξ] at this
  have h5 : 32 * c * n ≤ b * n ^ 2 := by nlinarith
  nlinarith

section

variable {k b kp c σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : ViscWH k b kp c σ B Lp Lm)
include W

theorem ViscWH.B_nonneg : 0 ≤ B := (norm_nonneg _).trans (W.Lp_bdd 0 (by simp; linarith [W.hσ]))

theorem ViscWH.norm_cN_le : ‖cN Lp‖ ≤ Real.exp B := by
  unfold cN
  rw [norm_mul, Complex.norm_I, one_mul]
  exact (norm_cexp_bounds (W.Lp_bdd 0 (by simp; linarith [W.hσ]))).1

theorem ViscWH.cN_ne_zero : cN Lp ≠ 0 := mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)

theorem ViscWH.add_I_ne_zero {ξ : ℂ} (h : -(1 / 2) ≤ ξ.im) : ξ + I ≠ 0 := by
  have := half_le_norm_add_I h
  rw [← norm_pos_iff]; linarith

/-- `‖U⁺(ξ)‖ ≤ e^{2B} / ‖ξ + i‖` for `Im ξ ≥ -σ/2`. -/
theorem ViscWH.Up_bdd {ξ : ℂ} (h : -(σ / 2) ≤ ξ.im) :
    ‖Up Lp ξ‖ ≤ Real.exp B * Real.exp B / ‖ξ + I‖ := by
  have hhalf : -(1 / 2) ≤ ξ.im := by linarith [W.hσh, W.hσ]
  have hpos : 0 < ‖ξ + I‖ := by linarith [half_le_norm_add_I hhalf]
  have hb := norm_cexp_bounds (W.Lp_bdd ξ h)
  unfold Up
  rw [norm_div, norm_mul]
  have he : 0 < Real.exp (-B) := Real.exp_pos _
  calc ‖cN Lp‖ / (‖ξ + I‖ * ‖cexp (Lp ξ)‖) ≤ Real.exp B / (‖ξ + I‖ * Real.exp (-B)) :=
        div_le_div₀ (Real.exp_nonneg _) W.norm_cN_le (by positivity)
          (mul_le_mul_of_nonneg_left hb.2 hpos.le)
    _ = Real.exp B * Real.exp B / ‖ξ + I‖ := by
        rw [Real.exp_neg]; field_simp

theorem ViscWH.Up_differentiableAt {ξ : ℂ} (h : -σ < ξ.im) : DifferentiableAt ℂ (Up Lp) ξ := by
  have hhalf : -(1 / 2) ≤ ξ.im := by linarith [W.hσh]
  have hne : (ξ + I) * cexp (Lp ξ) ≠ 0 :=
    mul_ne_zero (W.add_I_ne_zero hhalf) (Complex.exp_ne_zero _)
  have h0 : DifferentiableAt ℂ (fun ξ : ℂ => ξ + I) ξ := by fun_prop
  have h1 : DifferentiableAt ℂ (fun ξ : ℂ => (ξ + I) * cexp (Lp ξ)) ξ :=
    h0.mul (W.Lp_diff ξ h).cexp
  have h2 : DifferentiableAt ℂ (fun ξ : ℂ => (cN Lp) * ((ξ + I) * cexp (Lp ξ))⁻¹) ξ :=
    (h1.inv hne).const_mul _
  have e : Up Lp = fun ξ : ℂ => (cN Lp) * ((ξ + I) * cexp (Lp ξ))⁻¹ := by
    funext z; unfold Up; rw [div_eq_mul_inv]
  rw [e]; exact h2

theorem ViscWH.hC_ne_zero {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ.im ≠ 0) : hV k b c ξ ≠ 0 :=
  W.hV_ne_zero h (ne_zero_of_im h0)

theorem ViscWH.Phi_differentiableAt {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ.im ≠ 0) :
    DifferentiableAt ℂ (PhiV k b kp c Lp) ξ := by
  unfold PhiV
  exact (((differentiableAt_const _).mul (W.Up_differentiableAt (abs_lt.mp h).1)).neg).div
    (hV_differentiable k b c ξ) (W.hC_ne_zero h h0)

/-- **`U⁻ = Φ - U⁺`** has the closed form `UmV`, analytic in the lower half plane. -/
theorem ViscWH.Phi_sub_Up {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ.im ≠ 0) :
    PhiV k b kp c Lp ξ - Up Lp ξ = UmV Lp Lm ξ := by
  have hhalf : -(1 / 2) ≤ ξ.im := by linarith [W.hσh, (abs_lt.mp h).1]
  have hI := W.add_I_ne_zero hhalf
  have hξ0 : ξ ≠ 0 := ne_zero_of_im h0
  have h1 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ0
  obtain ⟨hH, hfac⟩ := W.fac ξ h
  have hC0 := W.hC_ne_zero h h0
  have hep := Complex.exp_ne_zero (Lp ξ)
  have e1 : PhiV k b kp c Lp ξ - Up Lp ξ = -(Up Lp ξ * gV k b kp c ξ) / hV k b c ξ := by
    unfold PhiV gV; field_simp; ring
  have hsp := W.split_eq h hξ0 (cN Lp)
  rw [e1]
  unfold Up UmV
  rw [neg_div, neg_div, neg_inj, div_eq_iff hC0, mul_comm (cN Lp / ((ξ + I) * cexp (Lp ξ))),
    hsp]
  ring

theorem ViscWH.line_mem (x : ℝ) :
    |((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I).im| < σ ∧ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I).im ≠ 0 ∧
      -(σ / 2) ≤ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I).im := by
  have hσ := W.hσ
  rw [line_im]
  refine ⟨?_, by linarith, by linarith⟩
  rw [abs_neg, abs_of_pos (by linarith)]; linarith

theorem ViscWH.Phi_line_continuous :
    Continuous fun x : ℝ => PhiV k b kp c Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨h1, h2, -⟩ := W.line_mem x
  have hc : ContinuousAt (PhiV k b kp c Lp) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) :=
    (W.Phi_differentiableAt h1 h2).continuousAt
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  exact ContinuousAt.comp (g := PhiV k b kp c Lp) hc hl.continuousAt

theorem ViscWH.Up_line_continuous :
    Continuous fun x : ℝ => Up Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc : ContinuousAt (Up Lp) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) :=
    (W.Up_differentiableAt (by rw [line_im]; linarith [W.hσ])).continuousAt
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  exact ContinuousAt.comp (g := Up Lp) hc hl.continuousAt

set_option maxHeartbeats 1000000 in
/-- Decay of `Φ` on the line: `‖Φ‖ (1 + ‖ξ‖) ≤ C / (1 + x²)`. -/
theorem ViscWH.Phi_line_bound : ∃ CΦ : ℝ, ∀ x : ℝ,
    ‖PhiV k b kp c Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)‖
      * (1 + ‖(x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I‖) ≤ CΦ / (1 + x ^ 2) := by
  have hk := W.vd.hk
  have hb := W.vd.hb
  have hkp := W.vd.hkp
  have hσ := W.hσ
  have hσh := W.hσh
  set Cu : ℝ := Real.exp B * Real.exp B with hCu
  have hCu0 : 0 < Cu := by positivity
  set Q : ℝ → ℝ := fun x => ‖PhiV k b kp c Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)‖
      * (1 + ‖(x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I‖) * (1 + x ^ 2) with hQ
  have hQc : Continuous Q := by
    have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
    exact (W.Phi_line_continuous.norm.mul (continuous_const.add hl.norm)).mul (by fun_prop)
  have hc := W.vd.hc
  set X₀ : ℝ := 1 + 32 * k / b + 32 * c / b with hX₀
  have hX₀1 : 1 ≤ X₀ := by
    have : 0 ≤ 32 * k / b := by positivity
    have : 0 ≤ 32 * c / b := by positivity
    linarith
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -X₀) (b := X₀)).exists_bound_of_continuousOn
    hQc.continuousOn
  have hfar : ∀ x : ℝ, X₀ ≤ |x| → Q x ≤ 16 * kp * Cu / b := by
    intro x hx
    set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
    obtain ⟨hm1, hm2, hm3⟩ := W.line_mem x
    set n : ℝ := ‖ξ‖ with hn
    have hx1 : 1 ≤ |x| := hX₀1.trans hx
    have hxn : |x| ≤ n := by
      have := Complex.abs_re_le_norm ξ
      rwa [hξ, line_re] at this
    have hn2x : n ≤ 2 * |x| := by
      have := Complex.norm_le_abs_re_add_abs_im ξ
      rw [hξ, line_re, line_im, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < σ / 4)] at this
      rw [hn, hξ]
      linarith
    have hn1 : 1 ≤ n := hx1.trans hxn
    have hfar' : 32 * k ≤ b * n ^ 2 := by
      have h0 : 0 ≤ 32 * c / b := by positivity
      have h1 : 32 * k / b ≤ |x| := by rw [hX₀] at hx; linarith
      rw [div_le_iff₀ hb] at h1
      have h2 : |x| ≤ n ^ 2 := by nlinarith
      nlinarith
    have hfar2 : 32 * c ≤ b * n := by
      have h0 : 0 ≤ 32 * k / b := by positivity
      have h1 : 32 * c / b ≤ |x| := by rw [hX₀] at hx; linarith
      rw [div_le_iff₀ hb] at h1
      nlinarith
    have him : |ξ.im| ≤ 1 / 2 := by
      rw [hξ, line_im, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < σ / 4)]; linarith
    have hClow := hV_lower hk hb hc.le him hfar' hfar2
    have hUp := W.Up_bdd hm3
    have hxI : |x| ≤ ‖ξ + I‖ := by
      have := abs_re_le_norm_add_I ξ
      rwa [hξ, line_re] at this
    have hUp' : ‖Up Lp ξ‖ ≤ Cu / |x| :=
      hUp.trans (div_le_div_of_nonneg_left hCu0.le (by linarith) hxI)
    have hPhi : ‖PhiV k b kp c Lp ξ‖ ≤ kp * (Cu / |x|) / (b / 2 * n ^ 2) := by
      unfold PhiV
      rw [norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg hkp.le]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hUp' hkp.le) (by positivity)
        hClow
    have hx0 : 0 < |x| := by linarith
    have hx2 : x ^ 2 ≤ n ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hxn 2
    have h1 : (1 + n) * (1 + x ^ 2) ≤ 2 * n * (2 * n ^ 2) := by
      have ha : 1 + n ≤ 2 * n := by linarith
      have hb' : 1 + x ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      exact mul_le_mul ha hb' (by positivity) (by positivity)
    show ‖PhiV k b kp c Lp ξ‖ * (1 + n) * (1 + x ^ 2) ≤ 16 * kp * Cu / b
    calc ‖PhiV k b kp c Lp ξ‖ * (1 + n) * (1 + x ^ 2)
        = ‖PhiV k b kp c Lp ξ‖ * ((1 + n) * (1 + x ^ 2)) := by ring
      _ ≤ kp * (Cu / |x|) / (b / 2 * n ^ 2) * (2 * n * (2 * n ^ 2)) :=
          mul_le_mul hPhi h1 (by positivity) (by positivity)
      _ = 8 * kp * Cu / b * (n / |x|) := by field_simp; ring
      _ ≤ 8 * kp * Cu / b * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hx0]; linarith
      _ = 16 * kp * Cu / b := by ring
  refine ⟨max M₁ (16 * kp * Cu / b), fun x => ?_⟩
  have hQx : Q x ≤ max M₁ (16 * kp * Cu / b) := by
    by_cases hx : X₀ ≤ |x|
    · exact (hfar x hx).trans (le_max_right _ _)
    · have hx' : |x| < X₀ := not_le.mp hx
      have := hM₁ x ⟨(abs_lt.mp hx').1.le, (abs_lt.mp hx').2.le⟩
      exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  rw [le_div_iff₀ (by positivity)]
  exact hQx

end

end LatticeFracture

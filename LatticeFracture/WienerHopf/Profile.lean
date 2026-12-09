/-
# The steady crack profile built from the Wiener–Hopf factors

With `M₊ = exp L₊`, `M₋ = exp L₋` the factors of the kernel, put

  `U⁺(ξ) = c / ((ξ + i) M₊(ξ))`,  `Φ(ξ) = -k_p U⁺(ξ) / h(ξ)`,  `c = i M₊(0)`.

`Φ` is the Fourier transform of the crack profile; the profile is recovered by integrating
along the line `Im ξ = -τ`, `τ = σ/4`, just below the real axis.  This file contains the
bounds on that line.
-/
import LatticeFracture.WienerHopf.LineTransform

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The Wiener–Hopf factorization data. -/
structure WHData (k b kp ξ₁ ζ₁ σ B : ℝ) (Lp Lm : ℂ → ℂ) : Prop where
  kd : KernelData k b kp ξ₁ ζ₁
  hσ : 0 < σ
  hσh : σ ≤ 1 / 2
  Lp_diff : ∀ ξ : ℂ, -σ < ξ.im → DifferentiableAt ℂ Lp ξ
  Lm_diff : ∀ ξ : ℂ, ξ.im < σ → DifferentiableAt ℂ Lm ξ
  Lp_bdd : ∀ ξ : ℂ, -(σ / 2) ≤ ξ.im → ‖Lp ξ‖ ≤ B
  Lm_bdd : ∀ ξ : ℂ, ξ.im ≤ σ / 2 → ‖Lm ξ‖ ≤ B
  fac : ∀ ξ : ℂ, |ξ.im| < σ → H4 k b ξ₁ ξ ≠ 0 ∧
    G2 k b kp ζ₁ ξ = H4 k b ξ₁ ξ * (ξ ^ 2 + 1) * cexp (Lp ξ) * cexp (Lm ξ)

theorem KernelData.exists_WHData {k b kp ξ₁ ζ₁ : ℝ} (h : KernelData k b kp ξ₁ ζ₁) :
    ∃ (σ B : ℝ) (Lp Lm : ℂ → ℂ), WHData k b kp ξ₁ ζ₁ σ B Lp Lm := by
  obtain ⟨σ, B, Lp, Lm, h1, h2, h3, h4, h5, h6, h7⟩ := h.factorization
  exact ⟨σ, B, Lp, Lm, h, h1, h2, h3, h4, h5, h6, h7⟩

/-- Normalization constant `c = i M₊(0)`. -/
noncomputable def cN (Lp : ℂ → ℂ) : ℂ := I * cexp (Lp 0)

/-- Transform of the profile ahead of the tip. -/
noncomputable def Up (Lp : ℂ → ℂ) (ξ : ℂ) : ℂ := cN Lp / ((ξ + I) * cexp (Lp ξ))

/-- Transform of the whole profile. -/
noncomputable def Phi (k b kp : ℝ) (Lp : ℂ → ℂ) (ξ : ℂ) : ℂ := -(kp * Up Lp ξ) / hC k b ξ

/-- Transform of the profile behind the tip, in the form analytic in the lower half plane. -/
noncomputable def UmF (ξ₁ ζ₁ : ℝ) (Lp Lm : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  -(cN Lp * (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * (ξ - I) * cexp (Lm ξ)) / (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2))

theorem norm_cexp_bounds {z : ℂ} {B : ℝ} (h : ‖z‖ ≤ B) :
    ‖cexp z‖ ≤ Real.exp B ∧ Real.exp (-B) ≤ ‖cexp z‖ := by
  rw [Complex.norm_exp]
  have h1 := Complex.abs_re_le_norm z
  have h2 := abs_le.mp h1
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

theorem abs_re_le_norm_add_I (ξ : ℂ) : |ξ.re| ≤ ‖ξ + I‖ := by
  have := Complex.abs_re_le_norm (ξ + I)
  simpa using this

theorem half_le_norm_add_I {ξ : ℂ} (h : -(1 / 2) ≤ ξ.im) : 1 / 2 ≤ ‖ξ + I‖ := by
  have := Complex.abs_im_le_norm (ξ + I)
  simp only [add_im, I_im] at this
  have h2 : 1 / 2 ≤ |ξ.im + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
  linarith

theorem sq_sub_ne_zero {ξ : ℂ} (h : ξ.im ≠ 0) (a : ℝ) : ξ ^ 2 - (a : ℂ) ^ 2 ≠ 0 := by
  intro h0
  have hfac : (ξ - a) * (ξ + a) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp hfac with h1 | h1
  · have : ξ = a := sub_eq_zero.mp h1
    rw [this] at h; simp at h
  · have : ξ = -a := eq_neg_of_add_eq_zero_left h1
    rw [this] at h; simp at h

theorem ne_zero_of_im {ξ : ℂ} (h : ξ.im ≠ 0) : ξ ≠ 0 := by
  rintro rfl; simp at h

/-- Lower bound for the free symbol far from the origin. -/
theorem hC_lower {k b : ℝ} (hk : 0 < k) (hb : 0 < b) {ξ : ℂ} (him : |ξ.im| ≤ 1 / 2)
    (hfar : 16 * k ≤ b * ‖ξ‖ ^ 2) : b / 2 * ‖ξ‖ ^ 2 ≤ ‖hC k b ξ‖ := by
  have hcosb : ‖2 * (k : ℂ) * (1 - Complex.cos ξ)‖ ≤ 8 * k := by
    rw [norm_mul, norm_mul]
    have h1 : ‖(2 : ℂ)‖ = 2 := by simp
    have h2 : ‖(k : ℂ)‖ = k := Complex.norm_of_nonneg hk.le
    have h3 : ‖1 - Complex.cos ξ‖ ≤ 4 := by
      have := norm_sub_le (1 : ℂ) (Complex.cos ξ)
      have := norm_cos_le_three him
      simp only [norm_one] at *
      linarith
    rw [h1, h2]
    nlinarith
  have hbξ : ‖(b : ℂ) * ξ ^ 2‖ = b * ‖ξ‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hb.le]
  have : ‖(b : ℂ) * ξ ^ 2‖ - ‖2 * (k : ℂ) * (1 - Complex.cos ξ)‖ ≤ ‖hC k b ξ‖ := by
    unfold hC
    have := norm_sub_norm_le ((b : ℂ) * ξ ^ 2) (2 * (k : ℂ) * (1 - Complex.cos ξ))
    rw [← norm_neg (2 * (k : ℂ) * (1 - Complex.cos ξ) - (b : ℂ) * ξ ^ 2), neg_sub]
    exact this
  rw [hbξ] at this
  nlinarith

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

theorem WHData.B_nonneg : 0 ≤ B := (norm_nonneg _).trans (W.Lp_bdd 0 (by simp; linarith [W.hσ]))

theorem WHData.norm_cN_le : ‖cN Lp‖ ≤ Real.exp B := by
  unfold cN
  rw [norm_mul, Complex.norm_I, one_mul]
  exact (norm_cexp_bounds (W.Lp_bdd 0 (by simp; linarith [W.hσ]))).1

theorem WHData.cN_ne_zero : cN Lp ≠ 0 := mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)

theorem WHData.add_I_ne_zero {ξ : ℂ} (h : -(1 / 2) ≤ ξ.im) : ξ + I ≠ 0 := by
  have := half_le_norm_add_I h
  rw [← norm_pos_iff]; linarith

/-- `‖U⁺(ξ)‖ ≤ e^{2B} / ‖ξ + i‖` for `Im ξ ≥ -σ/2`. -/
theorem WHData.Up_bdd {ξ : ℂ} (h : -(σ / 2) ≤ ξ.im) :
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

theorem WHData.Up_differentiableAt {ξ : ℂ} (h : -σ < ξ.im) : DifferentiableAt ℂ (Up Lp) ξ := by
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

theorem WHData.hC_ne_zero {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ.im ≠ 0) : hC k b ξ ≠ 0 := by
  rw [W.kd.hC_factor]
  have h1 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_zero_of_im h0)
  exact mul_ne_zero (mul_ne_zero h1 (sq_sub_ne_zero h0 ξ₁)) (W.fac ξ h).1

theorem WHData.Phi_differentiableAt {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ.im ≠ 0) :
    DifferentiableAt ℂ (Phi k b kp Lp) ξ := by
  unfold Phi
  exact (((differentiableAt_const _).mul (W.Up_differentiableAt (abs_lt.mp h).1)).neg).div
    (hC_differentiable k b ξ) (W.hC_ne_zero h h0)

/-- **`U⁻ = Φ - U⁺`** has the closed form `UmF`, analytic in the lower half plane. -/
theorem WHData.Phi_sub_Up {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ.im ≠ 0) :
    Phi k b kp Lp ξ - Up Lp ξ = UmF ξ₁ ζ₁ Lp Lm ξ := by
  have hhalf : -(1 / 2) ≤ ξ.im := by linarith [W.hσh, (abs_lt.mp h).1]
  have hI := W.add_I_ne_zero hhalf
  have h1 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_zero_of_im h0)
  have h2 := sq_sub_ne_zero h0 ξ₁
  obtain ⟨hH, hfac⟩ := W.fac ξ h
  have hCf := W.kd.hC_factor ξ
  have hGf := W.kd.gC_factor ξ
  have hC0 := W.hC_ne_zero h h0
  have hep := Complex.exp_ne_zero (Lp ξ)
  unfold gC at hGf
  -- Φ - U⁺ = -U⁺ (k_p + h)/h
  have e1 : Phi k b kp Lp ξ - Up Lp ξ = -(Up Lp ξ * ((kp : ℂ) + hC k b ξ)) / hC k b ξ := by
    unfold Phi; field_simp; ring
  rw [e1, hGf, hfac, hCf]
  unfold Up UmF
  have e2 : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by
    have : (ξ + I) * (ξ - I) = ξ ^ 2 - I ^ 2 := by ring
    rw [this, I_sq]; ring
  rw [e2]
  field_simp

omit W in
theorem line_re (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp

omit W in
theorem line_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp

theorem WHData.line_mem (x : ℝ) :
    |((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I).im| < σ ∧ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I).im ≠ 0 ∧
      -(σ / 2) ≤ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I).im := by
  have hσ := W.hσ
  rw [line_im]
  refine ⟨?_, by linarith, by linarith⟩
  rw [abs_neg, abs_of_pos (by linarith)]; linarith

theorem WHData.Phi_line_continuous :
    Continuous fun x : ℝ => Phi k b kp Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨h1, h2, -⟩ := W.line_mem x
  have hc : ContinuousAt (Phi k b kp Lp) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) :=
    (W.Phi_differentiableAt h1 h2).continuousAt
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  exact ContinuousAt.comp (g := Phi k b kp Lp) hc hl.continuousAt

theorem WHData.Up_line_continuous :
    Continuous fun x : ℝ => Up Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc : ContinuousAt (Up Lp) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) :=
    (W.Up_differentiableAt (by rw [line_im]; linarith [W.hσ])).continuousAt
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  exact ContinuousAt.comp (g := Up Lp) hc hl.continuousAt

set_option maxHeartbeats 1000000 in
/-- Decay of `Φ` on the line: `‖Φ‖ (1 + ‖ξ‖) ≤ C / (1 + x²)`. -/
theorem WHData.Phi_line_bound : ∃ CΦ : ℝ, ∀ x : ℝ,
    ‖Phi k b kp Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)‖
      * (1 + ‖(x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I‖) ≤ CΦ / (1 + x ^ 2) := by
  have hk := W.kd.hk
  have hb := W.kd.hb
  have hkp := W.kd.hkp
  have hσ := W.hσ
  have hσh := W.hσh
  set Cu : ℝ := Real.exp B * Real.exp B with hCu
  have hCu0 : 0 < Cu := by positivity
  set Q : ℝ → ℝ := fun x => ‖Phi k b kp Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)‖
      * (1 + ‖(x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I‖) * (1 + x ^ 2) with hQ
  have hQc : Continuous Q := by
    have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
    exact (W.Phi_line_continuous.norm.mul (continuous_const.add hl.norm)).mul (by fun_prop)
  set X₀ : ℝ := 1 + 16 * k / b with hX₀
  have hX₀1 : 1 ≤ X₀ := by
    have : 0 ≤ 16 * k / b := by positivity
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
    have hfar' : 16 * k ≤ b * n ^ 2 := by
      have h1 : 16 * k / b ≤ |x| := by linarith
      rw [div_le_iff₀ hb] at h1
      have h2 : |x| ≤ n ^ 2 := by nlinarith
      nlinarith
    have him : |ξ.im| ≤ 1 / 2 := by
      rw [hξ, line_im, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < σ / 4)]; linarith
    have hClow := hC_lower hk hb him hfar'
    have hUp := W.Up_bdd hm3
    have hxI : |x| ≤ ‖ξ + I‖ := by
      have := abs_re_le_norm_add_I ξ
      rwa [hξ, line_re] at this
    have hUp' : ‖Up Lp ξ‖ ≤ Cu / |x| :=
      hUp.trans (div_le_div_of_nonneg_left hCu0.le (by linarith) hxI)
    have hPhi : ‖Phi k b kp Lp ξ‖ ≤ kp * (Cu / |x|) / (b / 2 * n ^ 2) := by
      unfold Phi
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
    show ‖Phi k b kp Lp ξ‖ * (1 + n) * (1 + x ^ 2) ≤ 16 * kp * Cu / b
    calc ‖Phi k b kp Lp ξ‖ * (1 + n) * (1 + x ^ 2)
        = ‖Phi k b kp Lp ξ‖ * ((1 + n) * (1 + x ^ 2)) := by ring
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

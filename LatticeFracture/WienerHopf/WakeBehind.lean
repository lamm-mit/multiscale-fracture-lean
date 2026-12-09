/-
# The wake behind the crack tip

The transform `Φ` of the constructed profile has a double pole at `0` and simple poles at
`±ξ₁` on the real axis.  Subtracting explicit pole terms with known inverse transforms leaves
a function analytic on a strip around the real axis, whose inverse transform can be taken on
the upper edge of the strip and is exponentially small behind the tip.  Result: behind the
tip the profile is `a η + const + (waves of wavenumber ξ₁)` up to an exponentially small
remainder, with `a = -k_p / (k - b)`.
-/
import LatticeFracture.WienerHopf.WakeShift

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-! ### The pole terms -/

/-- Pole terms with explicit inverse transform. -/
noncomputable def RhatF (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) (ξ : ℂ) : ℂ :=
  a * T0 ξ + α₁ * Tc 0 ξ + β₁ * Tc ξ₁ ξ + β₂ * Tc (-ξ₁) ξ

/-- The part of the pole terms that is regular near the real axis. -/
noncomputable def SregF (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) (ξ : ℂ) : ℂ :=
  a / (ξ + I) ^ 2 + α₁ * (1 / (ξ + I) + I / (ξ + I) ^ 2)
    + β₁ * (1 / (ξ + I) + ((ξ₁ : ℂ) + I) / (ξ + I) ^ 2)
    + β₂ * (1 / (ξ + I) + (-(ξ₁ : ℂ) + I) / (ξ + I) ^ 2)

/-- The time function of the pole terms. -/
noncomputable def FwF (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) (s : ℝ) : ℂ :=
  a * F0 s + α₁ * Fc 0 s + β₁ * Fc ξ₁ s + β₂ * Fc (-ξ₁) s

theorem poles_eq (ξ₁ : ℝ) (a α₁ β₁ β₂ ξ : ℂ) :
    a / ξ ^ 2 + α₁ / ξ + β₁ / (ξ - ξ₁) + β₂ / (ξ + ξ₁)
      = RhatF ξ₁ a α₁ β₁ β₂ ξ + SregF ξ₁ a α₁ β₁ β₂ ξ := by
  unfold RhatF SregF T0 Tc
  simp only [ofReal_zero, sub_zero, ofReal_neg, sub_neg_eq_add, zero_add]
  ring

theorem SregF_differentiableAt (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) {ξ : ℂ} (h : ξ + I ≠ 0) :
    DifferentiableAt ℂ (SregF ξ₁ a α₁ β₁ β₂) ξ := by
  have h2 : (ξ + I) ^ 2 ≠ 0 := pow_ne_zero 2 h
  have d1 : DifferentiableAt ℂ (fun ξ : ℂ => ξ + I) ξ := by fun_prop
  have d2 : DifferentiableAt ℂ (fun ξ : ℂ => (ξ + I) ^ 2) ξ := by fun_prop
  have e : SregF ξ₁ a α₁ β₁ β₂ = fun ξ : ℂ =>
      (a + α₁ * I + β₁ * ((ξ₁ : ℂ) + I) + β₂ * (-(ξ₁ : ℂ) + I)) * ((ξ + I) ^ 2)⁻¹
        + (α₁ + β₁ + β₂) * (ξ + I)⁻¹ := by
    funext z; unfold SregF; ring
  rw [e]
  exact ((d2.inv h2).const_mul _).add ((d1.inv h).const_mul _)

theorem FwF_continuous (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) : Continuous (FwF ξ₁ a α₁ β₁ β₂) := by
  unfold FwF
  exact (((continuous_const.mul F0_continuous).add (continuous_const.mul (Fc_continuous 0))).add
    (continuous_const.mul (Fc_continuous ξ₁))).add (continuous_const.mul (Fc_continuous (-ξ₁)))

theorem FwF_nonpos (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) {s : ℝ} (hs : s ≤ 0) :
    FwF ξ₁ a α₁ β₁ β₂ s = a * s + α₁ * I + β₁ * (I * cexp (-(I * ξ₁ * s)))
      + β₂ * (I * cexp (-(I * (-ξ₁ : ℝ) * s))) := by
  unfold FwF F0 Fc
  rw [if_pos hs, if_pos hs, if_pos hs, if_pos hs]
  simp

theorem FwF_integrable (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) {y : ℝ} (hy : -1 < y) (hy0 : y < 0) :
    Integrable fun s : ℝ => FwF ξ₁ a α₁ β₁ β₂ s * cexp (-((y : ℂ) * s)) := by
  have h := ((((F0_integrable hy hy0).const_mul a).add ((Fc_integrable 0 hy hy0).const_mul α₁)).add
    ((Fc_integrable ξ₁ hy hy0).const_mul β₁)).add ((Fc_integrable (-ξ₁) hy hy0).const_mul β₂)
  refine h.congr (Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply]
  unfold FwF
  ring

theorem FwF_transform (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) {y : ℝ} (hy : -1 < y) (hy0 : y < 0) (x : ℝ) :
    RhatF ξ₁ a α₁ β₁ β₂ ((x : ℂ) + y * I)
      = ∫ s : ℝ, FwF ξ₁ a α₁ β₁ β₂ s * cexp (I * ((x : ℂ) + y * I) * s) := by
  have i0 := (integrable_of_weighted F0_continuous (F0_integrable hy hy0) x).const_mul a
  have i1 := (integrable_of_weighted (Fc_continuous 0) (Fc_integrable 0 hy hy0) x).const_mul α₁
  have i2 := (integrable_of_weighted (Fc_continuous ξ₁) (Fc_integrable ξ₁ hy hy0) x).const_mul β₁
  have i3 := (integrable_of_weighted (Fc_continuous (-ξ₁)) (Fc_integrable (-ξ₁) hy hy0) x).const_mul β₂
  have s1 := integral_add ((i0.add i1).add i2) i3
  have s2 := integral_add (i0.add i1) i2
  have s3 := integral_add i0 i1
  simp only [Pi.add_apply] at s1 s2
  rw [s2, s3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    ← F0_transform hy hy0 x, ← Fc_transform 0 hy hy0 x, ← Fc_transform ξ₁ hy hy0 x,
    ← Fc_transform (-ξ₁) hy hy0 x] at s1
  unfold RhatF
  rw [← s1]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  beta_reduce
  unfold FwF
  ring

/-! ### Far-field bounds -/

theorem abs_re_le_norm' (ξ : ℂ) : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ

theorem T0_far {ξ : ℂ} (him : |ξ.im| ≤ 1 / 2) (hre : 1 ≤ |ξ.re|) :
    ‖T0 ξ‖ ≤ 4 / |ξ.re| ^ 3 := by
  have hx0 : 0 < |ξ.re| := by linarith
  have h1 : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
  have h2 : |ξ.re| ≤ ‖ξ + I‖ := abs_re_le_norm_add_I ξ
  have hξ : ξ ≠ 0 := by rw [← norm_pos_iff]; linarith
  have hξI : ξ + I ≠ 0 := by rw [← norm_pos_iff]; linarith
  have e : T0 ξ = (2 * I * ξ - 1) / (ξ ^ 2 * (ξ + I) ^ 2) := by
    unfold T0
    field_simp
    linear_combination (1 : ℂ) * I_sq
  have hnum : ‖2 * I * ξ - 1‖ ≤ 4 * |ξ.re| := by
    have := norm_sub_le (2 * I * ξ) 1
    have h3 : ‖2 * I * ξ‖ = 2 * ‖ξ‖ := by simp
    have h4 := Complex.norm_le_abs_re_add_abs_im ξ
    rw [h3, norm_one] at this
    linarith
  rw [e, norm_div, norm_mul, norm_pow, norm_pow]
  have hden : |ξ.re| ^ 2 * |ξ.re| ^ 2 ≤ ‖ξ‖ ^ 2 * ‖ξ + I‖ ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hx0.le h1 2) (pow_le_pow_left₀ hx0.le h2 2) (by positivity)
      (by positivity)
  calc ‖2 * I * ξ - 1‖ / (‖ξ‖ ^ 2 * ‖ξ + I‖ ^ 2) ≤ 4 * |ξ.re| / (|ξ.re| ^ 2 * |ξ.re| ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 4 / |ξ.re| ^ 3 := by field_simp

theorem Tc_far (c : ℝ) {ξ : ℂ} (hre : 2 * |c| + 1 ≤ |ξ.re|) :
    ‖Tc c ξ‖ ≤ 2 * (|c| + 1) ^ 2 / |ξ.re| ^ 3 := by
  have hc0 := abs_nonneg c
  have hx0 : 0 < |ξ.re| := by linarith
  have h2 : |ξ.re| ≤ ‖ξ + I‖ := abs_re_le_norm_add_I ξ
  have h1 : |ξ.re| / 2 ≤ ‖ξ - c‖ := by
    have := Complex.abs_re_le_norm (ξ - c)
    simp only [sub_re, ofReal_re] at this
    have h3 := abs_sub_abs_le_abs_sub ξ.re c
    linarith
  have hξc : ξ - c ≠ 0 := by rw [← norm_pos_iff]; linarith
  have hξI : ξ + I ≠ 0 := by rw [← norm_pos_iff]; linarith
  have e : Tc c ξ = ((c : ℂ) + I) ^ 2 / ((ξ - c) * (ξ + I) ^ 2) := by
    unfold Tc
    field_simp
    ring
  have hnum : ‖((c : ℂ) + I) ^ 2‖ ≤ (|c| + 1) ^ 2 := by
    rw [norm_pow]
    have := norm_add_le (c : ℂ) I
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  rw [e, norm_div, norm_mul, norm_pow (ξ + I)]
  have hden : |ξ.re| / 2 * |ξ.re| ^ 2 ≤ ‖ξ - c‖ * ‖ξ + I‖ ^ 2 :=
    mul_le_mul h1 (pow_le_pow_left₀ hx0.le h2 2) (by positivity) (by positivity)
  calc ‖((c : ℂ) + I) ^ 2‖ / (‖ξ - c‖ * ‖ξ + I‖ ^ 2)
      ≤ (|c| + 1) ^ 2 / (|ξ.re| / 2 * |ξ.re| ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 2 * (|c| + 1) ^ 2 / |ξ.re| ^ 3 := by field_simp

theorem RhatF_far (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) {ξ : ℂ} (him : |ξ.im| ≤ 1 / 2)
    (hre : 2 * |ξ₁| + 1 ≤ |ξ.re|) :
    ‖RhatF ξ₁ a α₁ β₁ β₂ ξ‖
      ≤ (4 * ‖a‖ + 2 * ‖α₁‖ + 2 * (|ξ₁| + 1) ^ 2 * (‖β₁‖ + ‖β₂‖)) / |ξ.re| ^ 3 := by
  have hx1 : 1 ≤ |ξ.re| := by linarith [abs_nonneg ξ₁]
  have hx3 : 0 < |ξ.re| ^ 3 := by positivity
  have t0 := T0_far him hx1
  have t1 := Tc_far 0 (ξ := ξ) (by simpa using hx1)
  have t2 := Tc_far ξ₁ hre
  have t3 := Tc_far (-ξ₁) (ξ := ξ) (by rwa [abs_neg])
  rw [abs_neg] at t3
  simp only [abs_zero, zero_add, one_pow, mul_one] at t1
  unfold RhatF
  have n1 := norm_add_le (a * T0 ξ + α₁ * Tc 0 ξ + β₁ * Tc ξ₁ ξ) (β₂ * Tc (-ξ₁) ξ)
  have n2 := norm_add_le (a * T0 ξ + α₁ * Tc 0 ξ) (β₁ * Tc ξ₁ ξ)
  have n3 := norm_add_le (a * T0 ξ) (α₁ * Tc 0 ξ)
  rw [norm_mul] at n1 n2 n3
  rw [norm_mul] at n3
  have m0 := mul_le_mul_of_nonneg_left t0 (norm_nonneg a)
  have m1 := mul_le_mul_of_nonneg_left t1 (norm_nonneg α₁)
  have m2 := mul_le_mul_of_nonneg_left t2 (norm_nonneg β₁)
  have m3 := mul_le_mul_of_nonneg_left t3 (norm_nonneg β₂)
  have e : (4 * ‖a‖ + 2 * ‖α₁‖ + 2 * (|ξ₁| + 1) ^ 2 * (‖β₁‖ + ‖β₂‖)) / |ξ.re| ^ 3
      = ‖a‖ * (4 / |ξ.re| ^ 3) + ‖α₁‖ * (2 / |ξ.re| ^ 3)
        + ‖β₁‖ * (2 * (|ξ₁| + 1) ^ 2 / |ξ.re| ^ 3) + ‖β₂‖ * (2 * (|ξ₁| + 1) ^ 2 / |ξ.re| ^ 3) := by
    field_simp; ring
  rw [e]
  linarith

end LatticeFracture

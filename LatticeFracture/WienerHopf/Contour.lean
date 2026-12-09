/-
# Shifting a line of integration

`lineInt F y = ∫ F(x + i y) dx`.  For a function analytic on a closed horizontal strip and
bounded there by `K / (1 + x²)`, the line integral does not depend on the height
(`lineInt_eq`, Cauchy's theorem on rectangles and a limit).  If the function is analytic on
a half plane and bounded by `K / |ξ|²` there, the line integral vanishes
(`lineInt_eq_zero_upper`, `lineInt_eq_zero_lower`).
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology
open scoped Interval

/-- Integral of `F` along the horizontal line of height `y`. -/
noncomputable def lineInt (F : ℂ → ℂ) (y : ℝ) : ℂ := ∫ x : ℝ, F (x + y * I)

theorem integrable_bound_inv (K : ℝ) : Integrable (fun x : ℝ => K / (1 + x ^ 2)) := by
  have := (integrable_inv_one_add_sq).const_mul K
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp [div_eq_mul_inv]

theorem line_continuous {F : ℂ → ℂ} {y : ℝ} (hd : ∀ ξ : ℂ, ξ.im = y → DifferentiableAt ℂ F ξ) :
    Continuous fun x : ℝ => F (x + y * I) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h1 : ContinuousAt F ((x : ℂ) + y * I) := (hd _ (by simp)).continuousAt
  have h2 : Continuous fun x : ℝ => (x : ℂ) + y * I := by fun_prop
  exact ContinuousAt.comp (g := F) h1 h2.continuousAt

theorem line_integrable {F : ℂ → ℂ} {y K : ℝ} (hd : ∀ ξ : ℂ, ξ.im = y → DifferentiableAt ℂ F ξ)
    (hb : ∀ ξ : ℂ, ξ.im = y → ‖F ξ‖ ≤ K / (1 + ξ.re ^ 2)) :
    Integrable fun x : ℝ => F (x + y * I) := by
  refine (integrable_bound_inv K).mono' (line_continuous hd).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have := hb ((x : ℂ) + y * I) (by simp)
  simpa using this

/-- **Line shift.** -/
theorem lineInt_eq {F : ℂ → ℂ} {y₁ y₂ K : ℝ} (hy : y₁ ≤ y₂)
    (hd : ∀ ξ : ℂ, y₁ ≤ ξ.im → ξ.im ≤ y₂ → DifferentiableAt ℂ F ξ)
    (hb : ∀ ξ : ℂ, y₁ ≤ ξ.im → ξ.im ≤ y₂ → ‖F ξ‖ ≤ K / (1 + ξ.re ^ 2)) :
    lineInt F y₁ = lineInt F y₂ := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb (y₁ * I) (by simp) (by simpa using hy))
    simpa using this
  have i1 : Integrable fun x : ℝ => F (x + y₁ * I) :=
    line_integrable (fun ξ h => hd ξ h.ge (h ▸ hy)) (fun ξ h => hb ξ h.ge (h ▸ hy))
  have i2 : Integrable fun x : ℝ => F (x + y₂ * I) :=
    line_integrable (fun ξ h => hd ξ (h ▸ hy) h.le) (fun ξ h => hb ξ (h ▸ hy) h.le)
  -- Cauchy on rectangles
  have rect : ∀ X : ℝ, 0 ≤ X →
      (∫ x in (-X)..X, F (x + y₁ * I)) - (∫ x in (-X)..X, F (x + y₂ * I))
        + I • (∫ y in y₁..y₂, F (X + y * I)) - I • (∫ y in y₁..y₂, F (-X + y * I)) = 0 := by
    intro X hX
    have H : DifferentiableOn ℂ F ([[(-X : ℝ), X]] ×ℂ [[y₁, y₂]]) := by
      intro ξ hξ
      have him : ξ.im ∈ [[y₁, y₂]] := hξ.2
      rw [uIcc_of_le hy] at him
      exact (hd ξ him.1 him.2).differentiableWithinAt
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((-X : ℝ) + y₁ * I) ((X : ℝ) + y₂ * I) (by simpa using H)
    simpa using this
  have side : ∀ (s : ℝ) (X : ℝ), |s| = 1 → 0 ≤ X →
      ‖∫ y in y₁..y₂, F ((s * X : ℝ) + y * I)‖ ≤ K / (1 + X ^ 2) * |y₂ - y₁| := by
    intro s X hs hX
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy' => ?_
    rw [uIoc_of_le hy] at hy'
    have := hb ((s * X : ℝ) + y * I) (by simpa using hy'.1.le) (by simpa using hy'.2)
    have e : (((s * X : ℝ) : ℂ) + y * I).re ^ 2 = X ^ 2 := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      rw [mul_pow, ← sq_abs s, hs]; ring
    rwa [e] at this
  have hside0 : Tendsto (fun X : ℝ => K / (1 + X ^ 2) * |y₂ - y₁|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℝ => 1 + X ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num))
    have := (h1.inv_tendsto_atTop.const_mul K).mul_const |y₂ - y₁|
    simpa [div_eq_mul_inv] using this
  have t3 : Tendsto (fun X : ℝ => ∫ y in y₁..y₂, F ((X : ℝ) + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hside0
    filter_upwards [eventually_ge_atTop 0] with X hX
    have := side 1 X (by simp) hX
    simpa using this
  have t4 : Tendsto (fun X : ℝ => ∫ y in y₁..y₂, F (-(X : ℝ) + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hside0
    filter_upwards [eventually_ge_atTop 0] with X hX
    have := side (-1) X (by simp) hX
    simpa using this
  have t1 : Tendsto (fun X : ℝ => ∫ x in (-X)..X, F (x + y₁ * I)) atTop
      (𝓝 (∫ x : ℝ, F (x + y₁ * I))) :=
    intervalIntegral_tendsto_integral i1 tendsto_neg_atTop_atBot tendsto_id
  have t2 : Tendsto (fun X : ℝ => ∫ x in (-X)..X, F (x + y₂ * I)) atTop
      (𝓝 (∫ x : ℝ, F (x + y₂ * I))) :=
    intervalIntegral_tendsto_integral i2 tendsto_neg_atTop_atBot tendsto_id
  have tall := ((t1.sub t2).add (t3.const_smul I)).sub (t4.const_smul I)
  have hzero : Tendsto (fun X : ℝ => (∫ x in (-X)..X, F (x + y₁ * I))
      - (∫ x in (-X)..X, F (x + y₂ * I))
      + I • (∫ y in y₁..y₂, F (X + y * I)) - I • (∫ y in y₁..y₂, F (-X + y * I))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with X hX
    exact (rect X hX).symm
  have := tendsto_nhds_unique tall hzero
  simp only [smul_zero, add_zero, sub_zero] at this
  unfold lineInt
  exact sub_eq_zero.mp this

/-- **Shift to `+i∞`.** -/
theorem lineInt_eq_zero_upper {F : ℂ → ℂ} {y₀ K : ℝ} (hy₀ : 0 < y₀)
    (hd : ∀ ξ : ℂ, y₀ ≤ ξ.im → DifferentiableAt ℂ F ξ)
    (hb : ∀ ξ : ℂ, y₀ ≤ ξ.im → ‖F ξ‖ ≤ K / (ξ.re ^ 2 + ξ.im ^ 2)) :
    lineInt F y₀ = 0 := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb (y₀ * I) (by simp))
    have h2 : 0 < (y₀ * I : ℂ).re ^ 2 + (y₀ * I : ℂ).im ^ 2 := by simp; positivity
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr h2))
  set c : ℝ := min 1 (y₀ ^ 2) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hb' : ∀ ξ : ℂ, y₀ ≤ ξ.im → ‖F ξ‖ ≤ (K / c) / (1 + ξ.re ^ 2) := by
    intro ξ hξ
    refine (hb ξ hξ).trans ?_
    rw [div_div]
    have h1 : y₀ ^ 2 ≤ ξ.im ^ 2 := by nlinarith
    have h2 : c * (1 + ξ.re ^ 2) ≤ ξ.re ^ 2 + ξ.im ^ 2 := by
      have hc1 : c ≤ 1 := min_le_left _ _
      have hc2 : c ≤ y₀ ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg ξ.re]
    exact div_le_div_of_nonneg_left hK (by positivity) h2
  have hconst : ∀ y : ℝ, y₀ ≤ y → lineInt F y = lineInt F y₀ := fun y hy =>
    (lineInt_eq hy (fun ξ h1 _ => hd ξ h1) (fun ξ h1 _ => hb' ξ h1)).symm
  have hlim : Tendsto (fun y : ℝ => lineInt F y) atTop (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    unfold lineInt
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => (K / c) / (1 + x ^ 2))
      ?_ ?_ (integrable_bound_inv _) ?_
    · filter_upwards [eventually_ge_atTop y₀] with y hy
      exact (line_continuous fun ξ h => hd ξ (h ▸ hy)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop y₀] with y hy
      refine Eventually.of_forall fun x => ?_
      have := hb' ((x : ℂ) + y * I) (by simpa using hy)
      simpa using this
    · refine Eventually.of_forall fun x => ?_
      refine squeeze_zero_norm' (a := fun y : ℝ => K / y ^ 2) ?_ ?_
      · filter_upwards [eventually_ge_atTop y₀] with y hy
        have hy0 : 0 < y := hy₀.trans_le hy
        have := hb ((x : ℂ) + y * I) (by simpa using hy)
        refine this.trans ?_
        apply div_le_div_of_nonneg_left hK (by positivity)
        simp
        nlinarith [sq_nonneg x]
      · have h1 : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
        have := h1.inv_tendsto_atTop.const_mul K
        simpa [div_eq_mul_inv] using this
  rw [integral_zero] at hlim
  have h2 : Tendsto (fun y : ℝ => lineInt F y) atTop (𝓝 (lineInt F y₀)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop y₀] with y hy
    exact (hconst y hy).symm
  exact tendsto_nhds_unique h2 hlim

/-- **Shift to `-i∞`.** -/
theorem lineInt_eq_zero_lower {F : ℂ → ℂ} {y₀ K : ℝ} (hy₀ : 0 < y₀)
    (hd : ∀ ξ : ℂ, ξ.im ≤ -y₀ → DifferentiableAt ℂ F ξ)
    (hb : ∀ ξ : ℂ, ξ.im ≤ -y₀ → ‖F ξ‖ ≤ K / (ξ.re ^ 2 + ξ.im ^ 2)) :
    lineInt F (-y₀) = 0 := by
  have h := lineInt_eq_zero_upper (F := fun ξ => F (-ξ)) (K := K) hy₀
    (fun ξ hξ => by
      have h1 : DifferentiableAt ℂ F (-ξ) := hd (-ξ) (by simpa using hξ)
      exact DifferentiableAt.comp (g := F) (f := fun ξ : ℂ => -ξ) ξ h1 (by fun_prop))
    (fun ξ hξ => by
      have := hb (-ξ) (by simpa using hξ)
      simpa using this)
  unfold lineInt at h ⊢
  rw [← integral_neg_eq_self]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  show F (((-x : ℝ) : ℂ) + ((-y₀ : ℝ) : ℂ) * I) = F (-((x : ℂ) + (y₀ : ℂ) * I))
  congr 1
  push_cast
  ring

end LatticeFracture

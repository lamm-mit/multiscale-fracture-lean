/-
# Fourier inversion in the conventions of this development

Forward transform `∫ f(s) e^{i x s} ds`, inverse `(1/2π) ∫ F(x) e^{-i x s} dx`.  Both
statements are Mathlib's Fourier inversion theorem after a change of variables.
-/
import Mathlib.Analysis.Fourier.Inversion

namespace LatticeFracture

open Complex MeasureTheory Real FourierTransform

/-- If `g(s) = (1/2π) ∫ f(x) e^{-i x s} dx` is integrable (and `f` is continuous and
integrable), then `f(x) = ∫ g(s) e^{i x s} ds`. -/
theorem fourier_inversion {f g : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hg : ∀ s : ℝ, g s = 1 / (2 * π) * ∫ x : ℝ, f x * cexp (-(I * x * s)))
    (hgi : Integrable g) (x : ℝ) : f x = ∫ s : ℝ, g s * cexp (I * x * s) := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have hπc : (2 * π : ℂ) ≠ 0 := by exact_mod_cast hπ
  have hF : ∀ t : ℝ, 𝓕 f t = 2 * π * g (2 * π * t) := by
    intro t
    rw [Real.fourier_real_eq_integral_exp_smul, hg]
    rw [← mul_assoc, mul_one_div_cancel hπc, one_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have hFi : Integrable (𝓕 f) := by
    have h1 : Integrable fun t : ℝ => (2 * π : ℂ) * g (2 * π * t) :=
      (hgi.comp_mul_left' hπ).const_mul _
    exact h1.congr (Filter.Eventually.of_forall fun t => (hF t).symm)
  have hinv := hi.fourierInv_fourier_eq hFi (hc.continuousAt (x := x))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  rw [← hinv]
  have h2 := Measure.integral_comp_mul_left (fun s : ℝ => g s * cexp (I * x * s)) (2 * π)
  have h3 : (∫ s : ℝ, g s * cexp (I * x * s))
      = (2 * π : ℝ) • ∫ t : ℝ, g (2 * π * t) * cexp (I * x * ((2 * π * t : ℝ) : ℂ)) := by
    rw [h2, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹), smul_smul,
      mul_inv_cancel₀ hπ, one_smul]
  rw [h3, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, real_smul]
  rw [hF]
  have e : cexp (((-2 * π * t * -x : ℝ) : ℂ) * I) = cexp (I * x * ((2 * π * t : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [e]
  push_cast; ring

/-- If `F(x) = ∫ f(s) e^{i x s} ds` is integrable (and `f` is continuous and integrable),
then `f(s) = (1/2π) ∫ F(x) e^{-i x s} dx`. -/
theorem fourier_inversion' {f F : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hF : ∀ x : ℝ, F x = ∫ s : ℝ, f s * cexp (I * x * s)) (hFi : Integrable F) (s : ℝ) :
    f s = 1 / (2 * π) * ∫ x : ℝ, F x * cexp (-(I * x * s)) := by
  have hπc : (2 * π : ℂ) ≠ 0 := by
    have : (2 * π : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hg : ∀ t : ℝ, 1 / (2 * π) * F t
      = 1 / (2 * π) * ∫ x : ℝ, f (-x) * cexp (-(I * x * t)) := by
    intro t
    have e1 : (∫ u : ℝ, f u * cexp (I * t * u)) = ∫ v : ℝ, f (-v) * cexp (-(I * v * t)) := by
      rw [← integral_neg_eq_self (fun u : ℝ => f u * cexp (I * t * u))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      beta_reduce
      congr 2; push_cast; ring
    rw [hF, e1]
  have h := fourier_inversion (f := fun x => f (-x)) (g := fun t => 1 / (2 * π) * F t)
    (hc.comp continuous_neg) hi.comp_neg hg (hFi.const_mul _) (-s)
  beta_reduce at h
  rw [neg_neg] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  beta_reduce
  rw [mul_assoc]
  congr 3; push_cast; ring

end LatticeFracture

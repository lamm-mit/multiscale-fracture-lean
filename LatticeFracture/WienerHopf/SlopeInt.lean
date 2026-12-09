/-
# Divided differences as integrals

For a function `g` the weighted mean `slopeInt j g p x = ∫₀¹ θʲ g(p + θ(x - p)) dθ` satisfies

* `slopeInt 0 f' p x · (x - p) = f x - f p`  (the divided difference of `f` at `p, x`),
* `d/dx slopeInt j g p x = slopeInt (j+1) g' p x`,
* `|slopeInt j g p x| ≤ M/(j+1)` if `|g| ≤ M` between `p` and `x`.

So divided differences, and their derivatives with respect to a node, are controlled by
bounds on derivatives, also at coinciding nodes.
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LatticeFracture

open MeasureTheory Set Filter Topology intervalIntegral

/-- `∫₀¹ θʲ g(p + θ(x - p)) dθ`. -/
noncomputable def slopeInt (j : ℕ) (g : ℝ → ℝ) (p x : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, θ ^ j * g (p + θ * (x - p))

theorem seg_mem {p x θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : p + θ * (x - p) ∈ uIcc p x := by
  rw [mem_uIcc]
  rcases le_total p x with h | h
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith

theorem slopeInt_integrand_continuous (j : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (p x : ℝ) :
    Continuous fun θ : ℝ => θ ^ j * g (p + θ * (x - p)) := by fun_prop

theorem slopeInt_hasDerivAt (j : ℕ) {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hc : Continuous g') (p x : ℝ) :
    HasDerivAt (slopeInt j g p) (slopeInt (j + 1) g' p x) x := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = |x - p| + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := p - R) (b := p + R)).exists_bound_of_continuousOn
    hc.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun y θ => θ ^ j * g (p + θ * (y - p)))
    (F' := fun y θ => θ ^ (j + 1) * g' (p + θ * (y - p)))
    (x₀ := x) (s := Metric.ball x 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y =>
      (slopeInt_integrand_continuous j hgc p y).aestronglyMeasurable)
    ((slopeInt_integrand_continuous j hgc p x).intervalIntegrable _ _)
    (slopeInt_integrand_continuous (j + 1) hc p x).aestronglyMeasurable
    (Eventually.of_forall fun θ hθ y hy => ?_)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ y _ => ?_)
  · exact key.2
  · rw [uIoc_of_le zero_le_one] at hθ
    have hy' : |y - x| < 1 := by
      have := Metric.mem_ball.mp hy
      rwa [Real.dist_eq] at this
    have hmem : p + θ * (y - p) ∈ Icc (p - R) (p + R) := by
      have h1 : |y - p| ≤ R := by
        rw [hR]
        calc |y - p| = |(y - x) + (x - p)| := by ring_nf
          _ ≤ |y - x| + |x - p| := abs_add_le _ _
          _ ≤ |x - p| + 1 := by linarith
      have h2 := abs_le.mp h1
      constructor <;> nlinarith [hθ.1, hθ.2]
    have h3 := hC _ hmem
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hθ.1.le]
    calc θ ^ (j + 1) * ‖g' (p + θ * (y - p))‖ ≤ 1 * C :=
          mul_le_mul (pow_le_one₀ hθ.1.le hθ.2) h3 (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  · have h1 : HasDerivAt (fun y : ℝ => p + θ * (y - p)) θ y := by
      have := ((hasDerivAt_id y).sub_const p).const_mul θ
      simpa using this.const_add p
    have h2 : HasDerivAt (fun y : ℝ => g (p + θ * (y - p))) (g' (p + θ * (y - p)) * θ) y :=
      HasDerivAt.comp (h₂ := g) (h := fun y : ℝ => p + θ * (y - p)) y (hg _) h1
    have h3 := h2.const_mul (θ ^ j)
    refine h3.congr_deriv ?_
    ring

theorem integral_pow_unit (j : ℕ) : ∫ θ in (0 : ℝ)..1, θ ^ j = 1 / ((j : ℝ) + 1) := by
  rw [integral_pow]; simp

theorem slopeInt_le (j : ℕ) {g : ℝ → ℝ} (hg : Continuous g) {p x M : ℝ}
    (h : ∀ y ∈ uIcc p x, g y ≤ M) : slopeInt j g p x ≤ M / ((j : ℝ) + 1) := by
  have h1 : slopeInt j g p x ≤ ∫ θ in (0 : ℝ)..1, θ ^ j * M := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((slopeInt_integrand_continuous j hg p x).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ => θ ^ j * M).intervalIntegrable _ _) fun θ hθ => ?_
    exact mul_le_mul_of_nonneg_left (h _ (seg_mem hθ.1 hθ.2)) (pow_nonneg hθ.1 j)
  rw [intervalIntegral.integral_mul_const, integral_pow_unit] at h1
  calc slopeInt j g p x ≤ 1 / ((j : ℝ) + 1) * M := h1
    _ = M / ((j : ℝ) + 1) := by ring

theorem slopeInt_ge (j : ℕ) {g : ℝ → ℝ} (hg : Continuous g) {p x m : ℝ}
    (h : ∀ y ∈ uIcc p x, m ≤ g y) : m / ((j : ℝ) + 1) ≤ slopeInt j g p x := by
  have h1 : (∫ θ in (0 : ℝ)..1, θ ^ j * m) ≤ slopeInt j g p x := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun θ : ℝ => θ ^ j * m).intervalIntegrable _ _)
      ((slopeInt_integrand_continuous j hg p x).intervalIntegrable _ _) fun θ hθ => ?_
    exact mul_le_mul_of_nonneg_left (h _ (seg_mem hθ.1 hθ.2)) (pow_nonneg hθ.1 j)
  rw [intervalIntegral.integral_mul_const, integral_pow_unit] at h1
  calc m / ((j : ℝ) + 1) = 1 / ((j : ℝ) + 1) * m := by ring
    _ ≤ slopeInt j g p x := h1

theorem slopeInt_abs_le (j : ℕ) {g : ℝ → ℝ} (hg : Continuous g) {p x M : ℝ}
    (h : ∀ y ∈ uIcc p x, |g y| ≤ M) : |slopeInt j g p x| ≤ M / ((j : ℝ) + 1) := by
  rw [abs_le]
  constructor
  · have := slopeInt_ge j hg (m := -M) fun y hy => (abs_le.mp (h y hy)).1
    rw [neg_div] at this; exact this
  · exact slopeInt_le j hg fun y hy => (abs_le.mp (h y hy)).2

/-- The divided difference identity. -/
theorem slopeInt_zero_mul {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    (p x : ℝ) : slopeInt 0 f' p x * (x - p) = f x - f p := by
  unfold slopeInt
  have h1 : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ : ℝ => f (p + θ * (x - p)))
      (f' (p + θ * (x - p)) * (x - p)) θ := by
    intro θ _
    have h2 : HasDerivAt (fun θ : ℝ => p + θ * (x - p)) (x - p) θ := by
      have := (hasDerivAt_id θ).mul_const (x - p)
      simpa using this.const_add p
    exact HasDerivAt.comp (h₂ := f) (h := fun θ : ℝ => p + θ * (x - p)) θ (hf _) h2
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    ((by fun_prop : Continuous fun θ : ℝ => f' (p + θ * (x - p)) * (x - p)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at h3
  simp only [pow_zero, one_mul]
  rw [h3]
  simp

theorem slopeInt_continuous (j : ℕ) {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hc : Continuous g') (p : ℝ) : Continuous (slopeInt j g p) :=
  continuous_iff_continuousAt.mpr fun x => (slopeInt_hasDerivAt j hg hc p x).continuousAt

end LatticeFracture

/-
# Dependence of the window integrals on the wave number and on the frequency

The coefficient integrals are evaluated at reference parameters; the change with the true
parameters is bounded here: the wave `cos(θ - ξ t)` is Lipschitz in `(θ, ξ)`, and the window
companion changes with the frequency by at most `|ω₀² - ω²| sup|v₀| (1 - cos(ω(x - a)))/ω²`
(comparison of driven oscillators).
-/
import LatticeFracture.Fracture.GreenRemBound
import LatticeFracture.Fracture.WindowCompanion
import LatticeFracture.Fracture.BoundSystem

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real intervalIntegral

/-- **The wave integral is Lipschitz in phase and wave number.** -/
theorem wave_lipschitz {K : ℝ → ℝ} (hK : Continuous K) {a b : ℝ} (hab : a ≤ b) (θ ξ θ₀ ξ₀ : ℝ) :
    |(∫ t in a..b, K t * cos (θ - ξ * t)) - ∫ t in a..b, K t * cos (θ₀ - ξ₀ * t)|
      ≤ ∫ t in a..b, |K t| * |(θ - θ₀) - (ξ - ξ₀) * t| := by
  have i1 : IntervalIntegrable (fun t => K t * cos (θ - ξ * t)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t => K t * cos (θ₀ - ξ₀ * t)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_sub i1 i2]
  have key := abs_integral_mul_le (f := K) (D := fun t => cos (θ - ξ * t) - cos (θ₀ - ξ₀ * t))
    (wt := fun t => |(θ - θ₀) - (ξ - ξ₀) * t|) (u := a) (v := b) (δ := 1) hab hK
    (by fun_prop) (by fun_prop) (fun t _ _ => by
      have h := abs_cos_sub_cos_le (θ - ξ * t) (θ₀ - ξ₀ * t)
      rw [one_mul]
      refine le_trans h (le_of_eq ?_)
      congr 1; ring)
  rw [one_mul] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  ring

/-- **A driven oscillator starting at rest is bounded by the response to a constant drive.** -/
theorem osc_abs_le {v v1 v2 : ℝ → ℝ} {a x ω M : ℝ} (hω : 0 < ω) (hax : a ≤ x)
    (hx : ω * (x - a) ≤ π)
    (hv : ∀ t, HasDerivAt v (v1 t) t) (hv1 : ∀ t, HasDerivAt v1 (v2 t) t)
    (hv0 : v a = 0) (hv10 : v1 a = 0)
    (hf : ∀ t, a ≤ t → t ≤ x → |v2 t + ω ^ 2 * v t| ≤ M) :
    |v x| ≤ M * ((1 - cos (ω * (x - a))) / ω ^ 2) := by
  have harg : ∀ s : ℝ, HasDerivAt (fun t : ℝ => ω * (t - a)) ω s := fun s => by
    simpa using ((hasDerivAt_id s).sub_const a).const_mul ω
  have hw : ∀ t, HasDerivAt (fun t : ℝ => (1 - cos (ω * (t - a))) / ω ^ 2)
      (sin (ω * (t - a)) / ω) t := fun t => by
    have h := (((hasDerivAt_cos _).comp t (harg t)).const_sub 1).div_const (ω ^ 2)
    refine h.congr_deriv ?_
    field_simp
  have hw1 : ∀ t, HasDerivAt (fun t : ℝ => sin (ω * (t - a)) / ω) (cos (ω * (t - a))) t :=
    fun t => by
    have h := ((hasDerivAt_sin _).comp t (harg t)).div_const ω
    refine h.congr_deriv ?_
    field_simp
  have hode : ∀ t, cos (ω * (t - a)) + ω ^ 2 * ((1 - cos (ω * (t - a))) / ω ^ 2) = 1 := fun t => by
    field_simp; ring
  have hp := osc_nonneg (v := fun t => M * ((1 - cos (ω * (t - a))) / ω ^ 2) - v t)
    (v1 := fun t => M * (sin (ω * (t - a)) / ω) - v1 t)
    (v2 := fun t => M * cos (ω * (t - a)) - v2 t) hω hax hx
    (fun t => ((hw t).const_mul M).sub (hv t)) (fun t => ((hw1 t).const_mul M).sub (hv1 t))
    (by simp [hv0]) (by simp [hv10]) (fun t h1 h2 => by
      have := (abs_le.mp (hf t h1 h2)).2
      have e2 : M * cos (ω * (t - a)) - v2 t + ω ^ 2 * (M * ((1 - cos (ω * (t - a))) / ω ^ 2) - v t)
          = M - (v2 t + ω ^ 2 * v t) := by linear_combination M * hode t
      linarith [e2])
  have hm := osc_nonneg (v := fun t => M * ((1 - cos (ω * (t - a))) / ω ^ 2) + v t)
    (v1 := fun t => M * (sin (ω * (t - a)) / ω) + v1 t)
    (v2 := fun t => M * cos (ω * (t - a)) + v2 t) hω hax hx
    (fun t => ((hw t).const_mul M).add (hv t)) (fun t => ((hw1 t).const_mul M).add (hv1 t))
    (by simp [hv0]) (by simp [hv10]) (fun t h1 h2 => by
      have := (abs_le.mp (hf t h1 h2)).1
      have e2 : M * cos (ω * (t - a)) + v2 t + ω ^ 2 * (M * ((1 - cos (ω * (t - a))) / ω ^ 2) + v t)
          = M + (v2 t + ω ^ 2 * v t) := by linear_combination M * hode t
      linarith [e2])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The window companion is Lipschitz in the frequency.** -/
theorem compV_lipschitz {k b b₀ ω ω₀ a x V : ℝ} {ψ ψ1 ψ2 ψ3 : ℝ → ℝ} (hk : k ≠ 0)
    (hω : 0 < ω) (hω₀ : ω₀ ≠ 0) (hωb : ω ^ 2 * b = k) (hωb₀ : ω₀ ^ 2 * b₀ = k)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x)
    (hax : a ≤ x) (hx : ω * (x - a) ≤ π)
    (hV : ∀ t, a ≤ t → t ≤ x → |compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t| ≤ V) :
    |compV k b ω a ψ ψ1 ψ2 ψ3 x - compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 x|
      ≤ |ω₀ ^ 2 - ω ^ 2| * V * ((1 - cos (ω * (x - a))) / ω ^ 2) := by
  have hb : b ≠ 0 := by rintro rfl; exact hk (by rw [← hωb]; ring)
  have hb₀ : b₀ ≠ 0 := by rintro rfl; exact hk (by rw [← hωb₀]; ring)
  have ode : ∀ (b ω : ℝ), b ≠ 0 → ω ≠ 0 → ω ^ 2 * b = k → ∀ t,
      compV2 k b ω a ψ ψ1 ψ2 ψ3 t = ψ (t + 1) - ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 t := by
    intro b ω hb hω hωb t
    have h := compV_ode (a := a) (ψ := ψ) (ψ1 := ψ1) (ψ2 := ψ2) (ψ3 := ψ3) hk hω hωb t
    have h' : b * compV2 k b ω a ψ ψ1 ψ2 ψ3 t
        = b * (ψ (t + 1) - ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 t) := by
      linear_combination h + compV k b ω a ψ ψ1 ψ2 ψ3 t * hωb
    exact mul_left_cancel₀ hb h'
  refine osc_abs_le (v := fun t => compV k b ω a ψ ψ1 ψ2 ψ3 t - compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t)
    (v1 := fun t => compV1 k b ω a ψ ψ1 ψ2 ψ3 t - compV1 k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t)
    (v2 := fun t => compV2 k b ω a ψ ψ1 ψ2 ψ3 t - compV2 k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t)
    hω hax hx
    (fun t => (compV_hasDerivAt hω.ne' hψ hψ2 t).sub (compV_hasDerivAt hω₀ hψ hψ2 t))
    (fun t => (compV1_hasDerivAt hψ1 hψ3 t).sub (compV1_hasDerivAt hψ1 hψ3 t))
    (by simp [compV_start]) (by simp [compV1_start]) (fun t h1 h2 => ?_)
  rw [ode b ω hb hω.ne' hωb t, ode b₀ ω₀ hb₀ hω₀ hωb₀ t]
  have e : ψ (t + 1) - ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 t
        - (ψ (t + 1) - ω₀ ^ 2 * compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t)
        + ω ^ 2 * (compV k b ω a ψ ψ1 ψ2 ψ3 t - compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t)
      = (ω₀ ^ 2 - ω ^ 2) * compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t := by ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left (hV t h1 h2) (abs_nonneg _)

/-- The velocity of a driven oscillator starting at rest. -/
theorem osc_deriv_abs_le {v v1 v2 : ℝ → ℝ} {a x ω M : ℝ} (hω : 0 < ω) (hax : a ≤ x)
    (hx : ω * (x - a) ≤ π)
    (hv : ∀ t, HasDerivAt v (v1 t) t) (hv1 : ∀ t, HasDerivAt v1 (v2 t) t)
    (hv0 : v a = 0) (hv10 : v1 a = 0)
    (hf : ∀ t, a ≤ t → t ≤ x → |v2 t + ω ^ 2 * v t| ≤ M) :
    |v1 x| ≤ M * (1 + ω ^ 2 * (x - a) ^ 2 / 2) * (x - a) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf a le_rfl hax)
  have hbound : ∀ t ∈ Ico a x, ‖v2 t‖ ≤ M * (1 + ω ^ 2 * (x - a) ^ 2 / 2) := by
    intro t ht
    have h1 := hf t ht.1 ht.2.le
    have h2 := osc_abs_le (x := t) hω ht.1
      (le_trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hω.le) hx) hv hv1 hv0 hv10
      (fun s hs1 hs2 => hf s hs1 (hs2.trans ht.2.le))
    have h3 := Real.one_sub_sq_div_two_le_cos (x := ω * (t - a))
    have h4 : (1 - cos (ω * (t - a))) / ω ^ 2 ≤ (x - a) ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (t - a) ^ 2 ≤ (x - a) ^ 2 := by nlinarith [ht.1, ht.2]
      nlinarith [sq_nonneg ω]
    have h5 : |v t| ≤ M * ((x - a) ^ 2 / 2) := h2.trans (mul_le_mul_of_nonneg_left h4 hM)
    rw [Real.norm_eq_abs]
    have e : v2 t = (v2 t + ω ^ 2 * v t) - ω ^ 2 * v t := by ring
    rw [e]
    have h6 : |ω ^ 2 * v t| ≤ ω ^ 2 * (M * ((x - a) ^ 2 / 2)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ω)]
      exact mul_le_mul_of_nonneg_left h5 (sq_nonneg ω)
    calc |v2 t + ω ^ 2 * v t - ω ^ 2 * v t| ≤ |v2 t + ω ^ 2 * v t| + |ω ^ 2 * v t| := abs_sub _ _
      _ ≤ M + ω ^ 2 * (M * ((x - a) ^ 2 / 2)) := add_le_add h1 h6
      _ = M * (1 + ω ^ 2 * (x - a) ^ 2 / 2) := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := v1) (f' := v2) (a := a) (b := x)
    (fun t _ => (hv1 t).hasDerivWithinAt) hbound x ⟨hax, le_rfl⟩
  rw [hv10, sub_zero, Real.norm_eq_abs] at key
  exact key

/-- **The slope of the window companion is Lipschitz in the frequency.** -/
theorem compV1_lipschitz {k b b₀ ω ω₀ a x V : ℝ} {ψ ψ1 ψ2 ψ3 : ℝ → ℝ} (hk : k ≠ 0)
    (hω : 0 < ω) (hω₀ : ω₀ ≠ 0) (hωb : ω ^ 2 * b = k) (hωb₀ : ω₀ ^ 2 * b₀ = k)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x)
    (hax : a ≤ x) (hx : ω * (x - a) ≤ π)
    (hV : ∀ t, a ≤ t → t ≤ x → |compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t| ≤ V) :
    |compV1 k b ω a ψ ψ1 ψ2 ψ3 x - compV1 k b₀ ω₀ a ψ ψ1 ψ2 ψ3 x|
      ≤ |ω₀ ^ 2 - ω ^ 2| * V * (1 + ω ^ 2 * (x - a) ^ 2 / 2) * (x - a) := by
  have hb : b ≠ 0 := by rintro rfl; exact hk (by rw [← hωb]; ring)
  have hb₀ : b₀ ≠ 0 := by rintro rfl; exact hk (by rw [← hωb₀]; ring)
  have ode : ∀ (b ω : ℝ), b ≠ 0 → ω ≠ 0 → ω ^ 2 * b = k → ∀ t,
      compV2 k b ω a ψ ψ1 ψ2 ψ3 t = ψ (t + 1) - ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 t := by
    intro b ω hb hω hωb t
    have h := compV_ode (a := a) (ψ := ψ) (ψ1 := ψ1) (ψ2 := ψ2) (ψ3 := ψ3) hk hω hωb t
    have h' : b * compV2 k b ω a ψ ψ1 ψ2 ψ3 t
        = b * (ψ (t + 1) - ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 t) := by
      linear_combination h + compV k b ω a ψ ψ1 ψ2 ψ3 t * hωb
    exact mul_left_cancel₀ hb h'
  refine osc_deriv_abs_le
    (v := fun t => compV k b ω a ψ ψ1 ψ2 ψ3 t - compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t)
    (v1 := fun t => compV1 k b ω a ψ ψ1 ψ2 ψ3 t - compV1 k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t)
    (v2 := fun t => compV2 k b ω a ψ ψ1 ψ2 ψ3 t - compV2 k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t)
    hω hax hx
    (fun t => (compV_hasDerivAt hω.ne' hψ hψ2 t).sub (compV_hasDerivAt hω₀ hψ hψ2 t))
    (fun t => (compV1_hasDerivAt hψ1 hψ3 t).sub (compV1_hasDerivAt hψ1 hψ3 t))
    (by simp [compV_start]) (by simp [compV1_start]) (fun t h1 h2 => ?_)
  rw [ode b ω hb hω.ne' hωb t, ode b₀ ω₀ hb₀ hω₀ hωb₀ t]
  have e : ψ (t + 1) - ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 t
        - (ψ (t + 1) - ω₀ ^ 2 * compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t)
        + ω ^ 2 * (compV k b ω a ψ ψ1 ψ2 ψ3 t - compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t)
      = (ω₀ ^ 2 - ω ^ 2) * compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t := by ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left (hV t h1 h2) (abs_nonneg _)

end LatticeFracture

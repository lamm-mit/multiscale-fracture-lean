/-
# Integrals of the window kernels against the wave

The strain of the harmonic crack behind the tip is a constant plus `cos(θ - ξ t)`.  Two
integrations by parts turn the integral of a function with known second derivative against
this wave into boundary terms.  For the window companion `v` (`v'' = ψ(· + 1) - ω² v`) and
for `sin(ω(t - a))` this gives closed forms with the factor `ω² - ξ²`.
-/
import LatticeFracture.Fracture.CubicTest

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real intervalIntegral

/-- Boundary term of the double integration by parts. -/
noncomputable def waveG (θ ξ : ℝ) (f f1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  f1 t * cos (θ - ξ * t) - ξ * f t * sin (θ - ξ * t)

/-- **Two integrations by parts against the wave.** -/
theorem cos_ibp {f f1 f2 : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x, HasDerivAt f1 (f2 x) x) (hf2 : Continuous f2) (θ ξ a b : ℝ) :
    ∫ t in a..b, (f2 t + ξ ^ 2 * f t) * cos (θ - ξ * t)
      = waveG θ ξ f f1 b - waveG θ ξ f f1 a := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have harg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => θ - ξ * t) (-ξ) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul ξ).const_sub θ
  have hd : ∀ t : ℝ, HasDerivAt (waveG θ ξ f f1)
      ((f2 t + ξ ^ 2 * f t) * cos (θ - ξ * t)) t := fun t => by
    have hc : HasDerivAt (fun t : ℝ => cos (θ - ξ * t)) (-sin (θ - ξ * t) * (-ξ)) t :=
      (hasDerivAt_cos _).comp t (harg t)
    have hs : HasDerivAt (fun t : ℝ => sin (θ - ξ * t)) (cos (θ - ξ * t) * (-ξ)) t :=
      (hasDerivAt_sin _).comp t (harg t)
    have h1 := ((hf1 t).mul hc).sub (((hf t).const_mul ξ).mul hs)
    refine h1.congr_deriv ?_
    ring
  refine integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ?_
  exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- A function with vanishing fourth derivative against the wave. -/
theorem cos_ibp4 {f f1 f2 f3 : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x, HasDerivAt f1 (f2 x) x) (hf2 : ∀ x, HasDerivAt f2 (f3 x) x)
    (hf3 : ∀ x, HasDerivAt f3 0 x) (θ ξ a b : ℝ) :
    ξ ^ 4 * ∫ t in a..b, f t * cos (θ - ξ * t)
      = ξ ^ 2 * (waveG θ ξ f f1 b - waveG θ ξ f f1 a)
        - (waveG θ ξ f2 f3 b - waveG θ ξ f2 f3 a) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hc2 : Continuous f2 := continuous_iff_continuousAt.mpr fun x => (hf2 x).continuousAt
  have h1 := cos_ibp hf hf1 hc2 θ ξ a b
  have h2 := cos_ibp hf2 hf3 continuous_const θ ξ a b
  have e1 : ∫ t in a..b, (f2 t + ξ ^ 2 * f t) * cos (θ - ξ * t)
      = (∫ t in a..b, f2 t * cos (θ - ξ * t)) + ξ ^ 2 * ∫ t in a..b, f t * cos (θ - ξ * t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · congr 1; ext t; ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have e2 : ∫ t in a..b, ((0 : ℝ) + ξ ^ 2 * f2 t) * cos (θ - ξ * t)
      = ξ ^ 2 * ∫ t in a..b, f2 t * cos (θ - ξ * t) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  rw [e1] at h1
  rw [e2] at h2
  linear_combination ξ ^ 2 * h1 - h2

/-- **The window companion against the wave.** -/
theorem compV_cos {k b ω a : ℝ} {ψ ψ1 ψ2 ψ3 : ℝ → ℝ} (hk : k ≠ 0) (hω : ω ≠ 0)
    (hωb : ω ^ 2 * b = k) (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x) (θ ξ p q : ℝ) :
    (ω ^ 2 - ξ ^ 2) * ∫ t in p..q, compV k b ω a ψ ψ1 ψ2 ψ3 t * cos (θ - ξ * t)
      = (∫ t in p..q, ψ (t + 1) * cos (θ - ξ * t))
        - (waveG θ ξ (compV k b ω a ψ ψ1 ψ2 ψ3) (compV1 k b ω a ψ ψ1 ψ2 ψ3) q
          - waveG θ ξ (compV k b ω a ψ ψ1 ψ2 ψ3) (compV1 k b ω a ψ ψ1 ψ2 ψ3) p) := by
  have hcψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).continuousAt
  have hcψ2 : Continuous ψ2 := continuous_iff_continuousAt.mpr fun x => (hψ2 x).continuousAt
  have hv := compV_hasDerivAt (k := k) (b := b) (a := a) hω hψ hψ2
  have hv1 := compV1_hasDerivAt (k := k) (b := b) (ω := ω) (a := a) (ψ := ψ) hψ1 hψ3
  have hcv : Continuous (compV k b ω a ψ ψ1 ψ2 ψ3) :=
    continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have h1 := cos_ibp hv hv1 (compV2_continuous hcψ2) θ ξ p q
  have hb : b ≠ 0 := by rintro rfl; exact hk (by rw [← hωb]; ring)
  have hode : ∀ t, compV2 k b ω a ψ ψ1 ψ2 ψ3 t + ξ ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 t
      = ψ (t + 1) - (ω ^ 2 - ξ ^ 2) * compV k b ω a ψ ψ1 ψ2 ψ3 t := fun t => by
    have h := compV_ode (a := a) (ψ := ψ) (ψ1 := ψ1) (ψ2 := ψ2) (ψ3 := ψ3) hk hω hωb t
    have : compV2 k b ω a ψ ψ1 ψ2 ψ3 t = ψ (t + 1) - ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 t := by
      have h' : b * compV2 k b ω a ψ ψ1 ψ2 ψ3 t
          = b * (ψ (t + 1) - ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 t) := by
        linear_combination h + compV k b ω a ψ ψ1 ψ2 ψ3 t * hωb
      exact mul_left_cancel₀ hb h'
    rw [this]; ring
  have e : ∫ t in p..q, (compV2 k b ω a ψ ψ1 ψ2 ψ3 t + ξ ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 t)
        * cos (θ - ξ * t)
      = (∫ t in p..q, ψ (t + 1) * cos (θ - ξ * t))
        - (ω ^ 2 - ξ ^ 2) * ∫ t in p..q, compV k b ω a ψ ψ1 ψ2 ψ3 t * cos (θ - ξ * t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · congr 1; ext t; rw [hode t]; ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [e] at h1
  linarith

/-- **The oscillator kernel against the wave.** -/
theorem sin_cos_wave (ω a θ ξ p q : ℝ) :
    (ξ ^ 2 - ω ^ 2) * ∫ t in p..q, sin (ω * (t - a)) * cos (θ - ξ * t)
      = waveG θ ξ (fun t => sin (ω * (t - a))) (fun t => ω * cos (ω * (t - a))) q
        - waveG θ ξ (fun t => sin (ω * (t - a))) (fun t => ω * cos (ω * (t - a))) p := by
  have harg : ∀ s : ℝ, HasDerivAt (fun t : ℝ => ω * (t - a)) ω s := fun s => by
    simpa using ((hasDerivAt_id s).sub_const a).const_mul ω
  have hf : ∀ x, HasDerivAt (fun t : ℝ => sin (ω * (t - a))) (ω * cos (ω * (x - a))) x :=
    fun x => ((hasDerivAt_sin _).comp x (harg x)).congr_deriv (by ring)
  have hf1 : ∀ x, HasDerivAt (fun t : ℝ => ω * cos (ω * (t - a)))
      (-(ω ^ 2) * sin (ω * (x - a))) x :=
    fun x => (((hasDerivAt_cos _).comp x (harg x)).const_mul ω).congr_deriv (by ring)
  have h1 := cos_ibp hf hf1 (by fun_prop) θ ξ p q
  rw [← h1, ← intervalIntegral.integral_const_mul]
  congr 1; ext t; ring

/-- The mass of the window companion. -/
theorem compV_integral {k b ω a : ℝ} {ψ ψ1 ψ2 ψ3 : ℝ → ℝ} (hk : k ≠ 0) (hω : ω ≠ 0)
    (hωb : ω ^ 2 * b = k) (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x) (p q : ℝ) :
    ω ^ 2 * ∫ t in p..q, compV k b ω a ψ ψ1 ψ2 ψ3 t
      = (∫ t in p..q, ψ (t + 1))
        - (compV1 k b ω a ψ ψ1 ψ2 ψ3 q - compV1 k b ω a ψ ψ1 ψ2 ψ3 p) := by
  have h := compV_cos (a := a) hk hω hωb hψ hψ1 hψ2 hψ3 0 0 p q
  simpa [waveG] using h

/-- The mass of the shifted cubic test function over the window. -/
theorem cubT_shift_integral (L α β a : ℝ) (hL : L ≠ 0) :
    ∫ t in a..(a + 1), cubT L α β (a + 1) (t + 1)
      = α * (1 - 1 / L + 1 / (3 * L ^ 2)) + β * (1 / 2 - 2 / (3 * L) + 1 / (4 * L ^ 2)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ =>
      α * ((t - a) - (t - a) ^ 2 / L + (t - a) ^ 3 / (3 * L ^ 2))
        + β * ((t - a) ^ 2 / 2 - 2 * (t - a) ^ 3 / (3 * L) + (t - a) ^ 4 / (4 * L ^ 2)))
      (cubT L α β (a + 1) (t + 1)) t := fun t => by
    have h0 : HasDerivAt (fun t : ℝ => t - a) 1 t := (hasDerivAt_id t).sub_const a
    have h2 := h0.pow 2
    have h3 := h0.pow 3
    have h4 := h0.pow 4
    have h := (((h0.sub (h2.div_const L)).add (h3.div_const (3 * L ^ 2))).const_mul α).add
      ((((h2.div_const 2).sub ((h3.const_mul 2).div_const (3 * L))).add
        (h4.div_const (4 * L ^ 2))).const_mul β)
    refine h.congr_deriv ?_
    unfold cubT
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((cubT_continuous.comp (by fun_prop : Continuous fun t : ℝ => t + 1)).intervalIntegrable _ _)]
  field_simp
  ring

end LatticeFracture

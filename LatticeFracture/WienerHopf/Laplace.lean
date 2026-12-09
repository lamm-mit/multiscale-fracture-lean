/-
# One-sided Fourier–Laplace transform of exponentially bounded functions

`lap f ξ = ∫₀^∞ f(s) e^{iξs} ds` for `f : ℝ → ℂ` with `‖f s‖ ≤ C e^{a s}` on `s ≥ 0`
(`ExpBdd f C a`), in the half-plane `a < Im ξ`:

* `lap_integrableOn`, `lap_norm_le`: the integral converges, `‖lap f ξ‖ ≤ C/(Im ξ - a)`;
* `lap_deriv`: `iξ · lap f ξ = -f(0) - lap f' ξ`;
* `lap_differentiableAt`: `lap f` is complex differentiable.
-/
import LatticeFracture.Prelude
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- One-sided Fourier–Laplace transform. -/
noncomputable def lap (f : ℝ → ℂ) (ξ : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), f s * cexp (I * ξ * s)

/-- `‖f s‖ ≤ C e^{a s}` for `s ≥ 0`. -/
def ExpBdd (f : ℝ → ℂ) (C a : ℝ) : Prop := ∀ s : ℝ, 0 ≤ s → ‖f s‖ ≤ C * Real.exp (a * s)

theorem norm_cexp_I_mul (ξ : ℂ) (s : ℝ) : ‖cexp (I * ξ * s)‖ = Real.exp (-(ξ.im * s)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem ExpBdd.nonneg {f : ℝ → ℂ} {C a : ℝ} (h : ExpBdd f C a) : 0 ≤ C := by
  have := (norm_nonneg _).trans (h 0 le_rfl)
  simpa using this

theorem ExpBdd.mono {f : ℝ → ℂ} {C a b : ℝ} (h : ExpBdd f C a) (hab : a ≤ b) : ExpBdd f C b := by
  intro s hs
  refine (h s hs).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hs)) h.nonneg

theorem lap_integrand_norm_le {f : ℝ → ℂ} {C a : ℝ} (hb : ExpBdd f C a) (ξ : ℂ) {s : ℝ}
    (hs : 0 ≤ s) : ‖f s * cexp (I * ξ * s)‖ ≤ C * Real.exp (-(ξ.im - a) * s) := by
  rw [norm_mul, norm_cexp_I_mul]
  have e : C * Real.exp (-(ξ.im - a) * s) = C * Real.exp (a * s) * Real.exp (-(ξ.im * s)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (hb s hs) (Real.exp_pos _).le

theorem lap_integrableOn {f : ℝ → ℂ} {C a : ℝ} (hf : Continuous f) (hb : ExpBdd f C a) {ξ : ℂ}
    (h : a < ξ.im) : IntegrableOn (fun s : ℝ => f s * cexp (I * ξ * s)) (Ioi 0) := by
  have hg : IntegrableOn (fun s : ℝ => C * Real.exp (-(ξ.im - a) * s)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr h)).const_mul C
  refine Integrable.mono' hg (hf.mul (by fun_prop)).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun s hs => lap_integrand_norm_le hb ξ (le_of_lt hs))

theorem lap_norm_le {f : ℝ → ℂ} {C a : ℝ} (hb : ExpBdd f C a) {ξ : ℂ} (h : a < ξ.im) :
    ‖lap f ξ‖ ≤ C / (ξ.im - a) := by
  have hpos : 0 < ξ.im - a := sub_pos.mpr h
  have hg : IntegrableOn (fun s : ℝ => C * Real.exp (-(ξ.im - a) * s)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hpos).const_mul C
  have h1 : ‖lap f ξ‖ ≤ ∫ s in Ioi (0 : ℝ), C * Real.exp (-(ξ.im - a) * s) := by
    refine norm_integral_le_of_norm_le hg ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun s hs => lap_integrand_norm_le hb ξ (le_of_lt hs))
  have h2 : ∫ s in Ioi (0 : ℝ), C * Real.exp (-(ξ.im - a) * s) = C / (ξ.im - a) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_ring
  linarith

theorem hasDerivAt_cexp_I_mul (ξ : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (I * ξ * s)) (I * ξ * cexp (I * ξ * s)) s := by
  have hc : HasDerivAt (fun z : ℂ => cexp (I * ξ * z)) (I * ξ * cexp (I * ξ * s)) (s : ℂ) := by
    have h := ((hasDerivAt_id (s : ℂ)).const_mul (I * ξ)).cexp
    refine h.congr_deriv ?_
    simp only [id]
    ring
  exact hc.comp_ofReal

theorem tendsto_lap_integrand {f : ℝ → ℂ} {C a : ℝ} (hb : ExpBdd f C a) {ξ : ℂ}
    (h : a < ξ.im) : Tendsto (fun s : ℝ => f s * cexp (I * ξ * s)) atTop (𝓝 0) := by
  have hpos : 0 < ξ.im - a := sub_pos.mpr h
  have h0 : Tendsto (fun s : ℝ => C * Real.exp (-(ξ.im - a) * s)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hpos)).const_mul C
    rw [mul_zero] at this
    refine this.congr fun s => ?_
    simp only [Function.comp, id]
    rw [neg_mul]
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact lap_integrand_norm_le hb ξ hs

/-- Integration by parts: `iξ · lap f ξ = -f(0) - lap f' ξ`. -/
theorem lap_deriv {f f' : ℝ → ℂ} {C a : ℝ} (hd : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (hb : ExpBdd f C a) (hb' : ExpBdd f' C a) {ξ : ℂ} (h : a < ξ.im) :
    I * ξ * lap f ξ = -f 0 - lap f' ξ := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hi := lap_integrableOn hf hb h
  have hi' := lap_integrableOn hf' hb' h
  have hder : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ => f s * cexp (I * ξ * s))
      (f' s * cexp (I * ξ * s) + I * ξ * (f s * cexp (I * ξ * s))) s := by
    intro s _
    refine ((hd s).mul (hasDerivAt_cexp_I_mul ξ s)).congr_deriv ?_
    ring
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' hder (hi'.add (hi.const_mul (I * ξ)))
    (tendsto_lap_integrand hb h)
  rw [integral_add hi' (hi.const_mul (I * ξ)), integral_const_mul] at key
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub] at key
  unfold lap
  linear_combination key

/-- The transform is complex differentiable in the open half-plane `a < Im ξ`. -/
theorem lap_differentiableAt {f : ℝ → ℂ} {C a : ℝ} (hf : Continuous f) (hb : ExpBdd f C a)
    {ξ₀ : ℂ} (h : a < ξ₀.im) : DifferentiableAt ℂ (lap f) ξ₀ := by
  set ε := (ξ₀.im - a) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hball : ∀ ξ ∈ Metric.ball ξ₀ ε, a + ε < ξ.im := by
    intro ξ hξ
    have h1 : |(ξ - ξ₀).im| ≤ ‖ξ - ξ₀‖ := Complex.abs_im_le_norm _
    have h2 : ‖ξ - ξ₀‖ < ε := by simpa [dist_eq_norm] using hξ
    have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
    rw [Complex.sub_im] at h3
    rw [hε] at h3 ⊢
    linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (ξ : ℂ) (s : ℝ) => f s * cexp (I * ξ * s))
    (F' := fun (ξ : ℂ) (s : ℝ) => f s * (I * s * cexp (I * ξ * s)))
    (bound := fun s : ℝ => C * (2 / ε) * Real.exp (-(ε / 2) * s))
    (x₀ := ξ₀) (s := Metric.ball ξ₀ ε) (Metric.ball_mem_nhds ξ₀ hεpos)
    (Eventually.of_forall fun ξ => (hf.mul (by fun_prop)).aestronglyMeasurable)
    (lap_integrableOn hf hb h)
    (hf.mul (by fun_prop)).aestronglyMeasurable
    ?_ ?_ ?_
  · exact key.2.differentiableAt
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs ξ hξ => ?_)
    have hs0 : 0 ≤ s := le_of_lt hs
    have him := hball ξ hξ
    rw [norm_mul, norm_mul, norm_mul, norm_cexp_I_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    have h1 : s ≤ 2 / ε * Real.exp (ε / 2 * s) := by
      have := Real.add_one_le_exp (ε / 2 * s)
      rw [div_mul_eq_mul_div, le_div_iff₀ hεpos]
      nlinarith
    have h2 : Real.exp (-(ξ.im * s)) ≤ Real.exp (-((a + ε) * s)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hC := hb.nonneg
    calc ‖f s‖ * (s * Real.exp (-(ξ.im * s)))
        ≤ C * Real.exp (a * s) * (2 / ε * Real.exp (ε / 2 * s) * Real.exp (-((a + ε) * s))) := by
          gcongr
          · exact hb s hs0
      _ = C * (2 / ε) * Real.exp (-(ε / 2) * s) := by
          have : Real.exp (a * s) * (Real.exp (ε / 2 * s) * Real.exp (-((a + ε) * s)))
              = Real.exp (-(ε / 2) * s) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          linear_combination (C * (2 / ε)) * this
  · exact (exp_neg_integrableOn_Ioi 0 (by positivity : (0 : ℝ) < ε / 2)).const_mul (C * (2 / ε))
  · refine Eventually.of_forall fun s ξ _ => ?_
    have hc : HasDerivAt (fun z : ℂ => cexp (I * z * s)) (I * s * cexp (I * ξ * s)) ξ := by
      have h := (((hasDerivAt_id ξ).const_mul I).mul_const (s : ℂ)).cexp
      refine h.congr_deriv ?_
      simp only [id]
      ring
    exact hc.const_mul (f s)

end LatticeFracture

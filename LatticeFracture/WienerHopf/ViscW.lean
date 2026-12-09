/-
# A bounded forcing with compact support: the kernel solution

For a bounded measurable `f` that vanishes outside `[-ℓ, ℓ]` (`CForce f ℓ Mf`),

`W = -(1/2b) e^{-|·|} * f`, written as `-(1/2b) (e^{-η} A(η) + e^{η} Ǎ(-η))`,
`A(η) = ∫_{-∞}^{η} e^{t} f(t) dt`,

solves `b (W'' - W) = f` at the continuity points of `f`, is `C¹` (if `f` is continuous off a
finite set), and decays like `e^{-|η|}` with a constant linear in the bound of `f`.
-/
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import LatticeFracture.WienerHopf.Laplace

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- A function that has a derivative `g` near a point (but perhaps not at it), with `f`, `g`
continuous at the point, has the derivative `g x` there. -/
theorem hasDerivAt_of_punctured {f g : ℝ → ℂ} {x : ℝ}
    (hd : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y) (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  set s : Set ℝ := {y | HasDerivAt f (g y) y} with hs
  have hdiff : DifferentiableOn ℝ f s := fun y hy =>
    (show HasDerivAt f (g y) y from hy).differentiableAt.differentiableWithinAt
  have hgt : s ∈ 𝓝[>] x := nhdsWithin_mono x (fun y hy => ne_of_gt hy) hd
  have hlt : s ∈ 𝓝[<] x := nhdsWithin_mono x (fun y hy => ne_of_lt hy) hd
  have A : HasDerivWithinAt f (g x) (Ici x) x := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hf.continuousWithinAt hgt
    have : Tendsto g (𝓝[>] x) (𝓝 (g x)) := tendsto_inf_left hg
    apply this.congr' _
    filter_upwards [hgt] with y hy
    exact (show HasDerivAt f (g y) y from hy).deriv.symm
  have B : HasDerivWithinAt f (g x) (Iic x) x := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hf.continuousWithinAt hlt
    have : Tendsto g (𝓝[<] x) (𝓝 (g x)) := tendsto_inf_left hg
    apply this.congr' _
    filter_upwards [hlt] with y hy
    exact (show HasDerivAt f (g y) y from hy).deriv.symm
  simpa using B.union A

/-- Off a finite set, near every point. -/
theorem eventually_notMem_finite {S : Set ℝ} (hS : S.Finite) (x : ℝ) :
    ∀ᶠ y in 𝓝[≠] x, y ∉ S := by
  have hc : IsClosed (S \ {x}) := (hS.subset diff_subset).isClosed
  have hx : x ∈ (S \ {x})ᶜ := fun h => h.2 rfl
  have hn : (S \ {x})ᶜ ∈ 𝓝 x := hc.isOpen_compl.mem_nhds hx
  filter_upwards [nhdsWithin_le_nhds hn, self_mem_nhdsWithin] with y hy hyx
  exact fun hyS => hy ⟨hyS, hyx⟩

/-- Bounded measurable forcing supported in `[-ℓ, ℓ]`. -/
structure CForce (f : ℝ → ℂ) (ℓ Mf : ℝ) : Prop where
  hℓ : 0 ≤ ℓ
  meas : Measurable f
  bdd : ∀ t : ℝ, ‖f t‖ ≤ Mf
  supp : ∀ t : ℝ, ℓ < |t| → f t = 0

/-- `A(η) = ∫_{-∞}^{η} e^{t} f(t) dt`. -/
noncomputable def AW (f : ℝ → ℂ) (η : ℝ) : ℂ := ∫ t in Iic η, cexp t * f t

/-- The kernel solution `W`. -/
noncomputable def Wk (b : ℝ) (f : ℝ → ℂ) (η : ℝ) : ℂ :=
  -(1 / (2 * b)) * (cexp (-η) * AW f η + cexp η * AW (fun t => f (-t)) (-η))

/-- Its derivative. -/
noncomputable def W1k (b : ℝ) (f : ℝ → ℂ) (η : ℝ) : ℂ :=
  -(1 / (2 * b)) * (-(cexp (-η) * AW f η) + cexp η * AW (fun t => f (-t)) (-η))

theorem norm_cexp_real (t : ℝ) : ‖cexp (t : ℂ)‖ = Real.exp t := by
  rw [Complex.norm_exp]; simp

section

variable {f : ℝ → ℂ} {ℓ Mf : ℝ} (h : CForce f ℓ Mf)
include h

theorem CForce.nonneg : 0 ≤ Mf := (norm_nonneg _).trans (h.bdd 0)

theorem CForce.neg : CForce (fun t => f (-t)) ℓ Mf :=
  ⟨h.hℓ, h.meas.comp measurable_neg, fun t => h.bdd (-t), fun t ht => h.supp (-t) (by simpa using ht)⟩

theorem CForce.integrand_le (t : ℝ) : ‖cexp (t : ℂ) * f t‖ ≤ Mf * Real.exp t := by
  rw [norm_mul, norm_cexp_real, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.bdd t) (Real.exp_pos t).le

theorem CForce.integrable : Integrable fun t : ℝ => cexp (t : ℂ) * f t := by
  have hM := h.nonneg
  have hi : Integrable ((Icc (-ℓ) ℓ).indicator fun _ : ℝ => Mf * Real.exp ℓ) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hi.mono' ((by fun_prop : Measurable fun t : ℝ => cexp (t : ℂ)).mul
    h.meas).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  by_cases ht : |t| ≤ ℓ
  · rw [indicator_of_mem (abs_le.mp ht)]
    exact (h.integrand_le t).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((le_abs_self t).trans ht)) hM)
  · rw [h.supp t (not_le.mp ht), mul_zero, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) t

theorem CForce.AW_le (η : ℝ) : ‖AW f η‖ ≤ Mf * Real.exp η := by
  unfold AW
  have := norm_integral_le_of_norm_le (μ := volume.restrict (Iic η))
    ((integrableOn_exp_Iic η).const_mul Mf) (Eventually.of_forall fun t => h.integrand_le t)
  rwa [integral_const_mul, integral_exp_Iic] at this

theorem CForce.AW_sub (a c : ℝ) : AW f c - AW f a = ∫ t in a..c, cexp (t : ℂ) * f t :=
  intervalIntegral.integral_Iic_sub_Iic h.integrable.integrableOn h.integrable.integrableOn

theorem CForce.AW_const {η : ℝ} (hη : ℓ ≤ η) : AW f η = AW f ℓ := by
  have h1 := h.AW_sub ℓ η
  rw [intervalIntegral.integral_of_le hη, setIntegral_eq_zero_of_forall_eq_zero] at h1
  · exact sub_eq_zero.mp h1
  · intro t ht
    rw [h.supp t (lt_of_lt_of_le ht.1 (le_abs_self t)), mul_zero]

theorem CForce.AW_zero {η : ℝ} (hη : η ≤ -ℓ) : AW f η = 0 := by
  unfold AW
  rw [← setIntegral_congr_set Iio_ae_eq_Iic]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have ht' : t < η := ht
  rw [h.supp t (by rw [abs_of_neg (by linarith [h.hℓ])]; linarith), mul_zero]

/-- The basic bound of one half of the kernel solution. -/
theorem CForce.half_le (η : ℝ) : ‖cexp (-(η : ℂ)) * AW f η‖ ≤ Mf * Real.exp (ℓ - |η|) := by
  have hM := h.nonneg
  have hℓ := h.hℓ
  have hn : ‖cexp (-(η : ℂ))‖ = Real.exp (-η) := by
    rw [← ofReal_neg, norm_cexp_real]
  rw [norm_mul, hn]
  rcases le_or_gt η (-ℓ) with h1 | h1
  · rw [h.AW_zero h1, norm_zero, mul_zero]; positivity
  rcases le_or_gt η ℓ with h2 | h2
  · have hA := h.AW_le η
    have hEE : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    have habs : |η| ≤ ℓ := abs_le.mpr ⟨h1.le, h2⟩
    have h1e : 1 ≤ Real.exp (ℓ - |η|) := Real.one_le_exp (by linarith)
    calc Real.exp (-η) * ‖AW f η‖ ≤ Real.exp (-η) * (Mf * Real.exp η) :=
          mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
      _ = Mf := by rw [mul_comm Mf, ← mul_assoc, hEE, one_mul]
      _ ≤ Mf * Real.exp (ℓ - |η|) := le_mul_of_one_le_right hM h1e
  · rw [h.AW_const h2.le, abs_of_pos (by linarith)]
    have hA := h.AW_le ℓ
    calc Real.exp (-η) * ‖AW f ℓ‖ ≤ Real.exp (-η) * (Mf * Real.exp ℓ) :=
          mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
      _ = Mf * Real.exp (ℓ - η) := by rw [sub_eq_add_neg, Real.exp_add]; ring

theorem CForce.half_le' (η : ℝ) :
    ‖cexp (η : ℂ) * AW (fun t => f (-t)) (-η)‖ ≤ Mf * Real.exp (ℓ - |η|) := by
  have := h.neg.half_le (-η)
  rw [abs_neg] at this
  convert this using 3
  push_cast; ring

theorem CForce.Wk_le {b : ℝ} (hb : 0 < b) (η : ℝ) :
    ‖Wk b f η‖ ≤ Mf / b * Real.exp (ℓ - |η|) ∧ ‖W1k b f η‖ ≤ Mf / b * Real.exp (ℓ - |η|) := by
  have h1 := h.half_le η
  have h2 := h.half_le' η
  have hc : ‖-(1 / (2 * (b : ℂ)))‖ = 1 / (2 * b) := by
    rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_of_nonneg hb.le]; simp
  have hfin : 1 / (2 * b) * (Mf * Real.exp (ℓ - |η|) + Mf * Real.exp (ℓ - |η|))
      = Mf / b * Real.exp (ℓ - |η|) := by field_simp; ring
  constructor
  · unfold Wk
    rw [norm_mul, hc, ← hfin]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (by positivity)
  · unfold W1k
    rw [norm_mul, hc, ← hfin]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ h2)) (by positivity)
    rw [norm_neg]; exact h1

theorem CForce.AW_continuous : Continuous (AW f) := by
  have e : AW f = fun η => AW f 0 + ∫ t in (0 : ℝ)..η, cexp (t : ℂ) * f t := by
    funext η; rw [← h.AW_sub 0 η]; ring
  rw [e]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a c => h.integrable.intervalIntegrable) 0)

theorem CForce.AW_hasDerivAt {η : ℝ} (hc : ContinuousAt f η) :
    HasDerivAt (AW f) (cexp (η : ℂ) * f η) η := by
  have e : AW f = fun η => AW f 0 + ∫ t in (0 : ℝ)..η, cexp (t : ℂ) * f t := by
    funext η; rw [← h.AW_sub 0 η]; ring
  rw [e]
  have hm : Measurable fun t : ℝ => cexp (t : ℂ) * f t :=
    (by fun_prop : Measurable fun t : ℝ => cexp (t : ℂ)).mul h.meas
  have hca : ContinuousAt (fun t : ℝ => cexp (t : ℂ) * f t) η :=
    (by fun_prop : Continuous fun t : ℝ => cexp (t : ℂ)).continuousAt.mul hc
  exact (intervalIntegral.integral_hasDerivAt_right h.integrable.intervalIntegrable
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hca).const_add _

theorem CForce.Wk_continuous (b : ℝ) : Continuous (Wk b f) ∧ Continuous (W1k b f) := by
  have c1 := h.AW_continuous
  have c2 : Continuous fun η : ℝ => AW (fun t => f (-t)) (-η) :=
    h.neg.AW_continuous.comp continuous_neg
  have e1 : Continuous fun η : ℝ => cexp (-(η : ℂ)) := by fun_prop
  have e2 : Continuous fun η : ℝ => cexp (η : ℂ) := by fun_prop
  exact ⟨continuous_const.mul ((e1.mul c1).add (e2.mul c2)),
    continuous_const.mul ((e1.mul c1).neg.add (e2.mul c2))⟩

/-- At a continuity point of `f`: `W' = W1` and `W1' = W + f/b`. -/
theorem CForce.Wk_hasDerivAt_of_continuousAt {b : ℝ} (hb : b ≠ 0) {η : ℝ}
    (hc : ContinuousAt f η) :
    HasDerivAt (Wk b f) (W1k b f η) η ∧ HasDerivAt (W1k b f) (Wk b f η + f η / b) η := by
  have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb
  have dA := h.AW_hasDerivAt hc
  have hc' : ContinuousAt (fun t => f (-t)) (-η) := by
    have : ContinuousAt f (-(-η)) := by rwa [neg_neg]
    exact ContinuousAt.comp (g := f) (f := fun t : ℝ => -t) this continuous_neg.continuousAt
  have dB0 := h.neg.AW_hasDerivAt hc'
  have dB : HasDerivAt (fun η : ℝ => AW (fun t => f (-t)) (-η))
      (-(cexp ((-η : ℝ) : ℂ) * f (-(-η)))) η := by
    have := dB0.scomp η (hasDerivAt_neg η)
    convert this using 1
    all_goals first | rfl | simp
  rw [neg_neg] at dB
  have dE1 : HasDerivAt (fun η : ℝ => cexp (-(η : ℂ))) (-cexp (-(η : ℂ))) η := by
    have h1 : HasDerivAt (fun η : ℝ => -(η : ℂ)) (-1) η := by
      simpa using (hasDerivAt_id (η : ℂ)).neg.comp_ofReal
    have := (Complex.hasDerivAt_exp (-(η : ℂ))).scomp η h1
    convert this using 1
    all_goals first | rfl | simp
  have dE2 : HasDerivAt (fun η : ℝ => cexp (η : ℂ)) (cexp (η : ℂ)) η := by
    have h1 : HasDerivAt (fun η : ℝ => (η : ℂ)) 1 η := by
      simpa using (hasDerivAt_id (η : ℂ)).comp_ofReal
    have := (Complex.hasDerivAt_exp (η : ℂ)).scomp η h1
    convert this using 1
    all_goals first | rfl | simp
  have hEE : cexp (-(η : ℂ)) * cexp (η : ℂ) = 1 := by rw [← Complex.exp_add]; simp
  have hEE' : cexp (η : ℂ) * cexp ((-η : ℝ) : ℂ) = 1 := by
    rw [← Complex.exp_add]; simp
  have p1 := dE1.mul dA
  have p2 := dE2.mul dB
  constructor
  · have := ((p1.add p2).const_mul (-(1 / (2 * (b : ℂ)))))
    refine this.congr_deriv ?_
    unfold W1k
    linear_combination (-(1 / (2 * (b : ℂ))) * f η) * hEE - (-(1 / (2 * (b : ℂ))) * f η) * hEE'
  · have := ((p1.neg.add p2).const_mul (-(1 / (2 * (b : ℂ)))))
    refine this.congr_deriv ?_
    unfold Wk
    have e : f η / b = (1 / (2 * (b : ℂ))) * f η + (1 / (2 * (b : ℂ))) * f η := by
      field_simp; ring
    rw [e]
    linear_combination ((1 / (2 * (b : ℂ))) * f η) * hEE + ((1 / (2 * (b : ℂ))) * f η) * hEE'

/-- If `f` is continuous off a finite set then `W` is differentiable everywhere. -/
theorem CForce.Wk_hasDerivAt {b : ℝ} (hb : b ≠ 0) {S : Set ℝ} (hS : S.Finite)
    (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η) (η : ℝ) : HasDerivAt (Wk b f) (W1k b f η) η := by
  obtain ⟨c1, c2⟩ := h.Wk_continuous b
  refine hasDerivAt_of_punctured ?_ c1.continuousAt c2.continuousAt
  filter_upwards [eventually_notMem_finite hS η] with y hy
  exact (h.Wk_hasDerivAt_of_continuousAt hb (hc y hy)).1

end

end LatticeFracture

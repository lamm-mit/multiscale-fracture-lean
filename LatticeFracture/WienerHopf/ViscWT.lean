/-
# Transform of the kernel solution

For a bounded forcing `f` with compact support and its kernel solution `W` (`ViscW`), the
two-sided transform `What` satisfies `-(ξ² + 1) What = fhat / b`, and the forcing that the
remainder `Z` has to balance, `FZ`, belongs to the class of the solver with a bound that is
linear in `sup |f|`.
-/
import LatticeFracture.WienerHopf.ViscW
import LatticeFracture.WienerHopf.ViscSolver

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem ExpBdd.mono_const {f : ℝ → ℂ} {C C' a : ℝ} (h : ExpBdd f C a) (hC : C ≤ C') :
    ExpBdd f C' a :=
  fun s hs => (h s hs).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)

theorem lap_integrableOn_meas {f : ℝ → ℂ} {C a : ℝ} (hf : Measurable f) (hb : ExpBdd f C a)
    {ξ : ℂ} (h : a < ξ.im) : IntegrableOn (fun s : ℝ => f s * cexp (I * ξ * s)) (Ioi 0) := by
  have hg : IntegrableOn (fun s : ℝ => C * Real.exp (-(ξ.im - a) * s)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr h)).const_mul C
  have hm : Measurable fun s : ℝ => cexp (I * ξ * s) :=
    (by fun_prop : Continuous fun s : ℝ => cexp (I * ξ * s)).measurable
  refine Integrable.mono' hg (hf.mul hm).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun s hs => lap_integrand_norm_le hb ξ (le_of_lt hs))

theorem lap_add_div {f g : ℝ → ℂ} {C₁ C₂ a : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hbf : ExpBdd f C₁ a) (hbg : ExpBdd g C₂ a) (b : ℂ) {ξ : ℂ} (h : a < ξ.im) :
    lap (fun s => f s + g s / b) ξ = lap f ξ + lap g ξ / b := by
  unfold lap
  have h1 := lap_integrableOn_meas hf hbf h
  have h2 := (lap_integrableOn_meas hg hbg h).div_const b
  rw [← integral_div, ← integral_add h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  beta_reduce; ring

theorem lap_sub {f g : ℝ → ℂ} {C₁ C₂ a : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hbf : ExpBdd f C₁ a) (hbg : ExpBdd g C₂ a) {ξ : ℂ} (h : a < ξ.im) :
    lap (fun s => f s - g s) ξ = lap f ξ - lap g ξ := by
  unfold lap
  have h1 := lap_integrableOn_meas hf hbf h
  have h2 := lap_integrableOn_meas hg hbg h
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  beta_reduce; ring

/-- Integration by parts when the derivative exists off a countable set. -/
theorem lap_deriv_off {f f' : ℝ → ℂ} {C a : ℝ} {S : Set ℝ} (hS : S.Countable)
    (hc : Continuous f) (hd : ∀ s, s ∉ S → HasDerivAt f (f' s) s) (hm : Measurable f')
    (hb : ExpBdd f C a) (hb' : ExpBdd f' C a) {ξ : ℂ} (h : a < ξ.im) :
    I * ξ * lap f ξ = -f 0 - lap f' ξ := by
  have hi := lap_integrableOn hc hb h
  have hi' := lap_integrableOn_meas hm hb' h
  have hgi : IntegrableOn (fun s : ℝ => f' s * cexp (I * ξ * s)
      + I * ξ * (f s * cexp (I * ξ * s))) (Ioi 0) := hi'.add (hi.const_mul (I * ξ))
  have hgc : Continuous fun s : ℝ => f s * cexp (I * ξ * s) := hc.mul (by fun_prop)
  have hft : ∀ R : ℝ, 0 ≤ R → (∫ s in (0 : ℝ)..R, (f' s * cexp (I * ξ * s)
      + I * ξ * (f s * cexp (I * ξ * s))))
        = f R * cexp (I * ξ * R) - f 0 * cexp (I * ξ * (0 : ℝ)) := by
    intro R hR
    refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (fun s : ℝ => f s * cexp (I * ξ * s)) _ hR hS hgc.continuousOn ?_ ?_
    · intro x hx
      exact ((hd x hx.2).mul (hasDerivAt_cexp_I_mul ξ x)).congr_deriv (by ring)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hgi.mono_set Ioc_subset_Ioi_self)
  have t1 := intervalIntegral_tendsto_integral_Ioi 0 hgi tendsto_id
  have t2 : Tendsto (fun R : ℝ => f R * cexp (I * ξ * R) - f 0 * cexp (I * ξ * (0 : ℝ))) atTop
      (𝓝 (0 - f 0 * cexp (I * ξ * (0 : ℝ)))) := (tendsto_lap_integrand hb h).sub_const _
  have t1' : Tendsto (fun R : ℝ => f R * cexp (I * ξ * R) - f 0 * cexp (I * ξ * (0 : ℝ))) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), (f' s * cexp (I * ξ * s)
        + I * ξ * (f s * cexp (I * ξ * s))))) := by
    refine t1.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    exact hft R hR
  have key := tendsto_nhds_unique t1' t2
  rw [integral_add hi' (hi.const_mul (I * ξ)), integral_const_mul] at key
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at key
  unfold lap
  linear_combination key

theorem lap_le_two {g : ℝ → ℂ} {C : ℝ} (hg : ExpBdd g C (-1)) {ξ : ℂ} (hξ : -(1 / 2) ≤ ξ.im) :
    ‖lap g ξ‖ ≤ 2 * C := by
  have hC := hg.nonneg
  refine (lap_norm_le hg (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hC (by linarith : (0 : ℝ) ≤ ξ.im + 1 / 2)]

theorem half_le_norm_sub_I {ξ : ℂ} (h : ξ.im ≤ 1 / 2) : 1 / 2 ≤ ‖ξ - I‖ := by
  have := half_le_norm_add_I (ξ := -ξ) (by simpa using h)
  rwa [← norm_neg, neg_add, neg_neg, ← sub_eq_add_neg] at this

theorem Wk_neg (b : ℝ) (f : ℝ → ℂ) (s : ℝ) : Wk b f (-s) = Wk b (fun t => f (-t)) s := by
  unfold Wk
  simp only [neg_neg, ofReal_neg]
  ring

theorem W1k_neg (b : ℝ) (f : ℝ → ℂ) (s : ℝ) : W1k b f (-s) = -W1k b (fun t => f (-t)) s := by
  unfold W1k
  simp only [neg_neg, ofReal_neg]
  ring

/-- The two-sided transform of `W`. -/
noncomputable def What (b : ℝ) (f : ℝ → ℂ) (ξ : ℂ) : ℂ :=
  lap (Wk b fun t => f (-t)) (-ξ) + lap (Wk b f) ξ

/-- The two-sided transform of `f`. -/
noncomputable def fhat (f : ℝ → ℂ) (ξ : ℂ) : ℂ := lap (fun t => f (-t)) (-ξ) + lap f ξ

/-- The transform of the forcing that the remainder has to balance. -/
noncomputable def FZ (k b kp c κ : ℝ) (f : ℝ → ℂ) (ξ : ℂ) : ℂ :=
  -((b + (k + I * c * ξ) * (2 * (1 - Complex.cos ξ))) * What b f ξ)
    - (kp + κ * (2 * (1 - Complex.cos ξ))) * lap (Wk b f) ξ

/-- The constant of `FZ`. -/
noncomputable def fzC (k b kp c κ : ℝ) : ℝ := (8 * (b + 8 * k) + 96 * c + 5 * (kp + 8 * κ)) / b

section

variable {f g : ℝ → ℂ} {ℓ Mf Mg b : ℝ} (h : CForce f ℓ Mf)
include h

theorem CForce.expBdd : ExpBdd f (Mf * Real.exp ℓ) (-1) := by
  intro s hs
  have hM := h.nonneg
  by_cases hsl : s ≤ ℓ
  · refine (h.bdd s).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have : (1 : ℝ) ≤ Real.exp (ℓ + -1 * s) := Real.one_le_exp (by linarith)
    nlinarith
  · rw [h.supp s (by rw [abs_of_nonneg hs]; linarith), norm_zero]
    positivity

theorem CForce.Wk_expBdd (hb : 0 < b) : ExpBdd (Wk b f) (Mf / b * Real.exp ℓ) (-1) ∧
    ExpBdd (W1k b f) (Mf / b * Real.exp ℓ) (-1) := by
  have e : ∀ s : ℝ, 0 ≤ s → Mf / b * Real.exp (ℓ - |s|)
      = Mf / b * Real.exp ℓ * Real.exp (-1 * s) := by
    intro s hs
    rw [abs_of_nonneg hs, mul_assoc, ← Real.exp_add]
    congr 2; ring
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [← e s hs]; exact (h.Wk_le hb s).1
  · rw [← e s hs]; exact (h.Wk_le hb s).2

/-- One half of the transform identity. -/
theorem CForce.lap_Wk_eq (hb : 0 < b) {S : Set ℝ} (hS : S.Finite)
    (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η) {ξ : ℂ} (hξ : -1 < ξ.im) :
    -(ξ ^ 2 + 1) * lap (Wk b f) ξ = -(I * ξ * Wk b f 0) + W1k b f 0 + lap f ξ / b := by
  obtain ⟨c1, c2⟩ := h.Wk_continuous b
  obtain ⟨e1, e2⟩ := h.Wk_expBdd hb
  have hM := h.nonneg
  have hK : 0 ≤ Mf / b * Real.exp ℓ := by positivity
  have K0 : Mf / b * Real.exp ℓ ≤ 2 * (Mf / b * Real.exp ℓ) := by linarith
  have d1 := lap_deriv (h.Wk_hasDerivAt hb.ne' hS hc) c2 e1 e2 hξ
  have e3 : ExpBdd (fun s => Wk b f s + f s / b) (2 * (Mf / b * Real.exp ℓ)) (-1) := by
    intro s hs
    have h1 := e1 s hs
    have h2 := h.expBdd s hs
    have h3 : ‖f s / (b : ℂ)‖ = ‖f s‖ / b := by rw [norm_div, Complex.norm_of_nonneg hb.le]
    calc ‖Wk b f s + f s / b‖ ≤ ‖Wk b f s‖ + ‖f s / (b : ℂ)‖ := norm_add_le _ _
      _ ≤ Mf / b * Real.exp ℓ * Real.exp (-1 * s) + Mf * Real.exp ℓ * Real.exp (-1 * s) / b := by
          rw [h3]; exact add_le_add h1 (div_le_div_of_nonneg_right h2 hb.le)
      _ = 2 * (Mf / b * Real.exp ℓ) * Real.exp (-1 * s) := by ring
  have d2 := lap_deriv_off hS.countable c2
    (fun s hs => (h.Wk_hasDerivAt_of_continuousAt hb.ne' (hc s hs)).2)
    (c1.measurable.add (h.meas.div_const _)) (e2.mono_const K0) e3 hξ
  have d3 := lap_add_div c1.measurable h.meas e1 h.expBdd (b : ℂ) hξ
  rw [d3] at d2
  linear_combination I * ξ * d1 - d2 - ξ ^ 2 * lap (Wk b f) ξ * I_mul_I

/-- **The transform identity** `-(ξ² + 1) Ŵ = f̂ / b`. -/
theorem CForce.What_eq (hb : 0 < b) {S : Set ℝ} (hS : S.Finite)
    (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η) {ξ : ℂ} (h1 : |ξ.im| < 1) :
    -(ξ ^ 2 + 1) * What b f ξ = fhat f ξ / b := by
  have hc' : ∀ η, η ∉ (fun x : ℝ => -x) '' S → ContinuousAt (fun t => f (-t)) η := by
    intro η hη
    have : -η ∉ S := fun hm => hη ⟨-η, hm, neg_neg η⟩
    exact ContinuousAt.comp (g := f) (f := fun t : ℝ => -t) (hc _ this)
      continuous_neg.continuousAt
  obtain ⟨hl, hu⟩ := abs_lt.mp h1
  have a1 := h.lap_Wk_eq hb hS hc (ξ := ξ) hl
  have a2 := h.neg.lap_Wk_eq hb (hS.image _) hc' (ξ := -ξ) (by rw [neg_im]; linarith)
  have z1 : Wk b (fun t => f (-t)) 0 = Wk b f 0 := by
    have := Wk_neg b f 0; rw [neg_zero] at this; exact this.symm
  have z2 : W1k b (fun t => f (-t)) 0 = -W1k b f 0 := by
    have := W1k_neg b f 0; rw [neg_zero] at this; rw [this]; ring
  rw [z1, z2] at a2
  unfold What fhat
  linear_combination a2 + a1

theorem CForce.fhat_le {ξ : ℂ} (hξ : |ξ.im| ≤ 1 / 2) : ‖fhat f ξ‖ ≤ 4 * (Mf * Real.exp ℓ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hξ
  have h1 := lap_le_two h.expBdd (ξ := ξ) hl
  have h2 := lap_le_two h.neg.expBdd (ξ := -ξ) (by rw [neg_im]; linarith)
  unfold fhat
  exact (norm_add_le _ _).trans (by linarith)

theorem CForce.What_le (hb : 0 < b) {S : Set ℝ} (hS : S.Finite)
    (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η) {ξ : ℂ} (hξ : |ξ.im| ≤ 1 / 2) :
    ‖ξ + I‖ * ‖ξ - I‖ * ‖What b f ξ‖ ≤ 4 * (Mf * Real.exp ℓ) / b := by
  have e := h.What_eq hb hS hc (ξ := ξ) (by linarith)
  have hn := congrArg norm e
  rw [norm_mul, norm_neg, norm_div, Complex.norm_of_nonneg hb.le] at hn
  have hf : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by linear_combination (1 : ℂ) * I_mul_I
  rw [hf, norm_mul] at hn
  rw [hn]
  exact div_le_div_of_nonneg_right (h.fhat_le hξ) hb.le

theorem CForce.lap_Wk_le (hb : 0 < b) {S : Set ℝ} (hS : S.Finite)
    (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η) {ξ : ℂ} (hξ : -(1 / 2) ≤ ξ.im) :
    ‖ξ + I‖ * ‖lap (Wk b f) ξ‖ ≤ 5 * (Mf / b * Real.exp ℓ) := by
  obtain ⟨c1, c2⟩ := h.Wk_continuous b
  obtain ⟨e1, e2⟩ := h.Wk_expBdd hb
  have d1 := lap_deriv (h.Wk_hasDerivAt hb.ne' hS hc) c2 e1 e2 (ξ := ξ) (by linarith)
  have e : (ξ + I) * lap (Wk b f) ξ = I * (Wk b f 0 + lap (W1k b f) ξ + lap (Wk b f) ξ) := by
    linear_combination -I * d1 + ξ * lap (Wk b f) ξ * I_mul_I
  have w0 : ‖Wk b f 0‖ ≤ Mf / b * Real.exp ℓ := by
    have := (h.Wk_le hb 0).1
    simpa using this
  have l1 := lap_le_two e2 hξ
  have l0 := lap_le_two e1 hξ
  rw [← norm_mul, e, norm_mul, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (Wk b f 0) (lap (W1k b f) ξ)
  linarith

/-- `FZ` is in the class of the solver, with a bound linear in `sup |f|`. -/
theorem CForce.FZ_class {k kp c κ : ℝ} (hk : 0 ≤ k) (hb : 0 < b) (hkp : 0 ≤ kp) (hc0 : 0 ≤ c)
    (hκ : 0 ≤ κ) {S : Set ℝ} (hS : S.Finite) (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η) {s : ℝ}
    (hs : s ≤ 1 / 2) : FClass (FZ k b kp c κ f) s (fzC k b kp c κ * (Mf * Real.exp ℓ)) := by
  have hM := h.nonneg
  refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · obtain ⟨hl, hu⟩ := abs_lt.mp hξ
    obtain ⟨c1, -⟩ := h.Wk_continuous b
    obtain ⟨e1, -⟩ := h.Wk_expBdd hb
    obtain ⟨c1', -⟩ := h.neg.Wk_continuous b
    obtain ⟨e1', -⟩ := h.neg.Wk_expBdd hb
    have dL : DifferentiableAt ℂ (lap (Wk b f)) ξ := lap_differentiableAt c1 e1 (by linarith)
    have dR0 : DifferentiableAt ℂ (lap (Wk b fun t => f (-t))) (-ξ) :=
      lap_differentiableAt c1' e1' (by rw [neg_im]; linarith)
    have hneg : DifferentiableAt ℂ (fun ζ : ℂ => -ζ) ξ := differentiableAt_id.neg
    have dR : DifferentiableAt ℂ (fun ζ : ℂ => lap (Wk b fun t => f (-t)) (-ζ)) ξ :=
      DifferentiableAt.comp ξ (g := lap (Wk b fun t => f (-t))) (f := fun ζ : ℂ => -ζ) dR0 hneg
    have dW : DifferentiableAt ℂ (What b f) ξ := dR.add dL
    have dlin : DifferentiableAt ℂ
        (fun ζ : ℂ => (b : ℂ) + ((k : ℂ) + I * c * ζ) * (2 * (1 - Complex.cos ζ))) ξ := by
      fun_prop
    have dk : DifferentiableAt ℂ (fun ζ : ℂ => (kp : ℂ) + κ * (2 * (1 - Complex.cos ζ))) ξ := by
      fun_prop
    exact ((dlin.mul dW).neg).sub (dk.mul dL)
  · have hξ' : |ξ.im| ≤ 1 / 2 := by linarith
    obtain ⟨hl, hu⟩ := abs_le.mp hξ'
    have hm := norm_m_le hξ'
    have n1 := half_le_norm_add_I hl
    have n2 := half_le_norm_sub_I hu
    have hx : ‖ξ‖ ≤ ‖ξ - I‖ + 1 := by
      have := norm_add_le (ξ - I) I
      rwa [sub_add_cancel, Complex.norm_I] at this
    have hW := h.What_le hb hS hc hξ'
    have hL := h.lap_Wk_le hb hS hc hl
    set E : ℝ := Mf * Real.exp ℓ with hE
    have hE0 : 0 ≤ E := by positivity
    have hEb : Mf / b * Real.exp ℓ = E / b := by rw [hE]; ring
    rw [hEb] at hL
    have hcoef : ‖(b : ℂ) + ((k : ℂ) + I * c * ξ) * (2 * (1 - Complex.cos ξ))‖
        ≤ ‖ξ - I‖ * (2 * (b + 8 * k) + 24 * c) := by
      have h1 : ‖(k : ℂ) + I * c * ξ‖ ≤ k + c * ‖ξ‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hk,
          Complex.norm_of_nonneg hc0]
      have h2 : ‖((k : ℂ) + I * c * ξ) * (2 * (1 - Complex.cos ξ))‖ ≤ (k + c * ‖ξ‖) * 8 := by
        rw [norm_mul]
        exact mul_le_mul h1 hm (norm_nonneg _) (by positivity)
      have h3 := norm_add_le (b : ℂ) (((k : ℂ) + I * c * ξ) * (2 * (1 - Complex.cos ξ)))
      rw [Complex.norm_of_nonneg hb.le] at h3
      nlinarith [mul_nonneg hc0 (norm_nonneg ξ), mul_nonneg hc0 (sub_nonneg.mpr hx),
        mul_nonneg hc0 (sub_nonneg.mpr n2), mul_nonneg hk (sub_nonneg.mpr n2),
        mul_nonneg hb.le (sub_nonneg.mpr n2)]
    have hkm : ‖(kp : ℂ) + κ * (2 * (1 - Complex.cos ξ))‖ ≤ kp + 8 * κ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_of_nonneg hkp, Complex.norm_of_nonneg hκ]
      nlinarith
    have hpos : 0 < ‖ξ + I‖ := by linarith
    rw [le_div_iff₀ hpos]
    have t1 : ‖(b : ℂ) + ((k : ℂ) + I * c * ξ) * (2 * (1 - Complex.cos ξ))‖ * ‖What b f ξ‖
        * ‖ξ + I‖ ≤ (2 * (b + 8 * k) + 24 * c) * (4 * E / b) := by
      have hD : 0 ≤ 2 * (b + 8 * k) + 24 * c := by positivity
      calc _ ≤ ‖ξ - I‖ * (2 * (b + 8 * k) + 24 * c) * ‖What b f ξ‖ * ‖ξ + I‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) (norm_nonneg _)
        _ = (2 * (b + 8 * k) + 24 * c) * (‖ξ + I‖ * ‖ξ - I‖ * ‖What b f ξ‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hW hD
    have t2 : ‖(kp : ℂ) + κ * (2 * (1 - Complex.cos ξ))‖ * ‖lap (Wk b f) ξ‖ * ‖ξ + I‖
        ≤ (kp + 8 * κ) * (5 * (E / b)) := by
      calc _ = ‖(kp : ℂ) + κ * (2 * (1 - Complex.cos ξ))‖ * (‖ξ + I‖ * ‖lap (Wk b f) ξ‖) := by
            ring
        _ ≤ _ := mul_le_mul hkm hL (by positivity) (by positivity)
    have hsum : ‖FZ k b kp c κ f ξ‖ ≤
        ‖(b : ℂ) + ((k : ℂ) + I * c * ξ) * (2 * (1 - Complex.cos ξ))‖ * ‖What b f ξ‖
          + ‖(kp : ℂ) + κ * (2 * (1 - Complex.cos ξ))‖ * ‖lap (Wk b f) ξ‖ := by
      unfold FZ
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_mul, norm_mul]
    have hfin : fzC k b kp c κ * E
        = (2 * (b + 8 * k) + 24 * c) * (4 * E / b) + (kp + 8 * κ) * (5 * (E / b)) := by
      unfold fzC; field_simp; ring
    rw [hfin]
    calc ‖FZ k b kp c κ f ξ‖ * ‖ξ + I‖ ≤
        (‖(b : ℂ) + ((k : ℂ) + I * c * ξ) * (2 * (1 - Complex.cos ξ))‖ * ‖What b f ξ‖
          + ‖(kp : ℂ) + κ * (2 * (1 - Complex.cos ξ))‖ * ‖lap (Wk b f) ξ‖) * ‖ξ + I‖ :=
          mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
      _ ≤ _ := by rw [add_mul]; exact add_le_add t1 t2

/-! ### Linearity in the forcing -/

theorem CForce.sub_of_bound (hg : CForce g ℓ Mg) {Md : ℝ} (hd : ∀ t, ‖f t - g t‖ ≤ Md) :
    CForce (fun t => f t - g t) ℓ Md :=
  ⟨h.hℓ, h.meas.sub hg.meas, hd, fun t ht => by rw [h.supp t ht, hg.supp t ht, sub_zero]⟩

theorem CForce.AW_sub' (hg : CForce g ℓ Mg) (η : ℝ) :
    AW (fun t => f t - g t) η = AW f η - AW g η := by
  unfold AW
  rw [← integral_sub h.integrable.integrableOn hg.integrable.integrableOn]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce; ring

theorem CForce.Wk_sub' (hg : CForce g ℓ Mg) (b η : ℝ) :
    Wk b (fun t => f t - g t) η = Wk b f η - Wk b g η ∧
      W1k b (fun t => f t - g t) η = W1k b f η - W1k b g η := by
  have a1 := h.AW_sub' hg η
  have a2 := h.neg.AW_sub' hg.neg (-η)
  unfold Wk W1k
  beta_reduce
  rw [a1, a2]
  constructor <;> ring

theorem CForce.FZ_sub (hg : CForce g ℓ Mg) (hb : 0 < b) (k kp c κ : ℝ) {ξ : ℂ}
    (hξ : |ξ.im| < 1) :
    FZ k b kp c κ (fun t => f t - g t) ξ = FZ k b kp c κ f ξ - FZ k b kp c κ g ξ := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hξ
  have w : Wk b (fun t => f t - g t) = fun s => Wk b f s - Wk b g s :=
    funext fun s => (h.Wk_sub' hg b s).1
  have wr : Wk b (fun t => f (-t) - g (-t))
      = fun s => Wk b (fun t => f (-t)) s - Wk b (fun t => g (-t)) s :=
    funext fun s => (h.neg.Wk_sub' hg.neg b s).1
  have l1 := lap_sub (h.Wk_continuous b).1.measurable (hg.Wk_continuous b).1.measurable
    (h.Wk_expBdd hb).1 (hg.Wk_expBdd hb).1 (ξ := ξ) hl
  have l2 := lap_sub (h.neg.Wk_continuous b).1.measurable (hg.neg.Wk_continuous b).1.measurable
    (h.neg.Wk_expBdd hb).1 (hg.neg.Wk_expBdd hb).1 (ξ := -ξ) (by rw [neg_im]; linarith)
  unfold FZ What
  beta_reduce
  rw [w, wr, l1, l2]
  ring

end

end LatticeFracture

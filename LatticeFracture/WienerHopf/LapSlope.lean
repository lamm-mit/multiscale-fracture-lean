/-
# Divided differences of a Laplace transform

`(lap T ξ - lap T a)/(ξ - a)` is again a Laplace transform, of the tail function
`J(u) = i ∫_u^∞ T(s) e^{i a (s - u)} ds`.  If `‖T(s)‖ ≤ C e^{r s}` then
`‖J(u)‖ ≤ C/(Im a - r) · e^{r u}`: divided differences keep the class and gain a factor.
-/
import LatticeFracture.WienerHopf.Laplace
import LatticeFracture.WienerHopf.ViscWT

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The tail function whose transform is the divided difference of `lap T` at `a`. -/
noncomputable def tailJ (a : ℂ) (T : ℝ → ℂ) (u : ℝ) : ℂ :=
  I * cexp (-(I * a * u)) * (lap T a - ∫ s in (0 : ℝ)..u, T s * cexp (I * a * s))

section

variable {T : ℝ → ℂ} {C r : ℝ} {a : ℂ}

theorem tailJ_zero (a : ℂ) (T : ℝ → ℂ) : tailJ a T 0 = I * lap T a := by
  unfold tailJ; simp

theorem tailJ_hasDerivAt (hT : Continuous T) (a : ℂ) (u : ℝ) :
    HasDerivAt (tailJ a T) (-(I * a) * tailJ a T u - I * T u) u := by
  have hg : Continuous fun s : ℝ => T s * cexp (I * a * s) := hT.mul (by fun_prop)
  have h1 : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, T s * cexp (I * a * s))
      (T u * cexp (I * a * u)) u :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have h2 : HasDerivAt (fun u : ℝ => cexp (-(I * a * u))) (-(I * a) * cexp (-(I * a * u))) u := by
    have h := ((hasDerivAt_id (u : ℂ)).const_mul (-(I * a))).cexp.comp_ofReal
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp only [id]; ring_nf
    · simp only [id]; ring_nf
  have h3 := (h2.const_mul I).fun_mul ((hasDerivAt_const u (lap T a)).fun_sub h1)
  unfold tailJ
  refine h3.congr_deriv ?_
  have hE : cexp (-(I * a * u)) * cexp (I * a * u) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (-(I * T u)) * hE

theorem tailJ_continuous (hT : Continuous T) (a : ℂ) : Continuous (tailJ a T) :=
  continuous_iff_continuousAt.mpr fun u => (tailJ_hasDerivAt hT a u).continuousAt

theorem tailJ_expBdd (hT : Continuous T) (hb : ExpBdd T C r) (ha : r < a.im) :
    ExpBdd (tailJ a T) (C / (a.im - r)) r := by
  intro u hu
  have hpos : 0 < a.im - r := sub_pos.mpr ha
  have hi0 := lap_integrableOn hT hb ha
  have e : lap T a - ∫ s in (0 : ℝ)..u, T s * cexp (I * a * s)
      = ∫ s in Ioi u, T s * cexp (I * a * s) := by
    unfold lap
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hi0 hu]; ring
  have hgi : IntegrableOn (fun s : ℝ => C * Real.exp (-(a.im - r) * s)) (Ioi u) :=
    (exp_neg_integrableOn_Ioi u hpos).const_mul C
  have h1 : ‖∫ s in Ioi u, T s * cexp (I * a * s)‖
      ≤ ∫ s in Ioi u, C * Real.exp (-(a.im - r) * s) := by
    refine norm_integral_le_of_norm_le hgi ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
    have hs0 : 0 ≤ s := hu.trans (le_of_lt hs)
    rw [norm_mul, norm_cexp_I_mul]
    calc ‖T s‖ * Real.exp (-(a.im * s)) ≤ C * Real.exp (r * s) * Real.exp (-(a.im * s)) :=
          mul_le_mul_of_nonneg_right (hb s hs0) (Real.exp_nonneg _)
      _ = C * Real.exp (-(a.im - r) * s) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : ∫ s in Ioi u, C * Real.exp (-(a.im - r) * s)
      = C / (a.im - r) * Real.exp (-(a.im - r) * u) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) u]
    field_simp
  unfold tailJ
  rw [e, norm_mul, norm_mul, Complex.norm_I, one_mul]
  have e1 : ‖cexp (-(I * a * u))‖ = Real.exp (a.im * u) := by
    rw [Complex.norm_exp]; congr 1; simp
  rw [e1]
  calc Real.exp (a.im * u) * ‖∫ s in Ioi u, T s * cexp (I * a * s)‖
      ≤ Real.exp (a.im * u) * (C / (a.im - r) * Real.exp (-(a.im - r) * u)) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Real.exp_nonneg _)
    _ = C / (a.im - r) * Real.exp (r * u) := by
        rw [mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- `(ξ - a) · lap J = lap T ξ - lap T a`. -/
theorem lap_tailJ (hT : Continuous T) (hb : ExpBdd T C r) (ha : r < a.im) {ξ : ℂ}
    (hξ : r < ξ.im) : (ξ - a) * lap (tailJ a T) ξ = lap T ξ - lap T a := by
  have hpos : 0 < a.im - r := sub_pos.mpr ha
  have hC : 0 ≤ C := hb.nonneg
  have hJb := tailJ_expBdd hT hb ha
  have hJc := tailJ_continuous hT a
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = ‖a‖ * (C / (a.im - r)) + C + C / (a.im - r) := ⟨_, rfl⟩
  have hCC : C / (a.im - r) ≤ C' := by
    rw [hC']
    have : 0 ≤ ‖a‖ * (C / (a.im - r)) := by positivity
    linarith
  have hb1 : ExpBdd (tailJ a T) C' r := fun s hs =>
    (hJb s hs).trans (mul_le_mul_of_nonneg_right hCC (Real.exp_nonneg _))
  have hb2 : ExpBdd (fun u => -(I * a) * tailJ a T u - I * T u) C' r := by
    intro s hs
    have t1 : ‖-(I * a) * tailJ a T s‖ ≤ ‖a‖ * (C / (a.im - r) * Real.exp (r * s)) := by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_left (hJb s hs) (norm_nonneg _)
    have t2 : ‖I * T s‖ ≤ C * Real.exp (r * s) := by
      rw [norm_mul, Complex.norm_I, one_mul]; exact hb s hs
    have hd : 0 ≤ C / (a.im - r) * Real.exp (r * s) := by positivity
    calc ‖-(I * a) * tailJ a T s - I * T s‖ ≤ ‖-(I * a) * tailJ a T s‖ + ‖I * T s‖ :=
          norm_sub_le _ _
      _ ≤ ‖a‖ * (C / (a.im - r) * Real.exp (r * s)) + C * Real.exp (r * s) := add_le_add t1 t2
      _ ≤ C' * Real.exp (r * s) := by rw [hC']; nlinarith
  have hcont : Continuous fun u => -(I * a) * tailJ a T u - I * T u :=
    (continuous_const.mul hJc).sub (continuous_const.mul hT)
  have key := lap_deriv (fun s => tailJ_hasDerivAt hT a s) hcont hb1 hb2 hξ
  have i1 := lap_integrableOn hJc hJb hξ
  have i2 := lap_integrableOn hT hb hξ
  have hlin : lap (fun u => -(I * a) * tailJ a T u - I * T u) ξ
      = -(I * a) * lap (tailJ a T) ξ - I * lap T ξ := by
    unfold lap
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce; ring
  rw [hlin, tailJ_zero] at key
  have hI : I ≠ 0 := I_ne_zero
  have : I * ((ξ - a) * lap (tailJ a T) ξ) = I * (lap T ξ - lap T a) := by
    linear_combination key
  exact mul_left_cancel₀ hI this

/-- **The divided difference of a Laplace transform is the transform of the tail function.** -/
theorem dslope_lap (hT : Continuous T) (hb : ExpBdd T C r) (ha : r < a.im) {ξ : ℂ}
    (hξ : r < ξ.im) : dslope (lap T) a ξ = lap (tailJ a T) ξ := by
  have hne : ∀ z : ℂ, r < z.im → z ≠ a → dslope (lap T) a z = lap (tailJ a T) z := by
    intro z hz hza
    rw [dslope_of_ne _ hza, slope_def_field, ← lap_tailJ hT hb ha hz,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hza)]
  by_cases h : ξ = a
  · subst h
    have hopen : {z : ℂ | r < z.im} ∈ 𝓝 ξ :=
      (isOpen_lt continuous_const continuous_im).mem_nhds hξ
    have hc1 : ContinuousAt (dslope (lap T) ξ) ξ :=
      continuousAt_dslope_same.mpr (lap_differentiableAt hT hb hξ)
    have hc2 : ContinuousAt (lap (tailJ ξ T)) ξ :=
      (lap_differentiableAt (tailJ_continuous hT ξ) (tailJ_expBdd hT hb ha) hξ).continuousAt
    have hev : dslope (lap T) ξ =ᶠ[𝓝[≠] ξ] lap (tailJ ξ T) := by
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with z hz hzne
      exact hne z hz hzne
    have t1 : Tendsto (dslope (lap T) ξ) (𝓝[≠] ξ) (𝓝 (dslope (lap T) ξ ξ)) :=
      hc1.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (dslope (lap T) ξ) (𝓝[≠] ξ) (𝓝 (lap (tailJ ξ T) ξ)) :=
      (hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
    exact tendsto_nhds_unique t1 t2
  · exact hne ξ hξ h

end

end LatticeFracture

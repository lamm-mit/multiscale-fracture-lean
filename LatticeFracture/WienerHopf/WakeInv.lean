/-
# Explicit inverse transforms for the wake

Two elementary functions on the real line and their transforms on a line `Im ξ = y`,
`-1 < y < 0`:

* `s` for `s ≤ 0`, `s e^{-s}` for `s > 0`, with transform `1/ξ² - 1/(ξ+i)²`;
* `i e^{-ics}` for `s ≤ 0`, `(i + (c+i)s) e^{-s}` for `s > 0`, with transform
  `1/(ξ-c) - 1/(ξ+i) - (c+i)/(ξ+i)²`.

`line_inversion` turns the computation of a transform into an inverse-transform formula
(Fourier inversion).
-/
import LatticeFracture.WienerHopf.SolutionEq
import LatticeFracture.WienerHopf.Trig

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Fourier inversion on the line `Im ξ = y`. -/
theorem line_inversion {F : ℝ → ℂ} {T : ℂ → ℂ} {y C : ℝ} (hFc : Continuous F)
    (hFi : Integrable fun s : ℝ => F s * cexp (-((y : ℂ) * s)))
    (hT : ∀ x : ℝ, T (x + y * I) = ∫ s : ℝ, F s * cexp (I * (x + y * I) * s))
    (hTb : LineBdd T y C) (η : ℝ) : F η = invT T y η := by
  have hexp : ∀ (x s : ℝ), I * ((x : ℂ) + y * I) * s = -((y : ℂ) * s) + I * x * s := by
    intro x s
    linear_combination ((y : ℂ) * s) * I_mul_I
  have hF' : ∀ x : ℝ, T (x + y * I)
      = ∫ s : ℝ, (F s * cexp (-((y : ℂ) * s))) * cexp (I * x * s) := by
    intro x
    rw [hT]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [hexp, Complex.exp_add]; ring
  have hinv := fourier_inversion' (f := fun s : ℝ => F s * cexp (-((y : ℂ) * s)))
    (F := fun x : ℝ => T (x + y * I)) (hFc.mul (by fun_prop)) hFi hF' hTb.integrable_self η
  beta_reduce at hinv
  have hT2 : invT T y η = cexp ((y : ℂ) * η)
      * (1 / (2 * Real.pi) * ∫ x : ℝ, T (x + y * I) * cexp (-(I * x * η))) := by
    unfold invT
    have e : (∫ x : ℝ, T (x + y * I) * cexp (-(I * (x + y * I) * η)))
        = cexp ((y : ℂ) * η) * ∫ x : ℝ, T (x + y * I) * cexp (-(I * x * η)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      have : -(I * ((x : ℂ) + y * I) * η) = (y : ℂ) * η + -(I * x * η) := by
        rw [hexp]; ring
      rw [this, Complex.exp_add]; ring
    rw [e]; ring
  rw [hT2, ← hinv]
  have : cexp ((y : ℂ) * η) * cexp (-((y : ℂ) * η)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (-(F η)) * this

/-- A continuous function that grows at most linearly on the left and decays like
`(1 + s) e^{-s}` on the right is integrable against `e^{-ys}`, `-1 < y < 0`. -/
theorem weighted_integrable {F : ℝ → ℂ} {y C : ℝ} (hy : -1 < y) (hy0 : y < 0) (hFc : Continuous F)
    (hneg : ∀ s : ℝ, s ≤ 0 → ‖F s‖ ≤ C * (1 + |s|))
    (hpos : ∀ s : ℝ, 0 ≤ s → ‖F s‖ ≤ C * (1 + |s|) * Real.exp (-s)) :
    Integrable fun s : ℝ => F s * cexp (-((y : ℂ) * s)) := by
  set ρ : ℝ := min (-y) (1 + y) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ1 : ρ ≤ -y := min_le_left _ _
  have hρ2 : ρ ≤ 1 + y := min_le_right _ _
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hneg 0 le_rfl)
    simpa using this
  have hint : Integrable fun s : ℝ => C * (1 + 2 / ρ) * 2 * (1 + (ρ / 2 * s) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity : ρ / 2 ≠ 0)).const_mul _
  refine hint.mono' (hFc.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  have hnorm : ‖cexp (-((y : ℂ) * s))‖ = Real.exp (-(y * s)) := by
    rw [Complex.norm_exp]; congr 1; simp
  rw [norm_mul, hnorm]
  -- the basic bound `‖F s‖ e^{-ys} ≤ C (1+|s|) e^{-ρ|s|}`
  have key : ‖F s‖ * Real.exp (-(y * s)) ≤ C * (1 + |s|) * Real.exp (-(ρ * |s|)) := by
    rcases le_total s 0 with h | h
    · have h1 := hneg s h
      have h2 : Real.exp (-(y * s)) ≤ Real.exp (-(ρ * |s|)) := by
        apply Real.exp_le_exp.mpr
        rw [abs_of_nonpos h]
        nlinarith
      exact mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
    · have h1 := hpos s h
      have h2 : Real.exp (-s) * Real.exp (-(y * s)) ≤ Real.exp (-(ρ * |s|)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [abs_of_nonneg h]
        nlinarith
      calc ‖F s‖ * Real.exp (-(y * s)) ≤ C * (1 + |s|) * Real.exp (-s) * Real.exp (-(y * s)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = C * (1 + |s|) * (Real.exp (-s) * Real.exp (-(y * s))) := by ring
        _ ≤ C * (1 + |s|) * Real.exp (-(ρ * |s|)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
  refine key.trans ?_
  set t : ℝ := ρ / 2 * |s| with ht
  have ht0 : 0 ≤ t := by positivity
  have hs : |s| = 2 / ρ * t := by rw [ht]; field_simp
  have e1 : ρ * |s| = t + t := by rw [ht]; ring
  have ht2 : (ρ / 2 * s) ^ 2 = t ^ 2 := by rw [ht, mul_pow, mul_pow, sq_abs]
  rw [ht2, e1, neg_add, Real.exp_add]
  have hq := Real.quadratic_le_exp_of_nonneg ht0
  have hexp1 : 1 + t ≤ Real.exp t := by linarith [sq_nonneg t]
  have h1 : (1 + |s|) * Real.exp (-t) ≤ 1 + 2 / ρ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t), hs]
    have : 0 ≤ 2 / ρ := by positivity
    nlinarith
  have h2 : Real.exp (-t) ≤ 2 * (1 + t ^ 2)⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos t)
      (by positivity)]
    nlinarith
  calc C * (1 + |s|) * (Real.exp (-t) * Real.exp (-t))
      = C * ((1 + |s|) * Real.exp (-t)) * Real.exp (-t) := by ring
    _ ≤ C * (1 + 2 / ρ) * (2 * (1 + t ^ 2)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2 (Real.exp_nonneg _) (by positivity)
    _ = C * (1 + 2 / ρ) * 2 * (1 + t ^ 2)⁻¹ := by ring

/-- `∫₀^∞ e^{iζs} ds = i/ζ`. -/
theorem integral_cexp_Ioi {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∫ s in Ioi (0 : ℝ), cexp (I * ζ * s) = I / ζ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have h := integral_exp_mul_complex_Ioi (a := I * ζ) (by simpa using hζ) 0
  rw [h, eq_div_iff hζ0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero I_ne_zero hζ0)]
  linear_combination (-ζ) * I_mul_I

theorem integrableOn_cexp_Ioi {ζ : ℂ} (hζ : 0 < ζ.im) :
    IntegrableOn (fun s : ℝ => cexp (I * ζ * s)) (Ioi 0) :=
  integrableOn_exp_mul_complex_Ioi (a := I * ζ) (by simpa using hζ) 0

theorem integrableOn_mul_cexp_Ioi {ζ : ℂ} (hζ : 0 < ζ.im) :
    IntegrableOn (fun s : ℝ => (s : ℂ) * cexp (I * ζ * s)) (Ioi 0) := by
  have hb : ExpBdd (fun s : ℝ => (s : ℂ)) (2 / ζ.im) (ζ.im / 2) := by
    intro s hs
    rw [Complex.norm_real, Real.norm_of_nonneg hs]
    have := Real.add_one_le_exp (ζ.im / 2 * s)
    rw [div_mul_eq_mul_div, le_div_iff₀ hζ]
    nlinarith
  exact lap_integrableOn continuous_ofReal hb (by linarith)

/-- `∫₀^∞ s e^{iζs} ds = -1/ζ²`. -/
theorem integral_mul_cexp_Ioi {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) * cexp (I * ζ * s) = -1 / ζ ^ 2 := by
  have hζ0 : ζ ^ 2 ≠ 0 := by
    apply pow_ne_zero
    rintro rfl; simp at hζ
  have h := linear_lap (-1) 0 hζ
  unfold lap at h
  have e : (fun s : ℝ => ((-(-1) * s + 0 : ℝ) : ℂ) * cexp (I * ζ * s))
      = fun s : ℝ => (s : ℂ) * cexp (I * ζ * s) := by
    funext s; simp
  rw [e] at h
  rw [eq_div_iff hζ0, mul_comm, h]
  simp

/-- Transform of a function given by two formulas on the two half lines. -/
theorem piecewise_transform {Fm Fp : ℝ → ℂ} {ξ : ℂ}
    (hi : Integrable fun s : ℝ => (if s ≤ 0 then Fm s else Fp s) * cexp (I * ξ * s)) :
    (∫ s : ℝ, (if s ≤ 0 then Fm s else Fp s) * cexp (I * ξ * s))
      = (∫ s in Ioi (0 : ℝ), Fm (-s) * cexp (I * (-ξ) * s))
        + ∫ s in Ioi (0 : ℝ), Fp s * cexp (I * ξ * s) := by
  have h1 : (∫ s in Iic (0 : ℝ), (if s ≤ 0 then Fm s else Fp s) * cexp (I * ξ * s))
      = ∫ s in Iic (0 : ℝ), Fm s * cexp (I * ξ * s) :=
    setIntegral_congr_fun measurableSet_Iic fun s hs => by
      beta_reduce; rw [if_pos (show s ≤ 0 from hs)]
  have h2 := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ => Fm s * cexp (I * ξ * s))
  rw [neg_zero] at h2
  have h3 : (∫ s in Ioi (0 : ℝ), Fm (-s) * cexp (I * ξ * ((-s : ℝ) : ℂ)))
      = ∫ s in Ioi (0 : ℝ), Fm (-s) * cexp (I * (-ξ) * s) := by
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    have : I * ξ * ((-s : ℝ) : ℂ) = I * -ξ * s := by push_cast; ring
    rw [this]
  have h4 : (∫ s in Ioi (0 : ℝ), (if s ≤ 0 then Fm s else Fp s) * cexp (I * ξ * s))
      = ∫ s in Ioi (0 : ℝ), Fp s * cexp (I * ξ * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by
      beta_reduce; rw [if_neg (not_le.mpr (show 0 < s from hs))]
  have h5 := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  rw [← h5, h1, h4, ← h3]
  exact congrArg (· + _) h2.symm

/-- The first elementary function. -/
noncomputable def F0 (s : ℝ) : ℂ := if s ≤ 0 then (s : ℂ) else (s : ℂ) * cexp (-(s : ℂ))

/-- The second elementary function, for a real pole `c`. -/
noncomputable def Fc (c : ℝ) (s : ℝ) : ℂ :=
  if s ≤ 0 then I * cexp (-(I * c * s)) else (I + ((c : ℂ) + I) * s) * cexp (-(s : ℂ))

/-- Transform of `F0`. -/
noncomputable def T0 (ξ : ℂ) : ℂ := 1 / ξ ^ 2 - 1 / (ξ + I) ^ 2

/-- Transform of `Fc c`. -/
noncomputable def Tc (c : ℝ) (ξ : ℂ) : ℂ := 1 / (ξ - c) - 1 / (ξ + I) - ((c : ℂ) + I) / (ξ + I) ^ 2

theorem norm_cexp_neg_real (s : ℝ) : ‖cexp (-(s : ℂ))‖ = Real.exp (-s) := by
  rw [Complex.norm_exp]; simp

theorem F0_continuous : Continuous F0 := by
  unfold F0
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro s hs
  have hs' : s = 0 := hs
  subst hs'; simp

theorem Fc_continuous (c : ℝ) : Continuous (Fc c) := by
  unfold Fc
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro s hs
  have hs' : s = 0 := hs
  subst hs'; simp

theorem F0_integrable {y : ℝ} (hy : -1 < y) (hy0 : y < 0) :
    Integrable fun s : ℝ => F0 s * cexp (-((y : ℂ) * s)) := by
  refine weighted_integrable (C := 1) hy hy0 F0_continuous (fun s hs => ?_) (fun s hs => ?_)
  · unfold F0; rw [if_pos hs, Complex.norm_real, Real.norm_eq_abs]; linarith
  · unfold F0
    split_ifs with h
    · have : s = 0 := le_antisymm h hs
      subst this; simp
    · rw [norm_mul, norm_cexp_neg_real, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

theorem Fc_integrable (c : ℝ) {y : ℝ} (hy : -1 < y) (hy0 : y < 0) :
    Integrable fun s : ℝ => Fc c s * cexp (-((y : ℂ) * s)) := by
  have hcI : ‖(c : ℂ) + I‖ ≤ |c| + 1 := by
    have := norm_add_le (c : ℂ) I
    rwa [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I] at this
  refine weighted_integrable (C := |c| + 2) hy hy0 (Fc_continuous c) (fun s hs => ?_)
    (fun s hs => ?_)
  · unfold Fc
    rw [if_pos hs, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    have : (-(I * (c : ℂ) * (s : ℂ))).re = 0 := by simp
    rw [this, Real.exp_zero]
    nlinarith [abs_nonneg c, abs_nonneg s]
  · have hbase : ‖I + ((c : ℂ) + I) * s‖ ≤ (|c| + 2) * (1 + |s|) := by
      have := norm_add_le I (((c : ℂ) + I) * s)
      rw [Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
      have h2 : ‖(c : ℂ) + I‖ * |s| ≤ (|c| + 1) * |s| :=
        mul_le_mul_of_nonneg_right hcI (abs_nonneg _)
      nlinarith [abs_nonneg c, abs_nonneg s]
    unfold Fc
    split_ifs with h
    · have : s = 0 := le_antisymm h hs
      subst this
      simp
      nlinarith [abs_nonneg c]
    · rw [norm_mul, norm_cexp_neg_real]
      exact mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg _)

theorem integrable_of_weighted {F : ℝ → ℂ} {y : ℝ} (hFc : Continuous F)
    (hFi : Integrable fun s : ℝ => F s * cexp (-((y : ℂ) * s))) (x : ℝ) :
    Integrable fun s : ℝ => F s * cexp (I * ((x : ℂ) + y * I) * s) := by
  refine hFi.norm.mono' (hFc.mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  apply le_of_eq
  congr 2
  simp

theorem F0_transform {y : ℝ} (hy : -1 < y) (hy0 : y < 0) (x : ℝ) :
    T0 ((x : ℂ) + y * I) = ∫ s : ℝ, F0 s * cexp (I * ((x : ℂ) + y * I) * s) := by
  set ξ : ℂ := (x : ℂ) + y * I with hξ
  have him : ξ.im = y := by rw [hξ]; simp
  have h1 : 0 < (-ξ).im := by rw [neg_im, him]; linarith
  have h2 : 0 < (ξ + I).im := by rw [add_im, him, I_im]; linarith
  have hi := integrable_of_weighted F0_continuous (F0_integrable hy hy0) x
  unfold F0 at hi ⊢
  rw [piecewise_transform hi]
  have e1 : (∫ s in Ioi (0 : ℝ), ((-s : ℝ) : ℂ) * cexp (I * (-ξ) * s))
      = -∫ s in Ioi (0 : ℝ), (s : ℂ) * cexp (I * (-ξ) * s) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce; push_cast; ring
  have e2 : (∫ s in Ioi (0 : ℝ), (s : ℂ) * cexp (-(s : ℂ)) * cexp (I * ξ * s))
      = ∫ s in Ioi (0 : ℝ), (s : ℂ) * cexp (I * (ξ + I) * s) := by
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    linear_combination (-(s : ℂ)) * I_mul_I
  rw [e1, e2, integral_mul_cexp_Ioi h1, integral_mul_cexp_Ioi h2]
  unfold T0
  rw [neg_sq]; ring

theorem Fc_transform (c : ℝ) {y : ℝ} (hy : -1 < y) (hy0 : y < 0) (x : ℝ) :
    Tc c ((x : ℂ) + y * I) = ∫ s : ℝ, Fc c s * cexp (I * ((x : ℂ) + y * I) * s) := by
  set ξ : ℂ := (x : ℂ) + y * I with hξ
  have him : ξ.im = y := by rw [hξ]; simp
  have h1 : 0 < ((c : ℂ) - ξ).im := by rw [sub_im, him, ofReal_im]; linarith
  have h2 : 0 < (ξ + I).im := by rw [add_im, him, I_im]; linarith
  have hne1 : (c : ℂ) - ξ ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
  have hne1' : ξ - (c : ℂ) ≠ 0 := by
    intro h0; apply hne1; linear_combination -h0
  have hne2 : ξ + I ≠ 0 := by intro h0; rw [h0] at h2; simp at h2
  have hi := integrable_of_weighted (Fc_continuous c) (Fc_integrable c hy hy0) x
  unfold Fc at hi ⊢
  rw [piecewise_transform hi]
  have e1 : (∫ s in Ioi (0 : ℝ), I * cexp (-(I * c * ((-s : ℝ) : ℂ))) * cexp (I * (-ξ) * s))
      = I * ∫ s in Ioi (0 : ℝ), cexp (I * ((c : ℂ) - ξ) * s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have e2 : (∫ s in Ioi (0 : ℝ), (I + ((c : ℂ) + I) * s) * cexp (-(s : ℂ)) * cexp (I * ξ * s))
      = I * (∫ s in Ioi (0 : ℝ), cexp (I * (ξ + I) * s))
        + ((c : ℂ) + I) * ∫ s in Ioi (0 : ℝ), (s : ℂ) * cexp (I * (ξ + I) * s) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrableOn_cexp_Ioi h2).const_mul I)
        ((integrableOn_mul_cexp_Ioi h2).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    have : cexp (-(s : ℂ)) * cexp (I * ξ * s) = cexp (I * (ξ + I) * s) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination (-(s : ℂ)) * I_mul_I
    rw [mul_assoc, this]; ring
  rw [e1, e2, integral_cexp_Ioi h1, integral_cexp_Ioi h2, integral_mul_cexp_Ioi h2]
  unfold Tc
  have hsq : (ξ + I) ^ 2 ≠ 0 := pow_ne_zero 2 hne2
  field_simp
  linear_combination (-(ξ + I) ^ 2 * (ξ - c) - ((c : ℂ) - ξ) * (ξ + I) * (ξ - c)) * I_mul_I

end LatticeFracture

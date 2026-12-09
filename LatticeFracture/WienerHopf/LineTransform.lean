/-
# Inverse transform along a horizontal line

`invT G y η = (1/2π) ∫ G(ξ) e^{-iξη} dx`, `ξ = x + i y`.  For `G` continuous on the line and
bounded by `C / (1 + x²)` this is bounded by `(C/2) e^{yη}`, continuous in `η`, and
differentiable under the integral sign when `ξ G` satisfies the same kind of bound.
-/
import LatticeFracture.WienerHopf.Factor

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Inverse transform of `G` along the line `Im ξ = y`. -/
noncomputable def invT (G : ℂ → ℂ) (y η : ℝ) : ℂ :=
  1 / (2 * Real.pi) * ∫ x : ℝ, G (x + y * I) * cexp (-(I * (x + y * I) * η))

/-- Continuity and decay of `G` on the line `Im ξ = y`. -/
structure LineBdd (G : ℂ → ℂ) (y C : ℝ) : Prop where
  cont : Continuous fun x : ℝ => G (x + y * I)
  bdd : ∀ x : ℝ, ‖G (x + y * I)‖ ≤ C / (1 + x ^ 2)

variable {G G₁ G₂ : ℂ → ℂ} {y C C₁ C₂ : ℝ}

theorem norm_line_kernel (x y η : ℝ) :
    ‖cexp (-(I * ((x : ℂ) + y * I) * η))‖ = Real.exp (y * η) := by
  rw [norm_cexp_neg_I_mul]; simp

theorem invT_eq_lineInt (G : ℂ → ℂ) (y η : ℝ) :
    invT G y η = 1 / (2 * Real.pi) * lineInt (fun ξ => G ξ * cexp (-(I * ξ * η))) y := rfl

theorem LineBdd.nonneg (h : LineBdd G y C) : 0 ≤ C := by
  have := (norm_nonneg _).trans (h.bdd 0)
  simpa using this

theorem LineBdd.mono (h : LineBdd G y C) (hC : C ≤ C₁) : LineBdd G y C₁ :=
  ⟨h.cont, fun x => (h.bdd x).trans (div_le_div_of_nonneg_right hC (by positivity))⟩

theorem LineBdd.integrand_continuous (h : LineBdd G y C) (η : ℝ) :
    Continuous fun x : ℝ => G (x + y * I) * cexp (-(I * (x + y * I) * η)) :=
  h.cont.mul (by fun_prop)

theorem LineBdd.integrable (h : LineBdd G y C) (η : ℝ) :
    Integrable fun x : ℝ => G (x + y * I) * cexp (-(I * (x + y * I) * η)) := by
  refine (integrable_bound_inv (C * Real.exp (y * η))).mono'
    (h.integrand_continuous η).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_line_kernel, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (h.bdd x) (Real.exp_nonneg _)

theorem LineBdd.integrable_self (h : LineBdd G y C) : Integrable fun x : ℝ => G (x + y * I) :=
  (integrable_bound_inv C).mono' h.cont.aestronglyMeasurable (Eventually.of_forall h.bdd)

theorem norm_inv_two_pi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
  have hπ := Real.pi_pos
  rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ.le]
  simp

theorem invT_norm_le (h : LineBdd G y C) (η : ℝ) : ‖invT G y η‖ ≤ C / 2 * Real.exp (y * η) := by
  have hπ := Real.pi_pos
  unfold invT
  rw [norm_mul, norm_inv_two_pi]
  have h1 : ‖∫ x : ℝ, G (x + y * I) * cexp (-(I * (x + y * I) * η))‖
      ≤ ∫ x : ℝ, C * Real.exp (y * η) * (1 + x ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_line_kernel]
    calc ‖G (↑x + ↑y * I)‖ * Real.exp (y * η) ≤ C / (1 + x ^ 2) * Real.exp (y * η) :=
          mul_le_mul_of_nonneg_right (h.bdd x) (Real.exp_nonneg _)
      _ = C * Real.exp (y * η) * (1 + x ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at h1
  calc 1 / (2 * Real.pi) * ‖∫ x : ℝ, G (x + y * I) * cexp (-(I * (x + y * I) * η))‖
      ≤ 1 / (2 * Real.pi) * (C * Real.exp (y * η) * Real.pi) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C / 2 * Real.exp (y * η) := by field_simp

theorem invT_congr (hG : ∀ x : ℝ, G₁ (x + y * I) = G₂ (x + y * I)) (η : ℝ) :
    invT G₁ y η = invT G₂ y η := by
  unfold invT
  refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [hG]

theorem invT_add (h1 : LineBdd G₁ y C₁) (h2 : LineBdd G₂ y C₂) (η : ℝ) :
    invT (fun ξ => G₁ ξ + G₂ ξ) y η = invT G₁ y η + invT G₂ y η := by
  unfold invT
  rw [← mul_add, ← integral_add (h1.integrable η) (h2.integrable η)]
  refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  ring

theorem invT_const_mul (c : ℂ) (G : ℂ → ℂ) (y η : ℝ) :
    invT (fun ξ => c * G ξ) y η = c * invT G y η := by
  unfold invT
  have e : (∫ x : ℝ, c * G (x + y * I) * cexp (-(I * (x + y * I) * η)))
      = c * ∫ x : ℝ, G (x + y * I) * cexp (-(I * (x + y * I) * η)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    ring
  rw [e]; ring

theorem invT_eq_zero (hG : ∀ x : ℝ, G (x + y * I) = 0) (η : ℝ) : invT G y η = 0 := by
  unfold invT
  have : (∫ x : ℝ, G (x + y * I) * cexp (-(I * (x + y * I) * η))) = 0 := by
    rw [← integral_zero ℝ ℂ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [hG, zero_mul]
  rw [this, mul_zero]

theorem invT_shift (G : ℂ → ℂ) (y η a : ℝ) :
    invT G y (η + a) = invT (fun ξ => G ξ * cexp (-(I * ξ * a))) y η := by
  unfold invT
  refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have e : -(I * ((x : ℂ) + y * I) * ((η + a : ℝ) : ℂ))
      = -(I * ((x : ℂ) + y * I) * a) + -(I * ((x : ℂ) + y * I) * η) := by push_cast; ring
  rw [e, Complex.exp_add]; ring

theorem LineBdd.add (h1 : LineBdd G₁ y C₁) (h2 : LineBdd G₂ y C₂) :
    LineBdd (fun ξ => G₁ ξ + G₂ ξ) y (C₁ + C₂) :=
  ⟨h1.cont.add h2.cont, fun x => by
    rw [add_div]
    exact (norm_add_le _ _).trans (add_le_add (h1.bdd x) (h2.bdd x))⟩

theorem LineBdd.const_mul (h : LineBdd G y C) (c : ℂ) : LineBdd (fun ξ => c * G ξ) y (‖c‖ * C) :=
  ⟨continuous_const.mul h.cont, fun x => by
    rw [norm_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.bdd x) (norm_nonneg _)⟩

theorem LineBdd.mul_cexp (h : LineBdd G y C) (a : ℝ) :
    LineBdd (fun ξ => G ξ * cexp (-(I * ξ * a))) y (C * Real.exp (y * a)) :=
  ⟨h.cont.mul (by fun_prop), fun x => by
    rw [norm_mul, norm_line_kernel, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (h.bdd x) (Real.exp_nonneg _)⟩

private theorem exp_near {y η₀ η : ℝ} (hη : |η - η₀| < 1) :
    Real.exp (y * η) ≤ Real.exp (|y| * (|η₀| + 1)) := by
  apply Real.exp_le_exp.mpr
  have h1 : |η| ≤ |η₀| + 1 := by
    have := abs_sub_abs_le_abs_sub η η₀
    linarith
  calc y * η ≤ |y * η| := le_abs_self _
    _ = |y| * |η| := abs_mul _ _
    _ ≤ |y| * (|η₀| + 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem invT_continuous (h : LineBdd G y C) : Continuous (invT G y) := by
  refine continuous_iff_continuousAt.mpr fun η₀ => ?_
  unfold invT
  refine ContinuousAt.mul continuousAt_const ?_
  refine continuousAt_of_dominated
    (bound := fun x : ℝ => (C * Real.exp (|y| * (|η₀| + 1))) / (1 + x ^ 2))
    (Eventually.of_forall fun η => (h.integrand_continuous η).aestronglyMeasurable) ?_
    (integrable_bound_inv _) (Eventually.of_forall fun x => by fun_prop)
  have hball : ∀ᶠ η in 𝓝 η₀, |η - η₀| < 1 := by
    have := Metric.ball_mem_nhds η₀ one_pos
    filter_upwards [this] with η hη
    simpa [Real.dist_eq] using hη
  filter_upwards [hball] with η hη
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul, norm_line_kernel, mul_div_right_comm]
  exact mul_le_mul (h.bdd x) (exp_near hη) (Real.exp_nonneg _)
    (div_nonneg h.nonneg (by positivity))

theorem invT_hasDerivAt (h : LineBdd G y C) (h1 : LineBdd (fun ξ => -(I * ξ) * G ξ) y C₁)
    (η₀ : ℝ) : HasDerivAt (invT G y) (invT (fun ξ => -(I * ξ) * G ξ) y η₀) η₀ := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ))
    (F := fun (η : ℝ) (x : ℝ) => G (x + y * I) * cexp (-(I * (x + y * I) * η)))
    (F' := fun (η : ℝ) (x : ℝ) =>
      -(I * (x + y * I)) * G (x + y * I) * cexp (-(I * (x + y * I) * η)))
    (bound := fun x : ℝ => (C₁ * Real.exp (|y| * (|η₀| + 1))) / (1 + x ^ 2))
    (x₀ := η₀) (s := Metric.ball η₀ 1) (Metric.ball_mem_nhds η₀ one_pos)
    (Eventually.of_forall fun η => (h.integrand_continuous η).aestronglyMeasurable)
    (h.integrable η₀)
    (h1.integrand_continuous η₀).aestronglyMeasurable
    ?_ (integrable_bound_inv _) ?_
  · unfold invT
    exact key.2.const_mul _
  · refine Eventually.of_forall fun x η hη => ?_
    have hη' : |η - η₀| < 1 := by simpa [Real.dist_eq] using hη
    rw [norm_mul, norm_line_kernel, mul_div_right_comm]
    exact mul_le_mul (h1.bdd x) (exp_near hη') (Real.exp_nonneg _)
      (div_nonneg h1.nonneg (by positivity))
  · refine Eventually.of_forall fun x η _ => ?_
    have hd : HasDerivAt (fun η : ℝ => cexp (-(I * ((x : ℂ) + y * I) * (η : ℂ))))
        (cexp (-(I * ((x : ℂ) + y * I) * (η : ℂ))) * -(I * ((x : ℂ) + y * I))) η := by
      have h2 : HasDerivAt (fun η : ℝ => -(I * ((x : ℂ) + y * I) * (η : ℂ)))
          (-(I * ((x : ℂ) + y * I))) η := by
        have h3 : HasDerivAt (fun η : ℝ => (η : ℂ)) 1 η := (hasDerivAt_id η).ofReal_comp
        have h4 := (h3.const_mul (I * ((x : ℂ) + y * I))).fun_neg
        simpa using h4
      exact h2.cexp
    have := hd.const_mul (G (x + y * I))
    refine this.congr_deriv ?_
    ring

end LatticeFracture

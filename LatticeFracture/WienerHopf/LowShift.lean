/-
# Evanescent response right of a force, general form

`G` analytic in the lower half plane with `‖G ξ‖ ≤ A e^{-Im ξ (a + 1)}` there (the transform
of a force supported in `η ≤ a + 1`, or `-iξ` times it).  Then for `η ≥ a + 1` the inversion
line of `G / hC` can be moved down to `Im ξ = -3`, and the result is at most
`A / (2.592 k) · e^{-3 (η - a - 1)}`.  `StepForce.FhC_shift` and `StepForce.FhC_line3` are the
case `G = sfF`; the case `G = -iξ · sfF` gives the same for the derivative.
-/
import LatticeFracture.WienerHopf.ForceRight

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem lowG_shift {G : ℂ → ℂ} {k b τ a A : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b)
    (hb1 : b < k) (hτ : 0 < τ) (hτ3 : τ ≤ 3)
    (hGd : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ G ξ)
    (hGb : ∀ ξ : ℂ, ξ.im ≤ 0 → ‖G ξ‖ ≤ A * Real.exp (-ξ.im * (a + 1)))
    {η : ℝ} (hη : a + 1 ≤ η) :
    invT (fun ξ => G ξ / hC k b ξ) (-τ) η = invT (fun ξ => G ξ / hC k b ξ) (-3) η := by
  have hA : 0 ≤ A := by
    have := (norm_nonneg _).trans (hGb 0 (by simp))
    simpa using this
  have hb0 : 0 < b := by linarith
  have hne : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ -τ → hC k b ξ ≠ 0 := fun ξ h1 h2 =>
    hC_ne_zero_strip hk hb hb1 (by linarith) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + 50 * k / b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]; have : 0 ≤ 50 * k / b := by positivity
    linarith
  obtain ⟨K', hK'⟩ := band_bound_of_far (Ψ := fun ξ => 1 / hC k b ξ) (y₁ := -3) (y₂ := -τ)
    (K := 2 / b) hX1
    (fun ξ h1 h2 => ((differentiableAt_const _).div (hC_differentiableAt k b ξ)
      (hne ξ h1 h2)).continuousAt)
    (fun ξ h1 h2 h3 => by
      have hlow := hC_far_band hk hb0 (ξ := ξ) (by rw [abs_le]; constructor <;> linarith)
        (by rw [← hX]; exact h3)
      have hx0 : 0 < |ξ.re| := by linarith
      have hp : 0 < b / 2 * |ξ.re| ^ 2 := by positivity
      rw [norm_div, norm_one, div_le_div_iff₀ (lt_of_lt_of_le hp hlow) (by positivity)]
      calc 1 * |ξ.re| ^ 2 = 2 / b * (b / 2 * |ξ.re| ^ 2) := by field_simp
        _ ≤ 2 / b * ‖hC k b ξ‖ := mul_le_mul_of_nonneg_left hlow (by positivity))
  rw [invT_eq_lineInt, invT_eq_lineInt]
  refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
  symm
  refine lineInt_eq (y₁ := -3) (y₂ := -τ) (K := A * K') (by linarith)
    (fun ξ h1 h2 => ?_) (fun ξ h1 h2 => ?_)
  · exact ((hGd ξ (by linarith)).div (hC_differentiableAt k b ξ) (hne ξ h1 h2)).mul (by fun_prop)
  · have hF := hGb ξ (by linarith)
    have hH := hK' ξ h1 h2
    have hE : Real.exp (-ξ.im * (a + 1)) * Real.exp (ξ.im * η) ≤ 1 := by
      rw [← Real.exp_add]
      have := Real.exp_le_exp.mpr (show -ξ.im * (a + 1) + ξ.im * η ≤ 0 by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -ξ.im) (sub_nonneg.mpr hη)])
      rwa [Real.exp_zero] at this
    have hK0 : 0 ≤ K' / (1 + ξ.re ^ 2) := (norm_nonneg _).trans hH
    rw [norm_mul, norm_cexp_neg_I_mul, div_eq_mul_one_div, norm_mul]
    calc ‖G ξ‖ * ‖1 / hC k b ξ‖ * Real.exp (ξ.im * η)
        ≤ A * Real.exp (-ξ.im * (a + 1)) * (K' / (1 + ξ.re ^ 2)) * Real.exp (ξ.im * η) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hF hH (norm_nonneg _)
            (by positivity)) (Real.exp_nonneg _)
      _ = A * (K' / (1 + ξ.re ^ 2))
          * (Real.exp (-ξ.im * (a + 1)) * Real.exp (ξ.im * η)) := by ring
      _ ≤ A * (K' / (1 + ξ.re ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = A * K' / (1 + ξ.re ^ 2) := by ring

theorem lowG_line3 {G : ℂ → ℂ} {k b a A : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b)
    (hb2 : b ≤ 49 / 50 * k)
    (hGb : ∀ x : ℝ, ‖G ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖ ≤ A * Real.exp (3 * (a + 1))) (η : ℝ) :
    ‖invT (fun ξ => G ξ / hC k b ξ) (-3) η‖
      ≤ A / (2.592 * k) * Real.exp (-3 * (η - a - 1)) := by
  have hA : 0 ≤ A := by
    have h0 := (norm_nonneg _).trans (hGb 0)
    exact nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)
  have hbd : ∀ x : ℝ, ‖(fun ξ => G ξ / hC k b ξ) ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖
      ≤ (A * Real.exp (3 * (a + 1)) / (6 * k)) / (1 + (0.216 * x) ^ 2) := by
    intro x
    beta_reduce
    have e : (x : ℂ) + ((-3 : ℝ) : ℂ) * I = -(((-x : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * I) := by
      push_cast; ring
    have hL := hC_line3_lower hk hb hb2 (-x)
    rw [← hC_neg, ← e] at hL
    have hpos : 0 < k * (6 + 0.28 * x ^ 2) := by positivity
    have hL' : k * (6 + 0.28 * x ^ 2) ≤ ‖hC k b ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖ := by
      have : (-x) ^ 2 = x ^ 2 := by ring
      rw [this] at hL; exact hL
    have hA' : 0 ≤ A * Real.exp (3 * (a + 1)) := by positivity
    rw [norm_div]
    calc ‖G ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖ / ‖hC k b ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖
        ≤ A * Real.exp (3 * (a + 1)) / (k * (6 + 0.28 * x ^ 2)) :=
          div_le_div₀ hA' (hGb x) hpos hL'
      _ ≤ (A * Real.exp (3 * (a + 1)) / (6 * k)) / (1 + (0.216 * x) ^ 2) := by
          rw [div_div]
          refine div_le_div_of_nonneg_left hA' (by positivity) ?_
          nlinarith [sq_nonneg x]
  have := invT_norm_le_scaled (G := fun ξ => G ξ / hC k b ξ) (y := -3)
    (A := A * Real.exp (3 * (a + 1)) / (6 * k)) (s := 0.216) (by norm_num) hbd η
  refine this.trans (le_of_eq ?_)
  have e : Real.exp (-3 * (η - a - 1)) = Real.exp (3 * (a + 1)) * Real.exp (-3 * η) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  field_simp
  ring

section

variable {a γ M : ℝ} {g₁ g₁' g₂ g₂' : ℝ → ℝ} (h : StepForce a γ M g₁ g₁' g₂ g₂')
include h

/-- The derivative of the free response right of the force: the line can be moved down. -/
theorem StepForce.FhC1_shift {k b τ : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b) (hb1 : b < k)
    (hτ : 0 < τ) (hτ3 : τ ≤ 3) {η : ℝ} (hη : a + 1 ≤ η) :
    invT (fun ξ => -(I * ξ) * sfF a g₁ g₂ ξ / hC k b ξ) (-τ) η
      = invT (fun ξ => -(I * ξ) * sfF a g₁ g₂ ξ / hC k b ξ) (-3) η := by
  have hγ := h.hγ
  refine lowG_shift (G := fun ξ => -(I * ξ) * sfF a g₁ g₂ ξ) (A := M * (4 + 1 / γ)) hk hb hb1
    hτ hτ3 (fun ξ hξ => (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => -(I * ξ)) ξ).mul
      (h.sfF_differentiableAt (by linarith))) (fun ξ hξ => ?_) hη
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
  exact h.sfF_lower_decay hξ

/-- **The derivative of the free response right of the force is evanescent.** -/
theorem StepForce.FhC1_line3 {k b : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b)
    (hb2 : b ≤ 49 / 50 * k) (η : ℝ) :
    ‖invT (fun ξ => -(I * ξ) * sfF a g₁ g₂ ξ / hC k b ξ) (-3) η‖
      ≤ M * (4 + 1 / γ) / (2.592 * k) * Real.exp (-3 * (η - a - 1)) := by
  refine lowG_line3 (G := fun ξ => -(I * ξ) * sfF a g₁ g₂ ξ) hk hb hb2 (fun x => ?_) η
  have him : ((x : ℂ) + ((-3 : ℝ) : ℂ) * I).im = -3 := line_im x (-3)
  have := h.sfF_lower_decay (ξ := (x : ℂ) + ((-3 : ℝ) : ℂ) * I) (by rw [him]; norm_num)
  rw [him] at this
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
  have e3 : Real.exp (- -3 * (a + 1)) = Real.exp (3 * (a + 1)) := by norm_num
  rwa [e3] at this

/-- **Sharp size of the transform of the force on the line `Im ξ = -3`**: the window part
enters with the weight `1/3`, the wake part with `e⁻³/3`. -/
theorem StepForce.sfF_line3_sharp {M₁ M₂ : ℝ} (hM1 : ∀ t, t ≤ a → |g₁ t| ≤ M₁)
    (hM2 : ∀ t, a ≤ t → t ≤ a + 1 → |g₂ t| ≤ M₂) (x : ℝ) :
    ‖sfF a g₁ g₂ ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖
      ≤ (M₂ / 3 + M₁ * (Real.exp (-3) / 3)) * Real.exp (3 * (a + 1)) := by
  have hγ := h.hγ
  have hM := h.M_nonneg
  set ξ : ℂ := (x : ℂ) + ((-3 : ℝ) : ℂ) * I with hξdef
  have him : ξ.im = -3 := by simp [hξdef]
  have t1 : ‖cexp (I * ξ * a) * lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)‖
      ≤ M₁ * (Real.exp (-3) / 3) * Real.exp (3 * (a + 1)) := by
    rw [norm_mul]
    have e1 : ‖cexp (I * ξ * a)‖ = Real.exp (3 * a) := by
      rw [Complex.norm_exp]; congr 1; simp [him]
    have hbd : ExpBdd (fun t : ℝ => (g₁ (a - t) : ℂ)) M₁ 0 := by
      intro t ht
      rw [Complex.norm_real, Real.norm_eq_abs]
      simpa using hM1 (a - t) (by linarith)
    have e2 := lap_norm_le hbd (ξ := -ξ) (by simp [him])
    have e3 : M₁ / ((-ξ).im - 0) ≤ M₁ / 3 := by
      refine le_of_eq ?_
      simp [him]
    have e4 : Real.exp (3 * a) = Real.exp (-3) * Real.exp (3 * (a + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    calc Real.exp (3 * a) * ‖lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)‖
        ≤ Real.exp (3 * a) * (M₁ / 3) :=
          mul_le_mul_of_nonneg_left (e2.trans e3) (Real.exp_nonneg _)
      _ = M₁ * (Real.exp (-3) / 3) * Real.exp (3 * (a + 1)) := by rw [e4]; ring
  have hM2' : 0 ≤ M₂ := (abs_nonneg _).trans (hM2 a le_rfl (by linarith))
  have t2 : ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖
      ≤ M₂ / 3 * Real.exp (3 * (a + 1)) := by
    have hle : (a : ℝ) ≤ a + 1 := by linarith
    have hpt : ∀ t ∈ Set.Icc a (a + 1), ‖(g₂ t : ℂ) * cexp (I * ξ * t)‖
        ≤ M₂ * Real.exp (3 * t) := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have e1 : ‖cexp (I * ξ * t)‖ = Real.exp (3 * t) := by
        rw [Complex.norm_exp]; congr 1; simp [him]
      rw [e1]
      exact mul_le_mul_of_nonneg_right (hM2 t ht.1 ht.2) (Real.exp_nonneg _)
    have hcont : Continuous fun t : ℝ => M₂ * Real.exp (3 * t) := by fun_prop
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall fun t ht => hpt t ⟨ht.1.le, ht.2⟩)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a + 1))
    have hprim : ∀ t ∈ Set.uIcc a (a + 1),
        HasDerivAt (fun t : ℝ => M₂ * (Real.exp (3 * t) / 3)) (M₂ * Real.exp (3 * t)) t := by
      intro t _
      have := ((Real.hasDerivAt_exp (3 * t)).comp t
        ((hasDerivAt_id t).const_mul (3 : ℝ))).div_const 3
      convert this.const_mul M₂ using 1
      simp only [Function.comp, id]
      ring
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a + 1))
    rw [h2] at h1
    refine h1.trans ?_
    have : 0 ≤ M₂ * (Real.exp (3 * a) / 3) := by positivity
    linarith
  unfold sfF
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **Sharp evanescent bound for the free response right of the force.** -/
theorem StepForce.FhC_line3_sharp {k b M₁ M₂ : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b)
    (hb2 : b ≤ 49 / 50 * k) (hM1 : ∀ t, t ≤ a → |g₁ t| ≤ M₁) (hM2 : ∀ t, a ≤ t → t ≤ a + 1 → |g₂ t| ≤ M₂) (η : ℝ) :
    ‖invT (fun ξ => sfF a g₁ g₂ ξ / hC k b ξ) (-3) η‖
      ≤ (M₂ / 3 + M₁ * (Real.exp (-3) / 3)) / (2.592 * k) * Real.exp (-3 * (η - a - 1)) :=
  lowG_line3 hk hb hb2 (h.sfF_line3_sharp hM1 hM2) η

/-- **Sharp decay constant of the transform of the force on the line `Im ξ = -3`**: only the
jump at `a`, the value at `a + 1` and the derivatives of the force enter. -/
theorem StepForce.sfF_line3_decay_sharp {J₀ J₁ D₁ D₂ : ℝ} (hJ0 : |g₁ a - g₂ a| ≤ J₀)
    (hJ1 : |g₂ (a + 1)| ≤ J₁) (hD1 : ∀ t, t ≤ a → |g₁' t| ≤ D₁)
    (hD2 : ∀ t, a ≤ t → t ≤ a + 1 → |g₂' t| ≤ D₂) (x : ℝ) :
    ‖(x : ℂ) + ((-3 : ℝ) : ℂ) * I‖ * ‖sfF a g₁ g₂ ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖
      ≤ (J₀ * Real.exp (-3) + J₁ + D₁ * (Real.exp (-3) / 3) + D₂ / 3)
        * Real.exp (3 * (a + 1)) := by
  have hγ := h.hγ
  set ξ : ℂ := (x : ℂ) + ((-3 : ℝ) : ℂ) * I with hξdef
  have him : ξ.im = -3 := by simp [hξdef]
  have hn : ∀ t : ℝ, ‖cexp (I * ξ * t)‖ = Real.exp (3 * t) := by
    intro t
    rw [Complex.norm_exp]; congr 1; simp [him]
  have e4 : Real.exp (3 * a) = Real.exp (-3) * Real.exp (3 * (a + 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hD1' : 0 ≤ D₁ := (abs_nonneg _).trans (hD1 a le_rfl)
  have hD2' : 0 ≤ D₂ := (abs_nonneg _).trans (hD2 a le_rfl (by linarith))
  -- the part behind `a`
  have hz : -γ < (-ξ).im := by rw [neg_im, him]; linarith
  have hd := lap_deriv h.f_deriv h.f'_cont h.f_bdd h.f'_bdd hz
  have hbd' : ExpBdd (fun t : ℝ => -(g₁' (a - t) : ℂ)) D₁ 0 := by
    intro t ht
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    simpa using hD1 (a - t) (by linarith)
  have l2 : ‖lap (fun t : ℝ => -(g₁' (a - t) : ℂ)) (-ξ)‖ ≤ D₁ / 3 := by
    have := lap_norm_le hbd' (ξ := -ξ) (by simp [him])
    simpa [him] using this
  -- the window
  have w2 : ‖∫ t in a..(a + 1), (g₂' t : ℂ) * cexp (I * ξ * t)‖
      ≤ D₂ / 3 * Real.exp (3 * (a + 1)) := by
    have hle : (a : ℝ) ≤ a + 1 := by linarith
    have hpt : ∀ t ∈ Set.Icc a (a + 1), ‖(g₂' t : ℂ) * cexp (I * ξ * t)‖
        ≤ D₂ * Real.exp (3 * t) := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hn]
      exact mul_le_mul_of_nonneg_right (hD2 t ht.1 ht.2) (Real.exp_nonneg _)
    have hcont : Continuous fun t : ℝ => D₂ * Real.exp (3 * t) := by fun_prop
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall fun t ht => hpt t ⟨ht.1.le, ht.2⟩)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a + 1))
    have hprim : ∀ t ∈ Set.uIcc a (a + 1),
        HasDerivAt (fun t : ℝ => D₂ * (Real.exp (3 * t) / 3)) (D₂ * Real.exp (3 * t)) t := by
      intro t _
      have := ((Real.hasDerivAt_exp (3 * t)).comp t
        ((hasDerivAt_id t).const_mul (3 : ℝ))).div_const 3
      convert this.const_mul D₂ using 1
      simp only [Function.comp, id]
      ring
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a + 1))
    rw [h2] at h1
    refine h1.trans ?_
    have : 0 ≤ D₂ * (Real.exp (3 * a) / 3) := by positivity
    linarith
  have hparts : I * ξ * ∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)
      = (g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ)) - (g₂ a : ℂ) * cexp (I * ξ * a)
        - ∫ t in a..(a + 1), (g₂' t : ℂ) * cexp (I * ξ * t) := by
    have hder : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
        (fun t : ℝ => (g₂ t : ℂ) * cexp (I * ξ * t))
        ((g₂' t : ℂ) * cexp (I * ξ * t) + (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))) t :=
      fun t _ => ((h.d2 t).ofReal_comp).mul (hasDerivAt_cexp_I_mul ξ t)
    have hc2 := h.c2
    have hg2 := h.g2_cont
    have i1 : IntervalIntegrable (fun t : ℝ => (g₂' t : ℂ) * cexp (I * ξ * t)) volume a
        (a + 1) := (by fun_prop : Continuous fun t : ℝ =>
          (g₂' t : ℂ) * cexp (I * ξ * t)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t : ℝ => (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))) volume a
        (a + 1) := (by fun_prop : Continuous fun t : ℝ =>
          (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))).intervalIntegrable _ _
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (i1.add i2)
    rw [intervalIntegral.integral_add i1 i2] at key
    have e : ∫ t in a..(a + 1), (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))
        = I * ξ * ∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [e] at key
    linear_combination key
  -- the identity for `i ξ F`
  have hall : I * ξ * sfF a g₁ g₂ ξ
      = ((g₁ a - g₂ a : ℝ) : ℂ) * cexp (I * ξ * a)
        + (g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ))
        + cexp (I * ξ * a) * lap (fun t : ℝ => -(g₁' (a - t) : ℂ)) (-ξ)
        - ∫ t in a..(a + 1), (g₂' t : ℂ) * cexp (I * ξ * t) := by
    unfold sfF
    have hd0 : ((g₁ (a - (0 : ℝ)) : ℝ) : ℂ) = (g₁ a : ℂ) := by simp
    rw [hd0] at hd
    push_cast at hparts ⊢
    linear_combination (-cexp (I * ξ * a)) * hd + hparts
  have e : ‖ξ‖ * ‖sfF a g₁ g₂ ξ‖ = ‖I * ξ * sfF a g₁ g₂ ξ‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  rw [e, hall]
  have b1 : ‖((g₁ a - g₂ a : ℝ) : ℂ) * cexp (I * ξ * a)‖
      ≤ J₀ * Real.exp (-3) * Real.exp (3 * (a + 1)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hn, e4]
    have := mul_le_mul_of_nonneg_right hJ0
      (by positivity : (0 : ℝ) ≤ Real.exp (-3) * Real.exp (3 * (a + 1)))
    linarith
  have b2 : ‖(g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ))‖ ≤ J₁ * Real.exp (3 * (a + 1)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hn]
    exact mul_le_mul_of_nonneg_right hJ1 (Real.exp_nonneg _)
  have b3 : ‖cexp (I * ξ * a) * lap (fun t : ℝ => -(g₁' (a - t) : ℂ)) (-ξ)‖
      ≤ D₁ * (Real.exp (-3) / 3) * Real.exp (3 * (a + 1)) := by
    rw [norm_mul, hn, e4]
    have := mul_le_mul_of_nonneg_left l2
      (by positivity : (0 : ℝ) ≤ Real.exp (-3) * Real.exp (3 * (a + 1)))
    linarith
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add b1 b2)) b3)) w2).trans (le_of_eq ?_)
  ring

end

end LatticeFracture

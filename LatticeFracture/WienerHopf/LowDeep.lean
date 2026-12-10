/-
# Evanescent response right of a force on the deeper line `Im ξ = -7/2`

Same statements as `LowShift`, with the inversion line moved down to `Im ξ = -7/2` (allowed by
the zero-free strip `hC_one_ne_zero_strip35`) and the integral of the inverse symbol bounded by
the step majorant `m35`: `(1/2π) ∫ dx / |hC(x - 7i/2)| ≤ 0.1718 / k` instead of `1 / (2.592 k)`
on `Im ξ = -3`, and the decay rate `7/2` instead of `3`.
-/
import LatticeFracture.WienerHopf.LineDeep
import LatticeFracture.WienerHopf.LowShift

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- No zero of the free-chain symbol with `0 < |Im ξ| ≤ 7/2` (`0.81 k ≤ b < k`). -/
theorem hC_ne_zero_strip35 {k b : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b) (hb1 : b < k) {ξ : ℂ}
    (him : ξ.im ≠ 0) (h3 : |ξ.im| ≤ 7 / 2) : hC k b ξ ≠ 0 := by
  rw [hC_scale hk.ne']
  refine mul_ne_zero (ofReal_ne_zero.mpr hk.ne') (hC_one_ne_zero_strip35 ?_ ?_ him h3)
  · rw [le_div_iff₀ hk]; linarith
  · rw [div_lt_one hk]; exact hb1

/-- The inverse symbol on the line `Im ξ = -7/2` is below the step majorant. -/
theorem hC_line35_inv_le {k b : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k)
    (x : ℝ) : ‖hC k b ((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I)‖⁻¹ ≤ m35 |x| / k := by
  have e : (x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I = -(((-x : ℝ) : ℂ) + ((7 / 2 : ℝ) : ℂ) * I) := by
    push_cast; ring
  have h1 := hC35_inv_le (b := b / k) (by rw [le_div_iff₀ hk]; linarith)
    (by rw [div_le_iff₀ hk]; linarith) (-x)
  rw [abs_neg] at h1
  rw [e, hC_neg, hC_scale hk.ne', norm_mul, Complex.norm_of_nonneg hk.le, mul_inv,
    div_eq_mul_inv (m35 |x|), mul_comm (m35 |x|)]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hk.le)

/-- **The evanescent bound on the line `Im ξ = -7/2`.** -/
theorem lowG_line35 {G : ℂ → ℂ} {k b a A : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b)
    (hb2 : b ≤ 49 / 50 * k)
    (hGb : ∀ x : ℝ, ‖G ((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I)‖ ≤ A * Real.exp (7 / 2 * (a + 1)))
    (η : ℝ) :
    ‖invT (fun ξ => G ξ / hC k b ξ) (-(7 / 2)) η‖
      ≤ A * 0.1718 / k * Real.exp (-(7 / 2) * (η - a - 1)) := by
  have hπ := Real.pi_pos
  have hπ1 := Real.pi_gt_d4
  have hA : 0 ≤ A := by
    have h0 := (norm_nonneg _).trans (hGb 0)
    exact nonneg_of_mul_nonneg_left h0 (Real.exp_pos _)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = A * Real.exp (7 / 2 * (a + 1)) * Real.exp (-(7 / 2) * η) / k :=
    ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  set f : ℝ → ℂ := fun x => (fun ξ => G ξ / hC k b ξ) ((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I)
    * cexp (-(I * ((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I) * η)) with hf
  have hpt : ∀ x : ℝ, ‖f x‖ ≤ B * m35 |x| := by
    intro x
    simp only [hf]
    rw [norm_mul, norm_line_kernel, norm_div, div_eq_mul_inv]
    have h1 := hC_line35_inv_le hk hb hb2 x
    have h2 := hGb x
    have hm : 0 ≤ m35 |x| / k :=
      le_trans (inv_nonneg.mpr (norm_nonneg _)) h1
    calc ‖G ((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I)‖
          * ‖hC k b ((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I)‖⁻¹ * Real.exp (-(7 / 2) * η)
        ≤ A * Real.exp (7 / 2 * (a + 1)) * (m35 |x| / k) * Real.exp (-(7 / 2) * η) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h2 h1 (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
            (Real.exp_nonneg _)
      _ = B * m35 |x| := by rw [hB]; field_simp
  have key : ‖∫ x : ℝ, f x‖ ≤ B * 1.0794 := by
    by_cases hint : Integrable f
    · have hn := hint.norm
      have h1 : ‖∫ x : ℝ, f x‖ ≤ ∫ x : ℝ, ‖f x‖ := norm_integral_le_integral_norm f
      have h2 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hn.integrableOn
        hn.integrableOn
      have h3 := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => ‖f x‖)
      rw [neg_zero] at h3
      have r1 := m35_half (u := fun x : ℝ => ‖f x‖) (A := B) hn.integrableOn
        (fun x _ => norm_nonneg _) (fun x hx => by
          have := hpt x
          rwa [abs_of_pos hx] at this)
      have r2 := m35_half (u := fun x : ℝ => ‖f (-x)‖) (A := B)
        (hn.comp_neg).integrableOn (fun x _ => norm_nonneg _) (fun x hx => by
          have := hpt (-x)
          rwa [abs_neg, abs_of_pos hx] at this)
      linarith
    · rw [integral_undef hint, norm_zero]
      positivity
  unfold invT
  rw [norm_mul, norm_inv_two_pi]
  have e : Real.exp (-(7 / 2) * (η - a - 1))
      = Real.exp (7 / 2 * (a + 1)) * Real.exp (-(7 / 2) * η) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfin : 1 / (2 * Real.pi) * (B * 1.0794) ≤ B * 0.1718 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc 1 / (2 * Real.pi) * ‖∫ x : ℝ, f x‖ ≤ 1 / (2 * Real.pi) * (B * 1.0794) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ ≤ B * 0.1718 := hfin
    _ = A * 0.1718 / k * Real.exp (-(7 / 2) * (η - a - 1)) := by
        rw [hB, e]; field_simp

/-- Far field of the symbol of the stiff chain in the band `|Im ξ| ≤ 7/2`. -/
theorem hC_far_band35 {k b : ℝ} (hk : 0 < k) (hb : 0 < b) {ξ : ℂ} (h3 : |ξ.im| ≤ 7 / 2)
    (hre : 1 + 50 * k / b ≤ |ξ.re|) : b / 2 * |ξ.re| ^ 2 ≤ ‖hC k b ξ‖ := by
  have h50 : 0 ≤ 50 * k / b := by positivity
  have hx0 : 0 < |ξ.re| := by linarith
  have h1 : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
  have hcos : ‖Complex.cos ξ‖ ≤ 16.574 := by
    have e : ξ = (ξ.re : ℂ) + (ξ.im : ℂ) * I := (Complex.re_add_im ξ).symm
    rw [e]
    refine (norm_cos_le_cosh _ _).trans (le_trans ?_ sinh_cosh_seven_half.2)
    rw [Real.cosh_le_cosh, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2)]
    exact h3
  have e : hC k b ξ = -((b : ℂ) * ξ ^ 2 - 2 * k * (1 - Complex.cos ξ)) := by
    unfold hC; ring
  have t1 : ‖(b : ℂ) * ξ ^ 2‖ = b * ‖ξ‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hb.le]
  have t2 : ‖(2 : ℂ) * k * (1 - Complex.cos ξ)‖ ≤ 2 * k * 17.574 := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hk.le]
    have : ‖(1 : ℂ) - Complex.cos ξ‖ ≤ 1 + ‖Complex.cos ξ‖ := by
      calc ‖(1 : ℂ) - Complex.cos ξ‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.cos ξ‖ := norm_sub_le _ _
        _ = 1 + ‖Complex.cos ξ‖ := by rw [norm_one]
    have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2']
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t3 := norm_sub_norm_le ((b : ℂ) * ξ ^ 2) (2 * k * (1 - Complex.cos ξ))
  rw [e, norm_neg]
  rw [t1] at t3
  have hsq : |ξ.re| ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hx0.le h1 2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 50 * k / b := ⟨_, rfl⟩
  have e100 : 100 * k / b = 2 * t := by rw [ht]; ring
  rw [← ht] at hre h50
  have hpw := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + t) hre 2
  have hbig : 1 + 100 * k / b ≤ |ξ.re| ^ 2 := by rw [e100]; nlinarith
  have hbb : b * (100 * k / b) = 100 * k := by field_simp
  nlinarith


/-- Right of the support the inversion line can be moved down to `Im ξ = -7/2`. -/
theorem lowG_shift35 {G : ℂ → ℂ} {k b τ a A : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b)
    (hb1 : b < k) (hτ : 0 < τ) (hτ3 : τ ≤ 7 / 2)
    (hGd : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ G ξ)
    (hGb : ∀ ξ : ℂ, ξ.im ≤ 0 → ‖G ξ‖ ≤ A * Real.exp (-ξ.im * (a + 1)))
    {η : ℝ} (hη : a + 1 ≤ η) :
    invT (fun ξ => G ξ / hC k b ξ) (-τ) η = invT (fun ξ => G ξ / hC k b ξ) (-(7 / 2)) η := by
  have hA : 0 ≤ A := by
    have := (norm_nonneg _).trans (hGb 0 (by simp))
    simpa using this
  have hb0 : 0 < b := by linarith
  have hne : ∀ ξ : ℂ, -(7 / 2) ≤ ξ.im → ξ.im ≤ -τ → hC k b ξ ≠ 0 := fun ξ h1 h2 =>
    hC_ne_zero_strip35 hk hb hb1 (by linarith) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + 50 * k / b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]; have : 0 ≤ 50 * k / b := by positivity
    linarith
  obtain ⟨K', hK'⟩ := band_bound_of_far (Ψ := fun ξ => 1 / hC k b ξ) (y₁ := -(7 / 2)) (y₂ := -τ)
    (K := 2 / b) hX1
    (fun ξ h1 h2 => ((differentiableAt_const _).div (hC_differentiableAt k b ξ)
      (hne ξ h1 h2)).continuousAt)
    (fun ξ h1 h2 h3 => by
      have hlow := hC_far_band35 hk hb0 (ξ := ξ) (by rw [abs_le]; constructor <;> linarith)
        (by rw [← hX]; exact h3)
      have hx0 : 0 < |ξ.re| := by linarith
      have hp : 0 < b / 2 * |ξ.re| ^ 2 := by positivity
      rw [norm_div, norm_one, div_le_div_iff₀ (lt_of_lt_of_le hp hlow) (by positivity)]
      calc 1 * |ξ.re| ^ 2 = 2 / b * (b / 2 * |ξ.re| ^ 2) := by field_simp
        _ ≤ 2 / b * ‖hC k b ξ‖ := mul_le_mul_of_nonneg_left hlow (by positivity))
  rw [invT_eq_lineInt, invT_eq_lineInt]
  refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
  symm
  refine lineInt_eq (y₁ := -(7 / 2)) (y₂ := -τ) (K := A * K') (by linarith)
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



section

variable {a γ M : ℝ} {g₁ g₁' g₂ g₂' : ℝ → ℝ} (h : StepForce a γ M g₁ g₁' g₂ g₂')
include h

/-- Right of the force the inversion line of `F / hC` can be moved down to `Im ξ = -7/2`. -/
theorem StepForce.FhC_shift35 {k b τ : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b) (hb1 : b < k)
    (hτ : 0 < τ) (hτ3 : τ ≤ 7 / 2) {η : ℝ} (hη : a + 1 ≤ η) :
    invT (fun ξ => sfF a g₁ g₂ ξ / hC k b ξ) (-τ) η
      = invT (fun ξ => sfF a g₁ g₂ ξ / hC k b ξ) (-(7 / 2)) η := by
  have hγ := h.hγ
  exact lowG_shift35 (G := fun ξ => sfF a g₁ g₂ ξ) (A := M * (1 / γ + 1)) hk hb hb1 hτ hτ3
    (fun ξ hξ => h.sfF_differentiableAt (by linarith)) (fun ξ hξ => h.sfF_lower hξ) hη

/-- The same for the derivative of the free response. -/
theorem StepForce.FhC1_shift35 {k b τ : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b) (hb1 : b < k)
    (hτ : 0 < τ) (hτ3 : τ ≤ 7 / 2) {η : ℝ} (hη : a + 1 ≤ η) :
    invT (fun ξ => -(I * ξ) * sfF a g₁ g₂ ξ / hC k b ξ) (-τ) η
      = invT (fun ξ => -(I * ξ) * sfF a g₁ g₂ ξ / hC k b ξ) (-(7 / 2)) η := by
  have hγ := h.hγ
  refine lowG_shift35 (G := fun ξ => -(I * ξ) * sfF a g₁ g₂ ξ) (A := M * (4 + 1 / γ)) hk hb hb1
    hτ hτ3 (fun ξ hξ => (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => -(I * ξ)) ξ).mul
      (h.sfF_differentiableAt (by linarith))) (fun ξ hξ => ?_) hη
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
  exact h.sfF_lower_decay hξ

/-- **Sharp size of the transform of the force on the line `Im ξ = -7/2`**: the window part
enters with the weight `2/7`, the wake part with `2e^{-7/2}/7`. -/
theorem StepForce.sfF_line35_sharp {M₁ M₂ : ℝ} (hM1 : ∀ t, t ≤ a → |g₁ t| ≤ M₁)
    (hM2 : ∀ t, a ≤ t → t ≤ a + 1 → |g₂ t| ≤ M₂) (x : ℝ) :
    ‖sfF a g₁ g₂ ((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I)‖
      ≤ (M₂ / (7 / 2) + M₁ * (Real.exp (-(7 / 2)) / (7 / 2))) * Real.exp (7 / 2 * (a + 1)) := by
  have hγ := h.hγ
  have hM := h.M_nonneg
  set ξ : ℂ := (x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I with hξdef
  have him : ξ.im = -(7 / 2) := by simp [hξdef]
  have t1 : ‖cexp (I * ξ * a) * lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)‖
      ≤ M₁ * (Real.exp (-(7 / 2)) / (7 / 2)) * Real.exp (7 / 2 * (a + 1)) := by
    rw [norm_mul]
    have e1 : ‖cexp (I * ξ * a)‖ = Real.exp (7 / 2 * a) := by
      rw [Complex.norm_exp]; congr 1; simp [him]
    have hbd : ExpBdd (fun t : ℝ => (g₁ (a - t) : ℂ)) M₁ 0 := by
      intro t ht
      rw [Complex.norm_real, Real.norm_eq_abs]
      simpa using hM1 (a - t) (by linarith)
    have e2 := lap_norm_le hbd (ξ := -ξ) (by simp [him])
    have e3 : M₁ / ((-ξ).im - 0) ≤ M₁ / (7 / 2) := by
      refine le_of_eq ?_
      simp [him]
    have e4 : Real.exp (7 / 2 * a) = Real.exp (-(7 / 2)) * Real.exp (7 / 2 * (a + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    calc Real.exp (7 / 2 * a) * ‖lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)‖
        ≤ Real.exp (7 / 2 * a) * (M₁ / (7 / 2)) :=
          mul_le_mul_of_nonneg_left (e2.trans e3) (Real.exp_nonneg _)
      _ = M₁ * (Real.exp (-(7 / 2)) / (7 / 2)) * Real.exp (7 / 2 * (a + 1)) := by rw [e4]; ring
  have hM2' : 0 ≤ M₂ := (abs_nonneg _).trans (hM2 a le_rfl (by linarith))
  have t2 : ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖
      ≤ M₂ / (7 / 2) * Real.exp (7 / 2 * (a + 1)) := by
    have hle : (a : ℝ) ≤ a + 1 := by linarith
    have hpt : ∀ t ∈ Set.Icc a (a + 1), ‖(g₂ t : ℂ) * cexp (I * ξ * t)‖
        ≤ M₂ * Real.exp (7 / 2 * t) := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have e1 : ‖cexp (I * ξ * t)‖ = Real.exp (7 / 2 * t) := by
        rw [Complex.norm_exp]; congr 1; simp [him]
      rw [e1]
      exact mul_le_mul_of_nonneg_right (hM2 t ht.1 ht.2) (Real.exp_nonneg _)
    have hcont : Continuous fun t : ℝ => M₂ * Real.exp (7 / 2 * t) := by fun_prop
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall fun t ht => hpt t ⟨ht.1.le, ht.2⟩)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a + 1))
    have hprim : ∀ t ∈ Set.uIcc a (a + 1),
        HasDerivAt (fun t : ℝ => M₂ * (Real.exp (7 / 2 * t) / (7 / 2))) (M₂ * Real.exp (7 / 2 * t)) t := by
      intro t _
      have := ((Real.hasDerivAt_exp (7 / 2 * t)).comp t
        ((hasDerivAt_id t).const_mul (7 / 2 : ℝ))).div_const (7 / 2)
      convert this.const_mul M₂ using 1
      simp only [Function.comp]
      ring
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a + 1))
    rw [h2] at h1
    refine h1.trans ?_
    have : 0 ≤ M₂ * (Real.exp (7 / 2 * a) / (7 / 2)) := by positivity
    linarith
  unfold sfF
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **Sharp evanescent bound for the free response right of the force.** -/
theorem StepForce.FhC_line35_sharp {k b M₁ M₂ : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b)
    (hb2 : b ≤ 49 / 50 * k) (hM1 : ∀ t, t ≤ a → |g₁ t| ≤ M₁) (hM2 : ∀ t, a ≤ t → t ≤ a + 1 → |g₂ t| ≤ M₂) (η : ℝ) :
    ‖invT (fun ξ => sfF a g₁ g₂ ξ / hC k b ξ) (-(7 / 2)) η‖
      ≤ (M₂ / (7 / 2) + M₁ * (Real.exp (-(7 / 2)) / (7 / 2))) * 0.1718 / k * Real.exp (-(7 / 2) * (η - a - 1)) :=
  lowG_line35 hk hb hb2 (h.sfF_line35_sharp hM1 hM2) η


end

end LatticeFracture

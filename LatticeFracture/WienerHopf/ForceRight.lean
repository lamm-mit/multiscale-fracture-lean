/-
# The response of the free stiff chain to a force, right of the force

For a step force (`ForceTransform`) that vanishes right of `a + 1`, the transform `F` is
analytic and exponentially small in the lower half plane.  For `η ≥ a + 1` the line of the
inversion of `F / hC` can therefore be moved from just below the real axis down to
`Im ξ = -3` (the symbol `hC` of the stiff chain has no zero with `0 < |Im ξ| ≤ 3`,
`SymbolStrip`), and there the inversion is at most
`M (1/γ + 1) / (2.592 k) · e^{-3 (η - a - 1)}`: right of the force the response of the free
chain is evanescent.
-/
import LatticeFracture.WienerHopf.ForceTransform
import LatticeFracture.WienerHopf.WakeExplicit
import LatticeFracture.WienerHopf.SymbolStrip

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Far field of the symbol of the stiff chain in the band `|Im ξ| ≤ 3`. -/
theorem hC_far_band {k b : ℝ} (hk : 0 < k) (hb : 0 < b) {ξ : ℂ} (h3 : |ξ.im| ≤ 3)
    (hre : 1 + 50 * k / b ≤ |ξ.re|) : b / 2 * |ξ.re| ^ 2 ≤ ‖hC k b ξ‖ := by
  have h50 : 0 ≤ 50 * k / b := by positivity
  have hx0 : 0 < |ξ.re| := by linarith
  have h1 : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
  have hcos : ‖Complex.cos ξ‖ ≤ 10.068 := by
    have e : ξ = (ξ.re : ℂ) + (ξ.im : ℂ) * I := (Complex.re_add_im ξ).symm
    rw [e]
    refine (norm_cos_le_cosh _ _).trans (le_trans ?_ sinh_cosh_three.2)
    rw [Real.cosh_le_cosh, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact h3
  have e : hC k b ξ = -((b : ℂ) * ξ ^ 2 - 2 * k * (1 - Complex.cos ξ)) := by
    unfold hC; ring
  have t1 : ‖(b : ℂ) * ξ ^ 2‖ = b * ‖ξ‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hb.le]
  have t2 : ‖(2 : ℂ) * k * (1 - Complex.cos ξ)‖ ≤ 2 * k * 11.068 := by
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

theorem hC_differentiableAt (k b : ℝ) (ξ : ℂ) : DifferentiableAt ℂ (hC k b) ξ := by
  unfold hC; fun_prop

section

variable {a γ M : ℝ} {g₁ g₁' g₂ g₂' : ℝ → ℝ} (h : StepForce a γ M g₁ g₁' g₂ g₂')
include h

/-- **The transform of the force is exponentially small in the lower half plane.** -/
theorem StepForce.sfF_lower {ξ : ℂ} (hξ : ξ.im ≤ 0) :
    ‖sfF a g₁ g₂ ξ‖ ≤ M * (1 / γ + 1) * Real.exp (-ξ.im * (a + 1)) := by
  have hγ := h.hγ
  have hM := h.M_nonneg
  have hE1 : Real.exp (-ξ.im * a) ≤ Real.exp (-ξ.im * (a + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have t1 : ‖cexp (I * ξ * a) * lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)‖
      ≤ Real.exp (-ξ.im * (a + 1)) * (M / γ) := by
    rw [norm_mul]
    have e1 : ‖cexp (I * ξ * a)‖ = Real.exp (-ξ.im * a) := by
      rw [Complex.norm_exp]; congr 1; simp
    have e2 := lap_norm_le h.f_bdd (ξ := -ξ) (by simp; linarith)
    have e3 : M / ((-ξ).im - -γ) ≤ M / γ := by
      refine div_le_div_of_nonneg_left hM hγ ?_
      simp; linarith
    rw [e1]
    exact mul_le_mul hE1 (e2.trans e3) (norm_nonneg _) (Real.exp_nonneg _)
  have t2 : ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖
      ≤ M * Real.exp (-ξ.im * (a + 1)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => (g₂ t : ℂ) * cexp (I * ξ * t)) (a := a) (b := a + 1)
      (C := M * Real.exp (-ξ.im * (a + 1))) (fun t ht => by
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have e1 : ‖cexp (I * ξ * t)‖ = Real.exp (-ξ.im * t) := by
          rw [Complex.norm_exp]; congr 1; simp
        rw [e1]
        refine mul_le_mul (h.b2 t ht.1.le ht.2).1 ?_ (Real.exp_nonneg _) hM
        refine Real.exp_le_exp.mpr ?_
        nlinarith [ht.2])
    simpa using this
  unfold sfF
  refine (norm_add_le _ _).trans ?_
  have : M * (1 / γ + 1) * Real.exp (-ξ.im * (a + 1))
      = Real.exp (-ξ.im * (a + 1)) * (M / γ) + M * Real.exp (-ξ.im * (a + 1)) := by ring
  rw [this]
  exact add_le_add t1 t2

/-- **Decay of the transform of the force along horizontal lines below the axis.** -/
theorem StepForce.sfF_lower_decay {ξ : ℂ} (hξ : ξ.im ≤ 0) :
    ‖ξ‖ * ‖sfF a g₁ g₂ ξ‖ ≤ M * (4 + 1 / γ) * Real.exp (-ξ.im * (a + 1)) := by
  have hγ := h.hγ
  have hM := h.M_nonneg
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-ξ.im * (a + 1)) := ⟨_, rfl⟩
  rw [← hE]
  have hE0 : 0 ≤ E := by rw [hE]; exact Real.exp_nonneg _
  have hexp : ∀ t : ℝ, t ≤ a + 1 → ‖cexp (I * ξ * t)‖ ≤ E := by
    intro t ht
    have e1 : ‖cexp (I * ξ * t)‖ = Real.exp (-ξ.im * t) := by
      rw [Complex.norm_exp]; congr 1; simp
    rw [e1, hE]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  -- the part behind `a`
  have hz : -γ < (-ξ).im := by rw [neg_im]; linarith
  have l2 : ‖lap (fun t : ℝ => -(g₁' (a - t) : ℂ)) (-ξ)‖ ≤ M / γ := by
    refine (lap_norm_le h.f'_bdd hz).trans ?_
    refine div_le_div_of_nonneg_left hM hγ ?_
    rw [neg_im]; linarith
  have hd := lap_deriv h.f_deriv h.f'_cont h.f_bdd h.f'_bdd hz
  have l3 : ‖ξ‖ * ‖lap (fun t : ℝ => (g₁ (a - t) : ℂ)) (-ξ)‖ ≤ M + M / γ := by
    have e : ‖ξ‖ * ‖lap (fun t : ℝ => (g₁ (a - t) : ℂ)) (-ξ)‖
        = ‖I * -ξ * lap (fun t : ℝ => (g₁ (a - t) : ℂ)) (-ξ)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, norm_neg, one_mul]
    rw [e, hd]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    have h0 : ‖((g₁ (a - (0 : ℝ)) : ℝ) : ℂ)‖ ≤ M := by
      have := h.f_bdd 0 le_rfl
      simpa using this
    linarith
  -- the window
  have w2 : ‖∫ t in a..(a + 1), (g₂' t : ℂ) * cexp (I * ξ * t)‖ ≤ M * E := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
      (f := fun t : ℝ => (g₂' t : ℂ) * cexp (I * ξ * t)) (C := M * E)
      (fun t ht => by
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (h.b2 t ht.1.le ht.2).2 (hexp t ht.2) (norm_nonneg _) hM)
    simpa using this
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
  have w3 : ‖ξ‖ * ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖ ≤ 3 * (M * E) := by
    have e : ‖ξ‖ * ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖
        = ‖I * ξ * ∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    rw [e, hparts]
    have b1 : ‖(g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ))‖ ≤ M * E := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (h.b2 (a + 1) (by linarith) le_rfl).1 (hexp (a + 1) le_rfl)
        (norm_nonneg _) hM
    have b2 : ‖(g₂ a : ℂ) * cexp (I * ξ * a)‖ ≤ M * E := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (h.b2 a le_rfl (by linarith)).1 (hexp a (by linarith)) (norm_nonneg _) hM
    have := norm_sub_le ((g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ))
      - (g₂ a : ℂ) * cexp (I * ξ * a)) (∫ t in a..(a + 1), (g₂' t : ℂ) * cexp (I * ξ * t))
    have := norm_sub_le ((g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ)))
      ((g₂ a : ℂ) * cexp (I * ξ * a))
    linarith
  unfold sfF
  have hq : 0 ≤ M + M / γ := by positivity
  calc ‖ξ‖ * ‖cexp (I * ξ * a) * lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)
          + ∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖
      ≤ ‖ξ‖ * (‖cexp (I * ξ * a)‖ * ‖lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)‖
          + ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
    _ = ‖cexp (I * ξ * a)‖ * (‖ξ‖ * ‖lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)‖)
          + ‖ξ‖ * ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖ := by ring
    _ ≤ E * (M + M / γ) + 3 * (M * E) :=
        add_le_add (mul_le_mul (hexp a (by linarith)) l3 (by positivity) hE0) w3
    _ = M * (4 + 1 / γ) * E := by ring

/-- **Right of the force the inversion line of `F / hC` can be moved down to `Im ξ = -3`.** -/
theorem StepForce.FhC_shift {k b τ : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b) (hb1 : b < k)
    (hτ : 0 < τ) (hτ3 : τ ≤ 3) {η : ℝ} (hη : a + 1 ≤ η) :
    invT (fun ξ => sfF a g₁ g₂ ξ / hC k b ξ) (-τ) η
      = invT (fun ξ => sfF a g₁ g₂ ξ / hC k b ξ) (-3) η := by
  have hγ := h.hγ
  have hM := h.M_nonneg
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
  have hcast : ((-3 : ℝ) : ℂ) = -3 := by norm_num
  refine lineInt_eq (y₁ := -3) (y₂ := -τ) (K := M * (1 / γ + 1) * K') (by linarith)
    (fun ξ h1 h2 => ?_) (fun ξ h1 h2 => ?_)
  · exact ((h.sfF_differentiableAt (by linarith)).div (hC_differentiableAt k b ξ)
      (hne ξ h1 h2)).mul (by fun_prop)
  · have hF := h.sfF_lower (ξ := ξ) (by linarith)
    have hH := hK' ξ h1 h2
    have hE : Real.exp (-ξ.im * (a + 1)) * Real.exp (ξ.im * η) ≤ 1 := by
      rw [← Real.exp_add]
      have := Real.exp_le_exp.mpr (show -ξ.im * (a + 1) + ξ.im * η ≤ 0 by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -ξ.im) (sub_nonneg.mpr hη)])
      rwa [Real.exp_zero] at this
    have hK0 : 0 ≤ K' / (1 + ξ.re ^ 2) := (norm_nonneg _).trans hH
    rw [norm_mul, norm_cexp_neg_I_mul, div_eq_mul_one_div, norm_mul]
    calc ‖sfF a g₁ g₂ ξ‖ * ‖1 / hC k b ξ‖ * Real.exp (ξ.im * η)
        ≤ M * (1 / γ + 1) * Real.exp (-ξ.im * (a + 1)) * (K' / (1 + ξ.re ^ 2))
          * Real.exp (ξ.im * η) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hF hH (norm_nonneg _)
            (by positivity)) (Real.exp_nonneg _)
      _ = M * (1 / γ + 1) * (K' / (1 + ξ.re ^ 2))
          * (Real.exp (-ξ.im * (a + 1)) * Real.exp (ξ.im * η)) := by ring
      _ ≤ M * (1 / γ + 1) * (K' / (1 + ξ.re ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = M * (1 / γ + 1) * K' / (1 + ξ.re ^ 2) := by ring

/-- **The free response right of the force is evanescent.** -/
theorem StepForce.FhC_line3 {k b : ℝ} (hk : 0 < k) (hb : 81 / 100 * k ≤ b)
    (hb2 : b ≤ 49 / 50 * k) (η : ℝ) :
    ‖invT (fun ξ => sfF a g₁ g₂ ξ / hC k b ξ) (-3) η‖
      ≤ M * (1 / γ + 1) / (2.592 * k) * Real.exp (-3 * (η - a - 1)) := by
  have hγ := h.hγ
  have hM := h.M_nonneg
  have hbd : ∀ x : ℝ, ‖(fun ξ => sfF a g₁ g₂ ξ / hC k b ξ) ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖
      ≤ (M * (1 / γ + 1) * Real.exp (3 * (a + 1)) / (6 * k)) / (1 + (0.216 * x) ^ 2) := by
    intro x
    beta_reduce
    have him : ((x : ℂ) + ((-3 : ℝ) : ℂ) * I).im = -3 := line_im x (-3)
    have hF := h.sfF_lower (ξ := (x : ℂ) + ((-3 : ℝ) : ℂ) * I) (by rw [him]; norm_num)
    rw [him] at hF
    have e : (x : ℂ) + ((-3 : ℝ) : ℂ) * I = -(((-x : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * I) := by
      push_cast; ring
    have hL := hC_line3_lower hk hb hb2 (-x)
    rw [← hC_neg, ← e] at hL
    have hpos : 0 < k * (6 + 0.28 * x ^ 2) := by positivity
    have hL' : k * (6 + 0.28 * x ^ 2) ≤ ‖hC k b ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖ := by
      have : (-x) ^ 2 = x ^ 2 := by ring
      rw [this] at hL; exact hL
    have hA : 0 ≤ M * (1 / γ + 1) * Real.exp (3 * (a + 1)) := by positivity
    rw [norm_div]
    have e3 : Real.exp (- -3 * (a + 1)) = Real.exp (3 * (a + 1)) := by norm_num
    rw [e3] at hF
    calc ‖sfF a g₁ g₂ ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖ / ‖hC k b ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖
        ≤ M * (1 / γ + 1) * Real.exp (3 * (a + 1)) / (k * (6 + 0.28 * x ^ 2)) :=
          div_le_div₀ hA hF hpos hL'
      _ ≤ (M * (1 / γ + 1) * Real.exp (3 * (a + 1)) / (6 * k)) / (1 + (0.216 * x) ^ 2) := by
          rw [div_div]
          refine div_le_div_of_nonneg_left hA (by positivity) ?_
          nlinarith [sq_nonneg x]
  have := invT_norm_le_scaled (G := fun ξ => sfF a g₁ g₂ ξ / hC k b ξ) (y := -3)
    (A := M * (1 / γ + 1) * Real.exp (3 * (a + 1)) / (6 * k)) (s := 0.216) (by norm_num) hbd η
  refine this.trans (le_of_eq ?_)
  have e : Real.exp (-3 * (η - a - 1)) = Real.exp (3 * (a + 1)) * Real.exp (-3 * η) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  field_simp
  ring

end

end LatticeFracture

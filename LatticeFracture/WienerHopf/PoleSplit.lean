/-
# Inverse transform of a function with one simple pole at `-i` below the real axis

`ℓ₀(ξ) = 1 / (ξ² + 1)` is the transform of `e^{-|s|} / 2`.  If `ℓ = c ℓ₀ + ℓ₃` on the real
axis with `ℓ₃` analytic and `O(1/x²)` in the band `-3 ≤ Im ξ ≤ 0`, then for `s ≥ 0` the
inverse transform of `ℓ` on the real axis is `c e^{-s} / 2` plus the inverse transform of `ℓ`
on the line `Im ξ = -3`: the pole is taken out exactly and the rest is as small as `ℓ` is on
the lower line.
-/
import LatticeFracture.WienerHopf.WakeInv
import LatticeFracture.WienerHopf.WakeExplicit

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem sq_add_one_ne_of_im {ξ : ℂ} (h1 : ξ.im ≠ 1) (h2 : ξ.im ≠ -1) : ξ ^ 2 + 1 ≠ 0 := by
  intro h0
  have e : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by linear_combination I_mul_I
  rw [e] at h0
  rcases mul_eq_zero.mp h0 with h3 | h3
  · have := congrArg Complex.im h3
    simp at this
    exact h2 (by linarith)
  · have := congrArg Complex.im h3
    simp at this
    exact h1 (by linarith)

/-- The function with the two poles `±i`. -/
noncomputable def ell0 (ξ : ℂ) : ℂ := 1 / (ξ ^ 2 + 1)

/-- Its inverse transform `e^{-|s|}/2`. -/
noncomputable def Fe (s : ℝ) : ℂ := if s ≤ 0 then cexp (s : ℂ) / 2 else cexp (-(s : ℂ)) / 2

theorem Fe_continuous : Continuous Fe := by
  unfold Fe
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro s hs
  have hs' : s = 0 := hs
  subst hs'; simp

theorem Fe_integrable {y : ℝ} (hy : -1 < y) (hy0 : y < 0) :
    Integrable fun s : ℝ => Fe s * cexp (-((y : ℂ) * s)) := by
  refine weighted_integrable (C := 1) hy hy0 Fe_continuous (fun s hs => ?_) (fun s hs => ?_)
  · unfold Fe
    rw [if_pos hs, norm_div, Complex.norm_exp, ofReal_re]
    have h1 : Real.exp s ≤ 1 := by
      have := Real.exp_le_exp.mpr hs
      rwa [Real.exp_zero] at this
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have := abs_nonneg s
    have h3 : Real.exp s / 2 ≤ 1 / 2 := by linarith
    linarith
  · have hE := Real.exp_pos (-s)
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hab := abs_nonneg s
    unfold Fe
    split_ifs with h
    · have : s = 0 := le_antisymm h hs
      subst this; simp; norm_num
    · rw [norm_div, norm_cexp_neg_real, h2]
      nlinarith

theorem ell0_add_one_ne {ξ : ℂ} (h : |ξ.im| < 1) : ξ ^ 2 + 1 ≠ 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  exact sq_add_one_ne_of_im (by linarith) (by linarith)

theorem Fe_transform {y : ℝ} (hy : -1 < y) (hy0 : y < 0) (x : ℝ) :
    ell0 ((x : ℂ) + y * I) = ∫ s : ℝ, Fe s * cexp (I * ((x : ℂ) + y * I) * s) := by
  set ξ : ℂ := (x : ℂ) + y * I with hξ
  have him : ξ.im = y := by rw [hξ]; simp
  have h1 : 0 < (I - ξ).im := by rw [sub_im, him, I_im]; linarith
  have h2 : 0 < (ξ + I).im := by rw [add_im, him, I_im]; linarith
  have hne1 : I - ξ ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
  have hne2 : ξ + I ≠ 0 := by intro h0; rw [h0] at h2; simp at h2
  have hi := integrable_of_weighted Fe_continuous (Fe_integrable hy hy0) x
  unfold Fe at hi ⊢
  rw [piecewise_transform hi]
  have e1 : (∫ s in Ioi (0 : ℝ), cexp (((-s : ℝ) : ℂ)) / 2 * cexp (I * (-ξ) * s))
      = 1 / 2 * ∫ s in Ioi (0 : ℝ), cexp (I * (I - ξ) * s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    have ee : (((-s : ℝ) : ℂ)) + I * (-ξ) * s = I * (I - ξ) * s := by
      push_cast
      linear_combination (-(s : ℂ)) * I_mul_I
    rw [ee]; ring
  have e2 : (∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ)) / 2 * cexp (I * ξ * s))
      = 1 / 2 * ∫ s in Ioi (0 : ℝ), cexp (I * (ξ + I) * s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    have ee : -(s : ℂ) + I * ξ * s = I * (ξ + I) * s := by
      linear_combination (-(s : ℂ)) * I_mul_I
    rw [ee]; ring
  rw [e1, e2, integral_cexp_Ioi h1, integral_cexp_Ioi h2]
  unfold ell0
  have hne3 : ξ ^ 2 + 1 ≠ 0 := ell0_add_one_ne (by rw [him, abs_lt]; constructor <;> linarith)
  have e : ξ ^ 2 + 1 = -((I - ξ) * (ξ + I)) := by linear_combination I_mul_I
  rw [e, div_eq_iff (neg_ne_zero.mpr (mul_ne_zero hne1 hne2))]
  have q1 : I / (I - ξ) * (I - ξ) = I := div_mul_cancel₀ I hne1
  have q2 : I / (ξ + I) * (ξ + I) = I := div_mul_cancel₀ I hne2
  linear_combination ((ξ + I) / 2) * q1 + ((I - ξ) / 2) * q2 + I_mul_I

theorem ell0_norm_le {ξ : ℂ} (h : |ξ.im| ≤ 1 / 2) : ‖ell0 ξ‖ ≤ 2 / (1 + ξ.re ^ 2) := by
  have hne := ell0_add_one_ne (ξ := ξ) (by linarith)
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hre : 1 + ξ.re ^ 2 - ξ.im ^ 2 ≤ ‖ξ ^ 2 + 1‖ := by
    have := Complex.re_le_norm (ξ ^ 2 + 1)
    have e : (ξ ^ 2 + 1).re = ξ.re ^ 2 - ξ.im ^ 2 + 1 := by simp [sq, Complex.mul_re]
    rw [e] at this
    linarith
  have him2 : ξ.im ^ 2 ≤ 1 / 4 := by nlinarith
  have hpos : 0 < 1 + ξ.re ^ 2 := by positivity
  unfold ell0
  rw [norm_div, norm_one, div_le_div_iff₀ (norm_pos_iff.mpr hne) hpos]
  nlinarith [sq_nonneg ξ.re]

theorem ell0_differentiableAt {ξ : ℂ} (h : ξ ^ 2 + 1 ≠ 0) : DifferentiableAt ℂ ell0 ξ := by
  have a1 : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) ξ := differentiableAt_const _
  have a2 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 + 1) ξ := by fun_prop
  exact a1.div a2 h

/-- **The inverse transform of `1/(ξ² + 1)`.** -/
theorem invT_ell0 (s : ℝ) : invT ell0 0 s = Fe s := by
  have hy : (-1 : ℝ) < -(1 / 2) := by norm_num
  have hy0 : (-(1 / 2) : ℝ) < 0 := by norm_num
  have hd : ∀ ξ : ℂ, -(1 / 2) ≤ ξ.im → ξ.im ≤ 0 → DifferentiableAt ℂ ell0 ξ := fun ξ h1 h2 =>
    ell0_differentiableAt (ell0_add_one_ne (by rw [abs_lt]; constructor <;> linarith))
  have hbd : ∀ ξ : ℂ, -(1 / 2) ≤ ξ.im → ξ.im ≤ 0 → ‖ell0 ξ‖ ≤ 2 / (1 + ξ.re ^ 2) :=
    fun ξ h1 h2 => ell0_norm_le (by rw [abs_le]; constructor <;> linarith)
  have hL : LineBdd ell0 (-(1 / 2)) 2 := by
    refine ⟨line_continuous (F := ell0) (y := -(1 / 2)) fun ξ hξ =>
      hd ξ (by linarith) (by linarith), fun x => ?_⟩
    have him : ((x : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I).im = -(1 / 2) := line_im x _
    have := hbd ((x : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I) (by linarith) (by linarith)
    rwa [line_re] at this
  have hinv := line_inversion Fe_continuous (Fe_integrable hy hy0) (Fe_transform hy hy0) hL s
  rw [hinv, invT_eq_lineInt, invT_eq_lineInt]
  refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
  symm
  refine lineInt_eq (K := 2 * Real.exp (1 / 2 * |s|)) (by norm_num)
    (fun ξ h1 h2 => ?_) (fun ξ h1 h2 => ?_)
  · exact (hd ξ h1 h2).mul (by fun_prop)
  · rw [norm_mul, norm_cexp_neg_I_mul, mul_div_right_comm]
    have he : Real.exp (ξ.im * s) ≤ Real.exp (1 / 2 * |s|) := by
      apply Real.exp_le_exp.mpr
      calc ξ.im * s ≤ |ξ.im * s| := le_abs_self _
        _ = |ξ.im| * |s| := abs_mul _ _
        _ ≤ 1 / 2 * |s| := mul_le_mul_of_nonneg_right
            (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
    exact mul_le_mul (hbd ξ h1 h2) he (Real.exp_nonneg _) (by positivity)

/-- On the line `Im ξ = -3` the inverse transform of `1/(ξ² + 1)` vanishes for `s ≥ 0`. -/
theorem invT_ell0_line3 {s : ℝ} (hs : 0 ≤ s) : invT ell0 (-3) s = 0 := by
  rw [invT_eq_lineInt]
  have h3 : (3 : ℝ) = 3 := rfl
  have := lineInt_eq_zero_lower (F := fun ξ => ell0 ξ * cexp (-(I * ξ * s))) (y₀ := 3)
    (K := 9 / 8) (by norm_num)
    (fun ξ hξ => by
      have hne : ξ ^ 2 + 1 ≠ 0 := sq_add_one_ne_of_im (by linarith) (by linarith)
      exact (ell0_differentiableAt hne).mul (by fun_prop))
    (fun ξ hξ => by
      have hn : 9 ≤ ‖ξ‖ ^ 2 := by rw [norm_sq_eq]; nlinarith [sq_nonneg ξ.re]
      have hlow : 8 / 9 * ‖ξ‖ ^ 2 ≤ ‖ξ ^ 2 + 1‖ := by
        have := norm_sub_norm_le (ξ ^ 2) (-1)
        rw [norm_pow, norm_neg, norm_one, sub_neg_eq_add] at this
        linarith
      have hpos : 0 < ‖ξ‖ ^ 2 := by linarith
      have he : Real.exp (ξ.im * s) ≤ 1 := by
        have := Real.exp_le_exp.mpr (show ξ.im * s ≤ 0 by nlinarith)
        rwa [Real.exp_zero] at this
      rw [norm_mul, norm_cexp_neg_I_mul, ← norm_sq_eq]
      unfold ell0
      rw [norm_div, norm_one]
      have h1 : 1 / ‖ξ ^ 2 + 1‖ ≤ 9 / 8 / ‖ξ‖ ^ 2 := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hlow) hpos]
        linarith
      calc 1 / ‖ξ ^ 2 + 1‖ * Real.exp (ξ.im * s) ≤ 9 / 8 / ‖ξ‖ ^ 2 * 1 :=
            mul_le_mul h1 he (Real.exp_nonneg _) (by positivity)
        _ = 9 / 8 / ‖ξ‖ ^ 2 := mul_one _)
  rw [this, mul_zero]

/-- **Taking out the pole at `-i`.** -/
theorem lamF_pole_split {ℓ ℓ₃ : ℂ → ℂ} {c : ℂ} {K₃ C : ℝ}
    (h0 : ∀ x : ℝ, ℓ (x : ℂ) = c * ell0 x + ℓ₃ x)
    (h3 : ∀ x : ℝ, ℓ₃ ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)
      = ℓ ((x : ℂ) + ((-3 : ℝ) : ℂ) * I) + (-c) * ell0 ((x : ℂ) + ((-3 : ℝ) : ℂ) * I))
    (hd : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → DifferentiableAt ℂ ℓ₃ ξ)
    (hb : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ℓ₃ ξ‖ ≤ K₃ / (1 + ξ.re ^ 2))
    (hL : LineBdd ℓ (-3) C) {s : ℝ} (hs : 0 ≤ s) :
    lamF ℓ s = c * (cexp (-(s : ℂ)) / 2) + invT ℓ (-3) s := by
  have hK3 : 0 ≤ K₃ := by
    have := (norm_nonneg _).trans (hb 0 (by simp) (by simp))
    simpa using this
  have e0 : lamF ℓ s = invT ℓ 0 s := by unfold lamF invT; simp
  have L0e : LineBdd ell0 0 2 := by
    refine ⟨line_continuous fun ξ hξ =>
      ell0_differentiableAt (ell0_add_one_ne (by rw [hξ]; simp)), fun x => ?_⟩
    have := ell0_norm_le (ξ := (x : ℂ) + ((0 : ℝ) : ℂ) * I) (by rw [line_im]; simp)
    rwa [line_re] at this
  have L03 : LineBdd ℓ₃ 0 K₃ := by
    refine ⟨line_continuous fun ξ hξ => hd ξ (by rw [hξ]; norm_num) (by rw [hξ]), fun x => ?_⟩
    have := hb ((x : ℂ) + ((0 : ℝ) : ℂ) * I) (by rw [line_im]; norm_num) (by rw [line_im])
    rwa [line_re] at this
  have e1 : invT ℓ 0 s = c * invT ell0 0 s + invT ℓ₃ 0 s := by
    rw [← invT_const_mul, ← invT_add (L0e.const_mul c) L03]
    refine invT_congr (fun x => ?_) s
    have : (x : ℂ) + ((0 : ℝ) : ℂ) * I = (x : ℂ) := by simp
    rw [this]
    exact h0 x
  have e2 : invT ℓ₃ 0 s = invT ℓ₃ (-3) s := by
    rw [invT_eq_lineInt, invT_eq_lineInt]
    refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
    symm
    refine lineInt_eq (K := K₃ * Real.exp (3 * |s|)) (by norm_num)
      (fun ξ h1 h2 => ?_) (fun ξ h1 h2 => ?_)
    · exact (hd ξ h1 h2).mul (by fun_prop)
    · rw [norm_mul, norm_cexp_neg_I_mul, mul_div_right_comm]
      have he : Real.exp (ξ.im * s) ≤ Real.exp (3 * |s|) := by
        apply Real.exp_le_exp.mpr
        calc ξ.im * s ≤ |ξ.im * s| := le_abs_self _
          _ = |ξ.im| * |s| := abs_mul _ _
          _ ≤ 3 * |s| := mul_le_mul_of_nonneg_right
              (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
      exact mul_le_mul (hb ξ h1 h2) he (Real.exp_nonneg _) (by positivity)
  have Le3 : LineBdd ell0 (-3) 9 := by
    refine ⟨line_continuous (F := ell0) (y := -3) fun ξ hξ =>
      ell0_differentiableAt (sq_add_one_ne_of_im (by linarith) (by linarith)), fun x => ?_⟩
    · have hre : 8 + x ^ 2 ≤ ‖((x : ℂ) + ((-3 : ℝ) : ℂ) * I) ^ 2 + 1‖ := by
        have := norm_sub_norm_le (((x : ℂ) + ((-3 : ℝ) : ℂ) * I) ^ 2) (-1)
        rw [norm_pow, norm_neg, norm_one, sub_neg_eq_add, norm_sq_eq, line_re, line_im] at this
        linarith
      have hpos : 0 < 1 + x ^ 2 := by positivity
      unfold ell0
      rw [norm_div, norm_one, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hre) hpos]
      nlinarith [sq_nonneg x]
  have e3 : invT ℓ₃ (-3) s = invT ℓ (-3) s + (-c) * invT ell0 (-3) s := by
    rw [← invT_const_mul, ← invT_add hL (Le3.const_mul (-c))]
    exact invT_congr h3 s
  have hFe : Fe s = cexp (-(s : ℂ)) / 2 := by
    unfold Fe
    split_ifs with h
    · have : s = 0 := le_antisymm h hs
      subst this; simp
    · rfl
  rw [e0, e1, e2, e3, invT_ell0, invT_ell0_line3 hs, hFe]
  ring

end LatticeFracture

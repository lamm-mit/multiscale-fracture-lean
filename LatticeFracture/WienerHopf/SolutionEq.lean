/-
# The profile satisfies the lattice equation

`balance`: `b U1 = k (J(η+1) - 2 J(η) + J(η-1)) - k_p V(η) + const`, an identity between
line integrals that holds because `h Φ + k_p U⁺ = 0`.  `VcF_nonpos`: `V = 0` for `η ≤ 0`
(the line can be pushed to `+i∞`).  `VcF_nonneg`: `V = J - J(0)` for `η ≥ 0` (for `Φ - U⁺`
the line can be pushed to `-i∞`).  Differentiating gives the equation of motion
(`U1cF_hasDerivAt`).
-/
import LatticeFracture.WienerHopf.Solution

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The constant `(1/2π) ∫ U⁺/(iξ)`. -/
noncomputable def V0F (σ : ℝ) (Lp : ℂ → ℂ) : ℂ :=
  1 / (2 * Real.pi) * ∫ x : ℝ, Up Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
    / (I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))

theorem invT_comb5 {A₁ A₂ A₃ A₄ A₅ : ℂ → ℂ} {y C₁ C₂ C₃ C₄ C₅ : ℝ} (h1 : LineBdd A₁ y C₁)
    (h2 : LineBdd A₂ y C₂) (h3 : LineBdd A₃ y C₃) (h4 : LineBdd A₄ y C₄) (h5 : LineBdd A₅ y C₅)
    (c₁ c₂ c₃ c₄ c₅ : ℂ) (η : ℝ) :
    invT (fun ξ => c₁ * A₁ ξ + c₂ * A₂ ξ + c₃ * A₃ ξ + c₄ * A₄ ξ + c₅ * A₅ ξ) y η
      = c₁ * invT A₁ y η + c₂ * invT A₂ y η + c₃ * invT A₃ y η + c₄ * invT A₄ y η
        + c₅ * invT A₅ y η := by
  have k1 := h1.const_mul c₁
  have k2 := h2.const_mul c₂
  have k3 := h3.const_mul c₃
  have k4 := h4.const_mul c₄
  have k5 := h5.const_mul c₅
  have s2 := k1.add k2
  have s3 := s2.add k3
  have s4 := s3.add k4
  rw [invT_add (G₁ := fun ξ => c₁ * A₁ ξ + c₂ * A₂ ξ + c₃ * A₃ ξ + c₄ * A₄ ξ)
      (G₂ := fun ξ => c₅ * A₅ ξ) s4 k5 η,
    invT_add (G₁ := fun ξ => c₁ * A₁ ξ + c₂ * A₂ ξ + c₃ * A₃ ξ) (G₂ := fun ξ => c₄ * A₄ ξ) s3 k4 η,
    invT_add (G₁ := fun ξ => c₁ * A₁ ξ + c₂ * A₂ ξ) (G₂ := fun ξ => c₃ * A₃ ξ) s2 k3 η,
    invT_add (G₁ := fun ξ => c₁ * A₁ ξ) (G₂ := fun ξ => c₂ * A₂ ξ) k1 k2 η,
    invT_const_mul, invT_const_mul, invT_const_mul, invT_const_mul, invT_const_mul]

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

/-- `V(η) = V₀ - invT (U⁺/(iξ))(η)`. -/
theorem WHData.VcF_eq (η : ℝ) :
    VcF σ Lp η = V0F σ Lp - invT (fun ξ => Up Lp ξ / (I * ξ)) (-(σ / 4)) η := by
  have hb := W.lineBdd_Up
  unfold VcF V0F invT lineInt
  rw [← mul_sub, ← integral_sub hb.integrable_self (hb.integrable η)]
  refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [KerE_eq η (W.line_ne_zero x)]
  have hne : I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero I_ne_zero (W.line_ne_zero x)
  field_simp

set_option maxHeartbeats 1000000 in
/-- **The balance identity** between the line integrals. -/
theorem WHData.balance (η : ℝ) :
    (b : ℂ) * U1cF k b kp σ Lp η
      = k * (JcF k b kp σ Lp (η + 1) - 2 * JcF k b kp σ Lp η + JcF k b kp σ Lp (η + -1))
        - kp * VcF σ Lp η + kp * V0F σ Lp := by
  obtain ⟨C, h1, h2, h3⟩ := W.lineBdd_Phi
  have h5 := W.lineBdd_Up
  have hp := h3.mul_cexp 1
  have hm := h3.mul_cexp (-1)
  have hcomb := invT_comb5 h2 hp h3 hm h5 (b : ℂ) (-(k : ℂ)) (2 * (k : ℂ)) (-(k : ℂ))
    (-(kp : ℂ)) η
  have hzero : invT (fun ξ => (b : ℂ) * (-(I * ξ) * Phi k b kp Lp ξ)
      + -(k : ℂ) * (Phi k b kp Lp ξ / (-(I * ξ)) * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
      + 2 * (k : ℂ) * (Phi k b kp Lp ξ / (-(I * ξ)))
      + -(k : ℂ) * (Phi k b kp Lp ξ / (-(I * ξ)) * cexp (-(I * ξ * ((-1 : ℝ) : ℂ))))
      + -(kp : ℂ) * (Up Lp ξ / (I * ξ))) (-(σ / 4)) η = 0 := by
    refine invT_eq_zero (fun x => ?_) η
    obtain ⟨hm1, hm2, -⟩ := W.line_mem x
    have hC0 := W.hC_ne_zero hm1 hm2
    have hne : I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) ≠ 0 :=
      mul_ne_zero I_ne_zero (W.line_ne_zero x)
    set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
    set P : ℂ := Phi k b kp Lp ξ with hP
    set u : ℂ := (I * ξ)⁻¹ with hu
    have hu1 : I * ξ * u = 1 := mul_inv_cancel₀ hne
    have hPhi : P * hC k b ξ = -(kp * Up Lp ξ) := by
      rw [hP]; unfold Phi; rw [div_mul_cancel₀ _ hC0]
    have e1 : -(I * ξ * ((1 : ℝ) : ℂ)) = -ξ * I := by push_cast; ring
    have e2 : -(I * ξ * ((-1 : ℝ) : ℂ)) = ξ * I := by push_cast; ring
    have key : (b : ℂ) * ξ ^ 2 * P + k * (cexp (-ξ * I) + cexp (ξ * I)) * P - 2 * k * P
        - kp * Up Lp ξ = 0 := by
      unfold hC at hPhi
      rw [Complex.cos] at hPhi
      linear_combination -hPhi
    have hd1 : P / (-(I * ξ)) = -(P * u) := by rw [div_neg, div_eq_mul_inv]
    have hd2 : Up Lp ξ / (I * ξ) = Up Lp ξ * u := by rw [div_eq_mul_inv]
    beta_reduce
    rw [e1, e2, hd1, hd2]
    linear_combination u * key + (I * b * ξ * P) * hu1 + (-(b * ξ ^ 2 * P * u)) * I_sq
  rw [hcomb] at hzero
  have hJp : JcF k b kp σ Lp (η + 1)
      = invT (fun ξ => Phi k b kp Lp ξ / (-(I * ξ)) * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
        (-(σ / 4)) η := invT_shift _ _ η 1
  have hJm : JcF k b kp σ Lp (η + -1)
      = invT (fun ξ => Phi k b kp Lp ξ / (-(I * ξ)) * cexp (-(I * ξ * ((-1 : ℝ) : ℂ))))
        (-(σ / 4)) η := invT_shift _ _ η (-1)
  have hV := W.VcF_eq η
  rw [hJp, hJm, hV]
  unfold U1cF JcF
  linear_combination hzero

omit W in
theorem norm_sq_eq (ξ : ℂ) : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

set_option maxHeartbeats 1000000 in
/-- `V(η) = 0` for `η ≤ 0`: the integrand is analytic in the upper half plane. -/
theorem WHData.VcF_nonpos {η : ℝ} (hη : η ≤ 0) : VcF σ Lp η = 0 := by
  have hσ := W.hσ
  have hσh := W.hσh
  set Cu : ℝ := Real.exp B * Real.exp B with hCu
  have hCu0 : 0 < Cu := by positivity
  set F : ℂ → ℂ := fun ξ => Up Lp ξ * KerE η ξ with hF
  have hdiff : ∀ ξ : ℂ, -(σ / 4) ≤ ξ.im → DifferentiableAt ℂ F ξ := fun ξ h =>
    (W.Up_differentiableAt (by linarith)).mul (KerE_differentiable η ξ)
  have hUp : ∀ ξ : ℂ, -(σ / 4) ≤ ξ.im → ‖Up Lp ξ‖ ≤ Cu / ‖ξ + I‖ := fun ξ h =>
    W.Up_bdd (by linarith)
  set K : ℝ := 4 * Cu * (|η| * Real.exp (|η| * 2)) + 2 * Cu * (1 + Real.exp |η|) with hK
  have step1 : lineInt F (-(σ / 4)) = lineInt F 1 := by
    refine lineInt_eq (K := K) (by linarith) (fun ξ h1 _ => hdiff ξ h1) (fun ξ h1 h2 => ?_)
    have hhalf : 1 / 2 ≤ ‖ξ + I‖ := half_le_norm_add_I (by linarith)
    have hu := hUp ξ h1
    have hT1 : 0 ≤ 4 * Cu * (|η| * Real.exp (|η| * 2)) := by positivity
    have hT2 : 0 ≤ 2 * Cu * (1 + Real.exp |η|) := by positivity
    have him : |ξ.im| ≤ 1 := abs_le.mpr ⟨by linarith, h2⟩
    rw [hF, norm_mul]
    rcases le_or_gt |ξ.re| 1 with hx | hx
    · have hn : ‖ξ‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im ξ).trans (by linarith)
      have hk1 : ‖KerE η ξ‖ ≤ |η| * Real.exp (|η| * 2) := by
        refine (KerE_norm_le' η ξ).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      have hu2 : ‖Up Lp ξ‖ ≤ 2 * Cu := by
        refine hu.trans ?_
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hx2 : ξ.re ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ξ.re]
      calc ‖Up Lp ξ‖ * ‖KerE η ξ‖ ≤ 2 * Cu * (|η| * Real.exp (|η| * 2)) :=
            mul_le_mul hu2 hk1 (norm_nonneg _) (by positivity)
        _ ≤ 4 * Cu * (|η| * Real.exp (|η| * 2)) / (1 + ξ.re ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have : 0 ≤ Cu * (|η| * Real.exp (|η| * 2)) := by positivity
            nlinarith
        _ ≤ K / (1 + ξ.re ^ 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    · have hx0 : 0 < |ξ.re| := by linarith
      have hξ0 : ξ ≠ 0 := by
        rintro rfl
        simp at hx0
      have hxn : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
      have hxI : |ξ.re| ≤ ‖ξ + I‖ := abs_re_le_norm_add_I ξ
      have hexp : Real.exp (ξ.im * η) ≤ Real.exp |η| := by
        apply Real.exp_le_exp.mpr
        calc ξ.im * η ≤ |ξ.im * η| := le_abs_self _
          _ = |ξ.im| * |η| := abs_mul _ _
          _ ≤ 1 * |η| := mul_le_mul_of_nonneg_right him (abs_nonneg _)
          _ = |η| := one_mul _
      have hk1 : ‖KerE η ξ‖ ≤ (1 + Real.exp |η|) / |ξ.re| := by
        refine (KerE_norm_le η hξ0).trans ?_
        exact div_le_div₀ (by positivity) (by linarith) hx0 hxn
      have hu2 : ‖Up Lp ξ‖ ≤ Cu / |ξ.re| :=
        hu.trans (div_le_div_of_nonneg_left hCu0.le hx0 hxI)
      have hx2 : 1 ≤ ξ.re ^ 2 := by rw [← sq_abs]; nlinarith
      calc ‖Up Lp ξ‖ * ‖KerE η ξ‖ ≤ Cu / |ξ.re| * ((1 + Real.exp |η|) / |ξ.re|) :=
            mul_le_mul hu2 hk1 (norm_nonneg _) (by positivity)
        _ = Cu * (1 + Real.exp |η|) / ξ.re ^ 2 := by
            rw [← sq_abs ξ.re]; field_simp
        _ ≤ 2 * Cu * (1 + Real.exp |η|) / (1 + ξ.re ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : 0 ≤ Cu * (1 + Real.exp |η|) := by positivity
            nlinarith
        _ ≤ K / (1 + ξ.re ^ 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have step2 : lineInt F 1 = 0 := by
    refine lineInt_eq_zero_upper (K := 2 * Cu) one_pos (fun ξ h => hdiff ξ (by linarith))
      (fun ξ h => ?_)
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      simp at h
      linarith
    have hn0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hnI : ‖ξ‖ ≤ ‖ξ + I‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
      simp only [add_re, I_re, add_zero, add_im, I_im]
      nlinarith
    have hu := (hUp ξ (by linarith)).trans (div_le_div_of_nonneg_left hCu0.le hn0 hnI)
    have hexp : Real.exp (ξ.im * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hη)
    have hk1 : ‖KerE η ξ‖ ≤ 2 / ‖ξ‖ :=
      (KerE_norm_le η hξ0).trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
    rw [hF, norm_mul, ← norm_sq_eq]
    calc ‖Up Lp ξ‖ * ‖KerE η ξ‖ ≤ Cu / ‖ξ‖ * (2 / ‖ξ‖) :=
          mul_le_mul hu hk1 (norm_nonneg _) (by positivity)
      _ = 2 * Cu / ‖ξ‖ ^ 2 := by field_simp
  unfold VcF
  rw [show (fun ξ => Up Lp ξ * KerE η ξ) = F from rfl, step1, step2, mul_zero]

omit W in
/-- Below the line `Im ξ = -τ` a point stays away from every real number. -/
theorem real_shift_lower {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {ξ : ℂ} (h : ξ.im ≤ -τ) (a : ℝ) :
    τ / (2 * |a| + 2) * (‖ξ‖ + 1) ≤ ‖ξ - a‖ := by
  have ha : 0 ≤ |a| := abs_nonneg a
  have h1 : τ ≤ ‖ξ - a‖ := by
    have := Complex.abs_im_le_norm (ξ - a)
    simp only [sub_im, ofReal_im, sub_zero] at this
    have h2 : τ ≤ |ξ.im| := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  have h2 : ‖ξ‖ - |a| ≤ ‖ξ - a‖ := by
    have := norm_sub_norm_le ξ (a : ℂ)
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hd : 0 < 2 * |a| + 2 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  rcases le_or_gt (2 * |a| + 1) ‖ξ‖ with hn | hn
  · have : (‖ξ‖ + 1) / 2 ≤ ‖ξ - a‖ := by linarith
    nlinarith [norm_nonneg ξ]
  · nlinarith [norm_nonneg ξ]

theorem WHData.UmF_differentiableAt {ξ : ℂ} (h : ξ.im ≤ -(σ / 4)) :
    DifferentiableAt ℂ (UmF ξ₁ ζ₁ Lp Lm) ξ := by
  have hσ := W.hσ
  have him : ξ.im ≠ 0 := by linarith
  have hden : ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (ne_zero_of_im him)) (sq_sub_ne_zero him ξ₁)
  have hLm : DifferentiableAt ℂ (fun ξ => cexp (Lm ξ)) ξ := (W.Lm_diff ξ (by linarith)).cexp
  have hnum : DifferentiableAt ℂ
      (fun ξ : ℂ => -(cN Lp * (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * (ξ - I) * cexp (Lm ξ))) ξ := by
    have h1 : DifferentiableAt ℂ (fun ξ : ℂ => cN Lp * (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * (ξ - I)) ξ := by
      fun_prop
    exact (h1.mul hLm).neg
  have hd : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) ξ := by fun_prop
  exact hnum.div hd hden

set_option maxHeartbeats 1000000 in
/-- `‖U⁻(ξ)‖ ≤ D / ‖ξ‖` below the line. -/
theorem WHData.UmF_bdd : ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ : ℂ, ξ.im ≤ -(σ / 4) →
    ‖UmF ξ₁ ζ₁ Lp Lm ξ‖ ≤ D / ‖ξ‖ := by
  have hσ := W.hσ
  have hσh := W.hσh
  have hξ₁ := W.kd.hξ
  set τ : ℝ := σ / 4 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by linarith
  set Cu : ℝ := Real.exp B * Real.exp B with hCu
  have hCu0 : 0 < Cu := by positivity
  set c₂ : ℝ := τ / (2 * |ξ₁| + 2) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  refine ⟨Cu * (1 + ζ₁ ^ 2) * (1 + 1 / τ) / c₂ ^ 2, by positivity, fun ξ h => ?_⟩
  set n : ℝ := ‖ξ‖ with hn
  have him : ξ.im ≠ 0 := by linarith
  have hnτ : τ ≤ n := by
    have := Complex.abs_im_le_norm ξ
    rw [abs_of_nonpos (by linarith)] at this
    linarith
  have hn0 : 0 < n := by linarith
  have hm := real_shift_lower hτ0 hτ1 h ξ₁
  have hp := real_shift_lower hτ0 hτ1 h (-ξ₁)
  rw [abs_neg] at hp
  have hfac : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 = (ξ - (ξ₁ : ℂ)) * (ξ - ((-ξ₁ : ℝ) : ℂ)) := by
    push_cast; ring
  have hden : n ^ 2 * (c₂ ^ 2 * (n + 1) ^ 2) ≤ ‖ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)‖ := by
    rw [norm_mul, norm_pow, hfac, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : c₂ * (n + 1) * (c₂ * (n + 1)) ≤ ‖ξ - (ξ₁ : ℂ)‖ * ‖ξ - ((-ξ₁ : ℝ) : ℂ)‖ :=
      mul_le_mul hm hp (by positivity) (norm_nonneg _)
    linarith
  have hcN := W.norm_cN_le
  have hLm := (norm_cexp_bounds (W.Lm_bdd ξ (by linarith))).1
  have hA : ‖ξ ^ 2 - (ζ₁ : ℂ) ^ 2‖ ≤ (1 + ζ₁ ^ 2) * (n + 1) ^ 2 := by
    have := norm_sub_le (ξ ^ 2) ((ζ₁ : ℂ) ^ 2)
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    nlinarith [sq_nonneg ζ₁, sq_nonneg n]
  have hI : ‖ξ - I‖ ≤ n + 1 := by
    have := norm_sub_le ξ I
    rwa [Complex.norm_I] at this
  have hnum : ‖-(cN Lp * (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * (ξ - I) * cexp (Lm ξ))‖
      ≤ Cu * (1 + ζ₁ ^ 2) * (n + 1) ^ 3 := by
    rw [norm_neg, norm_mul, norm_mul, norm_mul]
    have h1 : ‖cN Lp‖ * ‖ξ ^ 2 - (ζ₁ : ℂ) ^ 2‖ ≤ Real.exp B * ((1 + ζ₁ ^ 2) * (n + 1) ^ 2) :=
      mul_le_mul hcN hA (norm_nonneg _) (Real.exp_nonneg _)
    have h2 : ‖cN Lp‖ * ‖ξ ^ 2 - (ζ₁ : ℂ) ^ 2‖ * ‖ξ - I‖
        ≤ Real.exp B * ((1 + ζ₁ ^ 2) * (n + 1) ^ 2) * (n + 1) :=
      mul_le_mul h1 hI (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul h2 hLm (norm_nonneg _) (by positivity)
    refine h3.trans (le_of_eq ?_)
    rw [hCu]; ring
  unfold UmF
  rw [norm_div]
  calc ‖-(cN Lp * (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * (ξ - I) * cexp (Lm ξ))‖
        / ‖ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)‖
      ≤ Cu * (1 + ζ₁ ^ 2) * (n + 1) ^ 3 / (n ^ 2 * (c₂ ^ 2 * (n + 1) ^ 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = Cu * (1 + ζ₁ ^ 2) / c₂ ^ 2 * ((n + 1) / n ^ 2) := by field_simp
    _ ≤ Cu * (1 + ζ₁ ^ 2) / c₂ ^ 2 * ((1 + 1 / τ) / n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) hn0]
        have h1 : 1 ≤ n / τ := by rw [le_div_iff₀ hτ0]; linarith
        have h2 : (1 + 1 / τ) * n = n + n / τ := by field_simp
        nlinarith
    _ = Cu * (1 + ζ₁ ^ 2) * (1 + 1 / τ) / c₂ ^ 2 / n := by field_simp

set_option maxHeartbeats 1000000 in
/-- `V(η) = J(η) - J(0)` for `η ≥ 0`: `Φ - U⁺` is analytic in the lower half plane. -/
theorem WHData.VcF_nonneg {η : ℝ} (hη : 0 ≤ η) :
    VcF σ Lp η = JcF k b kp σ Lp η - JcF k b kp σ Lp 0 := by
  have hσ := W.hσ
  obtain ⟨C, h1, h2, h3⟩ := W.lineBdd_Phi
  have h5 := W.lineBdd_Up
  obtain ⟨D, hD0, hD⟩ := W.UmF_bdd
  -- the lower half plane integral vanishes
  have hzero : lineInt (fun ξ => UmF ξ₁ ζ₁ Lp Lm ξ * KerE η ξ) (-(σ / 4)) = 0 := by
    refine lineInt_eq_zero_lower (K := 2 * D) (by positivity)
      (fun ξ h => (W.UmF_differentiableAt h).mul (KerE_differentiable η ξ)) (fun ξ h => ?_)
    have him : ξ.im ≠ 0 := by linarith
    have hξ0 := ne_zero_of_im him
    have hn0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hexp : Real.exp (ξ.im * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hη)
    have hk1 : ‖KerE η ξ‖ ≤ 2 / ‖ξ‖ :=
      (KerE_norm_le η hξ0).trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
    rw [norm_mul, ← norm_sq_eq]
    calc ‖UmF ξ₁ ζ₁ Lp Lm ξ‖ * ‖KerE η ξ‖ ≤ D / ‖ξ‖ * (2 / ‖ξ‖) :=
          mul_le_mul (hD ξ h) hk1 (norm_nonneg _) (by positivity)
      _ = 2 * D / ‖ξ‖ ^ 2 := by field_simp
  -- pointwise identities on the line
  have hpt : ∀ x : ℝ, UmF ξ₁ ζ₁ Lp Lm ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
        * KerE η ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = (Phi k b kp Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * η))
        - Phi k b kp Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * ((0 : ℝ) : ℂ))))
        - (Up Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))
          - Up Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))
            * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * η))) := by
    intro x
    obtain ⟨hm1, hm2, -⟩ := W.line_mem x
    have hne : I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) ≠ 0 :=
      mul_ne_zero I_ne_zero (W.line_ne_zero x)
    rw [← W.Phi_sub_Up hm1 hm2, KerE_eq η (W.line_ne_zero x)]
    simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
    field_simp
    ring
  have hint : (∫ x : ℝ, UmF ξ₁ ζ₁ Lp Lm ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
        * KerE η ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))
      = ((∫ x : ℝ, Phi k b kp Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * η)))
        - ∫ x : ℝ, Phi k b kp Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * ((0 : ℝ) : ℂ))))
        - ((∫ x : ℝ, Up Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          - ∫ x : ℝ, Up Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))
            * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * η))) := by
    have e12 := integral_sub (h3.integrable η) (h3.integrable 0)
    have e34 := integral_sub h5.integrable_self (h5.integrable η)
    have e := integral_sub ((h3.integrable η).sub (h3.integrable 0))
      (h5.integrable_self.sub (h5.integrable η))
    rw [← e12, ← e34]
    exact (integral_congr_ae (Eventually.of_forall hpt)).trans e
  have hV := W.VcF_eq η
  unfold lineInt at hzero
  rw [hint] at hzero
  rw [hV]
  unfold JcF V0F invT
  linear_combination (-(1 / (2 * (Real.pi : ℂ)))) * hzero

/-- **The equation of motion.**  Off the tip the derivative of `U1` is the lattice force:
`b U'' = k (U(η+1) - 2U(η) + U(η-1)) - k_p U(η) [η > 0]`. -/
theorem WHData.U1cF_hasDerivAt {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt (U1cF k b kp σ Lp)
      ((k * (UcF k b kp σ Lp (η + 1) - 2 * UcF k b kp σ Lp η + UcF k b kp σ Lp (η + -1))
        - kp * (if 0 < η then UcF k b kp σ Lp η else 0)) / b) η := by
  have hb : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr W.kd.hb.ne'
  have hfun : U1cF k b kp σ Lp = fun η : ℝ =>
      (k * (JcF k b kp σ Lp (η + 1) - 2 * JcF k b kp σ Lp η + JcF k b kp σ Lp (η + -1))
        - kp * VcF σ Lp η + kp * V0F σ Lp) / b := by
    funext x
    rw [eq_div_iff hb, mul_comm]
    exact W.balance x
  have hJ0 := W.JcF_hasDerivAt (k := k) (b := b) (kp := kp) η
  have hJ1 : HasDerivAt (fun x : ℝ => JcF k b kp σ Lp (x + 1)) (UcF k b kp σ Lp (η + 1)) η :=
    (W.JcF_hasDerivAt (η + 1)).comp_add_const η 1
  have hJm : HasDerivAt (fun x : ℝ => JcF k b kp σ Lp (x + -1)) (UcF k b kp σ Lp (η + -1)) η :=
    (W.JcF_hasDerivAt (η + -1)).comp_add_const η (-1)
  have hV : HasDerivAt (VcF σ Lp) (if 0 < η then UcF k b kp σ Lp η else 0) η := by
    by_cases h0 : 0 < η
    · rw [if_pos h0]
      have hev : VcF σ Lp =ᶠ[𝓝 η] fun x => JcF k b kp σ Lp x - JcF k b kp σ Lp 0 := by
        filter_upwards [lt_mem_nhds h0] with x hx
        exact W.VcF_nonneg hx.le
      exact (hJ0.sub_const _).congr_of_eventuallyEq hev
    · rw [if_neg h0]
      have h0' : η < 0 := lt_of_le_of_ne (not_lt.mp h0) hη
      have hev : VcF σ Lp =ᶠ[𝓝 η] fun _ => (0 : ℂ) := by
        filter_upwards [gt_mem_nhds h0'] with x hx
        exact W.VcF_nonpos hx.le
      exact (hasDerivAt_const η (0 : ℂ)).congr_of_eventuallyEq hev
  have hall := ((((hJ1.fun_sub (hJ0.const_mul (2 : ℂ))).fun_add hJm).const_mul (k : ℂ)).fun_sub
    (hV.const_mul (kp : ℂ))).add_const ((kp : ℂ) * V0F σ Lp) |>.div_const (b : ℂ)
  rw [hfun]
  exact hall

end

end LatticeFracture

/-
# The profile of the viscous chain solves the lattice equation

Same route as `WienerHopf/SolutionEq`, with the viscous term: the balance identity between
line integrals gains `-c (U(η+1) - 2U(η) + U(η-1))`, and differentiating gives

  `b U'' = k Δ₂U - c Δ₂U' - k_p U · [η > 0]`   (`Δ₂f = f(η+1) - 2f(η) + f(η-1)`).
-/
import LatticeFracture.WienerHopf.ViscSolution
import LatticeFracture.WienerHopf.SolutionEq

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem invT_comb3 {A₁ A₂ A₃ : ℂ → ℂ} {y C₁ C₂ C₃ : ℝ} (h1 : LineBdd A₁ y C₁)
    (h2 : LineBdd A₂ y C₂) (h3 : LineBdd A₃ y C₃) (c₁ c₂ c₃ : ℂ) (η : ℝ) :
    invT (fun ξ => c₁ * A₁ ξ + c₂ * A₂ ξ + c₃ * A₃ ξ) y η
      = c₁ * invT A₁ y η + c₂ * invT A₂ y η + c₃ * invT A₃ y η := by
  have k1 := h1.const_mul c₁
  have k2 := h2.const_mul c₂
  have k3 := h3.const_mul c₃
  have s2 := k1.add k2
  rw [invT_add (G₁ := fun ξ => c₁ * A₁ ξ + c₂ * A₂ ξ) (G₂ := fun ξ => c₃ * A₃ ξ) s2 k3 η,
    invT_add (G₁ := fun ξ => c₁ * A₁ ξ) (G₂ := fun ξ => c₂ * A₂ ξ) k1 k2 η,
    invT_const_mul, invT_const_mul, invT_const_mul]

section

variable {k b kp c σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : ViscWH k b kp c σ B Lp Lm)
include W

/-- `V(η) = V₀ - invT (U⁺/(iξ))(η)`. -/
theorem ViscWH.VcF_eq (η : ℝ) :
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
/-- **The balance identity** between the line integrals, viscous chain. -/
theorem ViscWH.balance (η : ℝ) :
    (b : ℂ) * U1cV k b kp c σ Lp η
      = k * (JcV k b kp c σ Lp (η + 1) - 2 * JcV k b kp c σ Lp η + JcV k b kp c σ Lp (η + -1))
        - c * (UcV k b kp c σ Lp (η + 1) - 2 * UcV k b kp c σ Lp η + UcV k b kp c σ Lp (η + -1))
        - kp * VcF σ Lp η + kp * V0F σ Lp := by
  obtain ⟨C, h1, h2, h3⟩ := W.lineBdd_Phi
  have h5 := W.lineBdd_Up
  have hp := h3.mul_cexp 1
  have hm := h3.mul_cexp (-1)
  have gp := h1.mul_cexp 1
  have gm := h1.mul_cexp (-1)
  have hcomb := invT_comb5 h2 hp h3 hm h5 (b : ℂ) (-(k : ℂ)) (2 * (k : ℂ)) (-(k : ℂ))
    (-(kp : ℂ)) η
  have hcomb3 := invT_comb3 gp h1 gm (c : ℂ) (-(2 * (c : ℂ))) (c : ℂ) η
  have l5 := ((((h2.const_mul (b : ℂ)).add (hp.const_mul (-(k : ℂ)))).add
    (h3.const_mul (2 * (k : ℂ)))).add (hm.const_mul (-(k : ℂ)))).add (h5.const_mul (-(kp : ℂ)))
  have l3 := ((gp.const_mul (c : ℂ)).add (h1.const_mul (-(2 * (c : ℂ))))).add
    (gm.const_mul (c : ℂ))
  have hsum := invT_add l5 l3 η
  have hzero : invT (fun ξ => ((b : ℂ) * (-(I * ξ) * PhiV k b kp c Lp ξ)
      + -(k : ℂ) * (PhiV k b kp c Lp ξ / (-(I * ξ)) * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
      + 2 * (k : ℂ) * (PhiV k b kp c Lp ξ / (-(I * ξ)))
      + -(k : ℂ) * (PhiV k b kp c Lp ξ / (-(I * ξ)) * cexp (-(I * ξ * ((-1 : ℝ) : ℂ))))
      + -(kp : ℂ) * (Up Lp ξ / (I * ξ)))
      + ((c : ℂ) * (PhiV k b kp c Lp ξ * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
        + -(2 * (c : ℂ)) * PhiV k b kp c Lp ξ
        + (c : ℂ) * (PhiV k b kp c Lp ξ * cexp (-(I * ξ * ((-1 : ℝ) : ℂ)))))) (-(σ / 4)) η = 0 := by
    refine invT_eq_zero (fun x => ?_) η
    obtain ⟨hm1, hm2, -⟩ := W.line_mem x
    have hC0 := W.hC_ne_zero hm1 hm2
    have hne : I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) ≠ 0 :=
      mul_ne_zero I_ne_zero (W.line_ne_zero x)
    set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
    set P : ℂ := PhiV k b kp c Lp ξ with hP
    set u : ℂ := (I * ξ)⁻¹ with hu
    have hu1 : I * ξ * u = 1 := mul_inv_cancel₀ hne
    have hPhi : P * hV k b c ξ = -(kp * Up Lp ξ) := by
      rw [hP]; unfold PhiV; rw [div_mul_cancel₀ _ hC0]
    have e1 : -(I * ξ * ((1 : ℝ) : ℂ)) = -ξ * I := by push_cast; ring
    have e2 : -(I * ξ * ((-1 : ℝ) : ℂ)) = ξ * I := by push_cast; ring
    have key : (b : ℂ) * ξ ^ 2 * P + ((k : ℂ) + I * c * ξ) * (cexp (-ξ * I) + cexp (ξ * I)) * P
        - 2 * ((k : ℂ) + I * c * ξ) * P - kp * Up Lp ξ = 0 := by
      unfold hV at hPhi
      rw [Complex.cos] at hPhi
      linear_combination -hPhi
    have hd1 : P / (-(I * ξ)) = -(P * u) := by rw [div_neg, div_eq_mul_inv]
    have hd2 : Up Lp ξ / (I * ξ) = Up Lp ξ * u := by rw [div_eq_mul_inv]
    beta_reduce
    rw [e1, e2, hd1, hd2]
    linear_combination u * key + (I * b * ξ * P
        - c * P * (cexp (-ξ * I) + cexp (ξ * I) - 2)) * hu1 + (-(b * ξ ^ 2 * P * u)) * I_sq
  rw [hsum, hcomb, hcomb3] at hzero
  have hJp : JcV k b kp c σ Lp (η + 1)
      = invT (fun ξ => PhiV k b kp c Lp ξ / (-(I * ξ)) * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
        (-(σ / 4)) η := invT_shift _ _ η 1
  have hJm : JcV k b kp c σ Lp (η + -1)
      = invT (fun ξ => PhiV k b kp c Lp ξ / (-(I * ξ)) * cexp (-(I * ξ * ((-1 : ℝ) : ℂ))))
        (-(σ / 4)) η := invT_shift _ _ η (-1)
  have hUp : UcV k b kp c σ Lp (η + 1)
      = invT (fun ξ => PhiV k b kp c Lp ξ * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
        (-(σ / 4)) η := invT_shift _ _ η 1
  have hUm : UcV k b kp c σ Lp (η + -1)
      = invT (fun ξ => PhiV k b kp c Lp ξ * cexp (-(I * ξ * ((-1 : ℝ) : ℂ))))
        (-(σ / 4)) η := invT_shift _ _ η (-1)
  have hV := W.VcF_eq η
  rw [hJp, hJm, hUp, hUm, hV]
  unfold U1cV JcV UcV
  linear_combination hzero

set_option maxHeartbeats 1000000 in
/-- `V(η) = 0` for `η ≤ 0`: the integrand is analytic in the upper half plane. -/
theorem ViscWH.VcF_nonpos {η : ℝ} (hη : η ≤ 0) : VcF σ Lp η = 0 := by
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

theorem ViscWH.UmV_differentiableAt {ξ : ℂ} (h : ξ.im ≤ -(σ / 4)) :
    DifferentiableAt ℂ (UmV Lp Lm) ξ := by
  have hσ := W.hσ
  have him : ξ.im ≠ 0 := by linarith
  have hden : ξ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_zero_of_im him)
  have hLm : DifferentiableAt ℂ (fun ξ => cexp (Lm ξ)) ξ := (W.Lm_diff ξ (by linarith)).cexp
  have hnum : DifferentiableAt ℂ (fun ξ : ℂ => -(cN Lp * (ξ - I) * cexp (Lm ξ))) ξ := by
    have h1 : DifferentiableAt ℂ (fun ξ : ℂ => cN Lp * (ξ - I)) ξ := by fun_prop
    exact (h1.mul hLm).neg
  have hd : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2) ξ := by fun_prop
  exact hnum.div hd hden

/-- `‖U⁻(ξ)‖ ≤ D / ‖ξ‖` below the line. -/
theorem ViscWH.UmV_bdd : ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ : ℂ, ξ.im ≤ -(σ / 4) →
    ‖UmV Lp Lm ξ‖ ≤ D / ‖ξ‖ := by
  have hσ := W.hσ
  have hσh := W.hσh
  set τ : ℝ := σ / 4 with hτ
  have hτ0 : 0 < τ := by positivity
  set Cu : ℝ := Real.exp B * Real.exp B with hCu
  have hCu0 : 0 < Cu := by positivity
  refine ⟨Cu * (1 + 1 / τ), by positivity, fun ξ h => ?_⟩
  set n : ℝ := ‖ξ‖ with hn
  have hnτ : τ ≤ n := by
    have := Complex.abs_im_le_norm ξ
    rw [abs_of_nonpos (by linarith)] at this
    linarith
  have hn0 : 0 < n := by linarith
  have hcN := W.norm_cN_le
  have hLm := (norm_cexp_bounds (W.Lm_bdd ξ (by linarith))).1
  have hI : ‖ξ - I‖ ≤ n + 1 := by
    have := norm_sub_le ξ I
    rwa [Complex.norm_I] at this
  have hnum : ‖-(cN Lp * (ξ - I) * cexp (Lm ξ))‖ ≤ Cu * (n + 1) := by
    rw [norm_neg, norm_mul, norm_mul]
    have h1 : ‖cN Lp‖ * ‖ξ - I‖ ≤ Real.exp B * (n + 1) :=
      mul_le_mul hcN hI (norm_nonneg _) (Real.exp_nonneg _)
    have h3 := mul_le_mul h1 hLm (norm_nonneg _) (by positivity)
    refine h3.trans (le_of_eq ?_)
    rw [hCu]; ring
  unfold UmV
  rw [norm_div, norm_pow]
  calc ‖-(cN Lp * (ξ - I) * cexp (Lm ξ))‖ / n ^ 2
      ≤ Cu * (n + 1) / n ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ Cu * (1 + 1 / τ) / n := by
        rw [div_le_div_iff₀ (by positivity) hn0]
        have h1 : 1 ≤ n / τ := by rw [le_div_iff₀ hτ0]; linarith
        have h2 : (1 + 1 / τ) * n = n + n / τ := by field_simp
        have h3 : Cu * (n + 1) * n ≤ Cu * ((1 + 1 / τ) * n) * n := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCu0.le) hn0.le
          rw [h2]; linarith
        nlinarith

set_option maxHeartbeats 1000000 in
/-- `V(η) = J(η) - J(0)` for `η ≥ 0`: `Φ - U⁺` is analytic in the lower half plane. -/
theorem ViscWH.VcF_nonneg {η : ℝ} (hη : 0 ≤ η) :
    VcF σ Lp η = JcV k b kp c σ Lp η - JcV k b kp c σ Lp 0 := by
  have hσ := W.hσ
  obtain ⟨C, h1, h2, h3⟩ := W.lineBdd_Phi
  have h5 := W.lineBdd_Up
  obtain ⟨D, hD0, hD⟩ := W.UmV_bdd
  -- the lower half plane integral vanishes
  have hzero : lineInt (fun ξ => UmV Lp Lm ξ * KerE η ξ) (-(σ / 4)) = 0 := by
    refine lineInt_eq_zero_lower (K := 2 * D) (by positivity)
      (fun ξ h => (W.UmV_differentiableAt h).mul (KerE_differentiable η ξ)) (fun ξ h => ?_)
    have him : ξ.im ≠ 0 := by linarith
    have hξ0 := ne_zero_of_im him
    have hn0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hexp : Real.exp (ξ.im * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hη)
    have hk1 : ‖KerE η ξ‖ ≤ 2 / ‖ξ‖ :=
      (KerE_norm_le η hξ0).trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
    rw [norm_mul, ← norm_sq_eq]
    calc ‖UmV Lp Lm ξ‖ * ‖KerE η ξ‖ ≤ D / ‖ξ‖ * (2 / ‖ξ‖) :=
          mul_le_mul (hD ξ h) hk1 (norm_nonneg _) (by positivity)
      _ = 2 * D / ‖ξ‖ ^ 2 := by field_simp
  -- pointwise identities on the line
  have hpt : ∀ x : ℝ, UmV Lp Lm ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
        * KerE η ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = (PhiV k b kp c Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * η))
        - PhiV k b kp c Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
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
  have hint : (∫ x : ℝ, UmV Lp Lm ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
        * KerE η ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))
      = ((∫ x : ℝ, PhiV k b kp c Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * η)))
        - ∫ x : ℝ, PhiV k b kp c Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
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
  unfold JcV V0F invT
  linear_combination (-(1 / (2 * (Real.pi : ℂ)))) * hzero

set_option maxHeartbeats 2000000 in
/-- **The equation of motion of the viscous chain.**  Off the tip,
`b U'' = k Δ₂U - c Δ₂U' - k_p U(η) [η > 0]`. -/
theorem ViscWH.U1cV_hasDerivAt {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt (U1cV k b kp c σ Lp)
      ((k * (UcV k b kp c σ Lp (η + 1) - 2 * UcV k b kp c σ Lp η + UcV k b kp c σ Lp (η + -1))
        - c * (U1cV k b kp c σ Lp (η + 1) - 2 * U1cV k b kp c σ Lp η
          + U1cV k b kp c σ Lp (η + -1))
        - kp * (if 0 < η then UcV k b kp c σ Lp η else 0)) / b) η := by
  have hb : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr W.vd.hb.ne'
  have hfun : U1cV k b kp c σ Lp = fun η : ℝ =>
      (k * (JcV k b kp c σ Lp (η + 1) - 2 * JcV k b kp c σ Lp η + JcV k b kp c σ Lp (η + -1))
        - c * (UcV k b kp c σ Lp (η + 1) - 2 * UcV k b kp c σ Lp η
          + UcV k b kp c σ Lp (η + -1))
        - kp * VcF σ Lp η + kp * V0F σ Lp) / b := by
    funext x
    rw [eq_div_iff hb, mul_comm]
    exact W.balance x
  have hJ0 := W.JcV_hasDerivAt (k := k) (b := b) (kp := kp) (c := c) η
  have hJ1 : HasDerivAt (fun x : ℝ => JcV k b kp c σ Lp (x + 1)) (UcV k b kp c σ Lp (η + 1)) η :=
    (W.JcV_hasDerivAt (η + 1)).comp_add_const η 1
  have hJm : HasDerivAt (fun x : ℝ => JcV k b kp c σ Lp (x + -1))
      (UcV k b kp c σ Lp (η + -1)) η :=
    (W.JcV_hasDerivAt (η + -1)).comp_add_const η (-1)
  have hU0 := W.UcV_hasDerivAt (k := k) (b := b) (kp := kp) (c := c) η
  have hU1 : HasDerivAt (fun x : ℝ => UcV k b kp c σ Lp (x + 1)) (U1cV k b kp c σ Lp (η + 1)) η :=
    (W.UcV_hasDerivAt (η + 1)).comp_add_const η 1
  have hUm : HasDerivAt (fun x : ℝ => UcV k b kp c σ Lp (x + -1))
      (U1cV k b kp c σ Lp (η + -1)) η :=
    (W.UcV_hasDerivAt (η + -1)).comp_add_const η (-1)
  have hV : HasDerivAt (VcF σ Lp) (if 0 < η then UcV k b kp c σ Lp η else 0) η := by
    by_cases h0 : 0 < η
    · rw [if_pos h0]
      have hev : VcF σ Lp =ᶠ[𝓝 η] fun x => JcV k b kp c σ Lp x - JcV k b kp c σ Lp 0 := by
        filter_upwards [lt_mem_nhds h0] with x hx
        exact W.VcF_nonneg hx.le
      exact (hJ0.sub_const _).congr_of_eventuallyEq hev
    · rw [if_neg h0]
      have h0' : η < 0 := lt_of_le_of_ne (not_lt.mp h0) hη
      have hev : VcF σ Lp =ᶠ[𝓝 η] fun _ => (0 : ℂ) := by
        filter_upwards [gt_mem_nhds h0'] with x hx
        exact W.VcF_nonpos hx.le
      exact (hasDerivAt_const η (0 : ℂ)).congr_of_eventuallyEq hev
  have hall := (((((hJ1.fun_sub (hJ0.const_mul (2 : ℂ))).fun_add hJm).const_mul (k : ℂ)).fun_sub
    (((hU1.fun_sub (hU0.const_mul (2 : ℂ))).fun_add hUm).const_mul (c : ℂ))).fun_sub
    (hV.const_mul (kp : ℂ))).add_const ((kp : ℂ) * V0F σ Lp) |>.div_const (b : ℂ)
  exact hall.congr_of_eventuallyEq (Eventually.of_forall fun x => congrFun hfun x)

end

end LatticeFracture

/-
# Exact amplitude of the wave behind the harmonic crack

On the real axis the plus part of an even real function `ℓ` has real part `ℓ/2`
(`plus_re`).  For the glue `k/10` data this gives the modulus of the transform of the
profile ahead of the tip at the wave number exactly,

  `|U⁺(ξ₁)|² · 2 (k - b) ζ₁² ξ₁ = (2 b ξ₁ - 2 k sin ξ₁) (ζ₁² - ξ₁²)`,

and its phase up to `0.079` (`SupKData.Up_xi_polar`).
-/
import LatticeFracture.WienerHopf.HarmSlope

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The inverse transform of an even function is even. -/
theorem lamF_even {ℓ : ℂ → ℂ} (he : ∀ x : ℝ, ℓ (-(x : ℂ)) = ℓ x) (s : ℝ) :
    lamF ℓ (-s) = lamF ℓ s := by
  have h : (∫ x : ℝ, ℓ x * cexp (-(I * x * ((-s : ℝ) : ℂ))))
      = ∫ x : ℝ, ℓ x * cexp (-(I * x * s)) := by
    rw [← integral_neg_eq_self (fun x : ℝ => ℓ x * cexp (-(I * x * s))) volume]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    have e : ((-x : ℝ) : ℂ) = -(x : ℂ) := by push_cast; ring
    rw [e, he]
    congr 2
    push_cast
    ring
  unfold lamF
  rw [h]

/-- **Real part of the plus part on the real axis**: `ℓ = Λ₊ + conj Λ₊` for `ℓ` real and
even on the real axis. -/
theorem plus_re {ℓ : ℂ → ℂ} {σ K : ℝ} (hσ : 0 < σ)
    (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ ℓ ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2))
    (hr : ∀ x : ℝ, (starRingEnd ℂ) (ℓ x) = ℓ x) (he : ∀ x : ℝ, ℓ (-(x : ℂ)) = ℓ x) (x : ℝ) :
    ℓ x = lap (lamF ℓ) x + (starRingEnd ℂ) (lap (lamF ℓ) x) := by
  have hcont := lamF_continuous hσ.le hd hb
  have hint := lamF_integrable hσ hd hb
  have hinv := fourier_inversion (f := fun x : ℝ => ℓ x) (g := lamF ℓ)
    (real_line_continuous hσ.le hd) (real_line_integrable hσ.le hd hb) (fun s => rfl) hint x
  have hG : Integrable fun s : ℝ => lamF ℓ s * cexp (I * x * s) := by
    refine hint.norm.mono' (hcont.mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [norm_mul]
    have : ‖cexp (I * x * s)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [this, mul_one]
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := 0) hG.integrableOn hG.integrableOn
  have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ => lamF ℓ s * cexp (I * x * s))
  rw [neg_zero] at hneg
  have e1 : lap (lamF ℓ) (-(x : ℂ))
      = ∫ s in Ioi (0 : ℝ), (fun s : ℝ => lamF ℓ s * cexp (I * x * s)) (-s) := by
    unfold lap
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [lamF_even he]
    congr 2; push_cast; ring
  have e2 : (starRingEnd ℂ) (lap (lamF ℓ) x) = lap (lamF ℓ) (-(x : ℂ)) := by
    have := lap_conj_neg (lamF_conj_real hr he) (-(x : ℂ))
    simp only [map_neg, conj_ofReal, neg_neg] at this
    exact this
  rw [e2, hinv, ← hsplit, ← hneg, e1, add_comm]
  rfl

variable {k b kp ξ₁ ζ₁ β : ℝ}

section sup

variable (S : SupKData k b kp ξ₁ ζ₁ β)
include S

/-- The real part of the plus part of the kernel logarithm on the real axis. -/
theorem SupKData.lap_re_real (x : ℝ) :
    2 * (lap (lamF (wS k b kp ξ₁ ζ₁ β)) (x : ℂ)).re = ellR k kp ξ₁ ζ₁ β x := by
  obtain ⟨σ, K, hσ, -, -, hst⟩ := S.strip
  have h := plus_re hσ (fun ξ h => (hst ξ h).2.1) (fun ξ h => (hst ξ h).2.2.1)
    (fun x => by rw [S.wS_real, conj_ofReal])
    (fun x => by rw [← Complex.ofReal_neg, S.wS_real, S.wS_real, ellR_neg]) x
  rw [S.wS_real] at h
  have := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at this
  linarith

/-- The exponential of the kernel logarithm on the real axis is the reduced kernel. -/
theorem SupKData.exp_ellR (x : ℝ) :
    ((Real.exp (ellR k kp ξ₁ ζ₁ β x) : ℝ) : ℂ) = Ered k b kp ξ₁ ζ₁ β (x : ℂ) := by
  obtain ⟨σ, K, hσ, -, -, hst⟩ := S.strip
  obtain ⟨-, -, -, hE⟩ := hst (x : ℂ) (by simpa using hσ.le)
  rw [S.wS_real] at hE
  rw [Complex.ofReal_exp]
  exact hE

/-- **Exact modulus of the transform ahead of the tip at the wave number.** -/
theorem SupKData.Up_xi_normSq :
    ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ ^ 2 * (2 * (k - b) * ζ₁ ^ 2 * ξ₁)
      = (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) * (ζ₁ ^ 2 - ξ₁ ^ 2) := by
  have kd := S.kd
  have hβ := S.hβ
  have hξ := kd.hξ
  have hkp := kd.hkp
  obtain ⟨σ, K, hσ, -, -, hst⟩ := S.strip
  obtain ⟨hH0, -, -, -⟩ := hst (0 : ℂ) (by simpa using hσ.le)
  obtain ⟨hH1, -, -, -⟩ := hst (ξ₁ : ℂ) (by simpa using hσ.le)
  have hG3 := (kd.G3_factor hβ S.root).2
  obtain ⟨e0, he0⟩ : ∃ e0 : ℝ, e0 = Real.exp (ellR k kp ξ₁ ζ₁ β 0) := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e1 : ℝ, e1 = Real.exp (ellR k kp ξ₁ ζ₁ β ξ₁) := ⟨_, rfl⟩
  -- value at 0
  have h3 : e0 * (ζ₁ ^ 2 * β ^ 2 * (k - b)) = kp * ξ₁ ^ 2 := by
    have hE := S.exp_ellR 0
    rw [← he0] at hE
    have a1 := kd.gC_factor (0 : ℂ)
    have a2 := hG3 (0 : ℂ)
    have a3 := kd.qF_factor (0 : ℂ)
    rw [qF_zero] at a3
    have a4 : gC k b kp (0 : ℂ) = kp := by
      unfold gC hC; simp
    rw [a4] at a1
    have hEr : Ered k b kp ξ₁ ζ₁ β (0 : ℂ) * H4 k b ξ₁ (0 : ℂ) = G3 k b kp ζ₁ β (0 : ℂ) := by
      unfold Ered; exact div_mul_cancel₀ _ hH0
    have hc : (e0 : ℂ) * ((ζ₁ : ℂ) ^ 2 * (β : ℂ) ^ 2 * ((k : ℂ) - b)) = (kp : ℂ) * (ξ₁ : ℂ) ^ 2 := by
      rw [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero] at hE
      rw [hE]
      linear_combination ((ζ₁ : ℂ) ^ 2 * (β : ℂ) ^ 2 * Ered k b kp ξ₁ ζ₁ β 0) * a3
        - (ξ₁ : ℂ) ^ 2 * (ζ₁ : ℂ) ^ 2 * (β : ℂ) ^ 2 * hEr + (ξ₁ : ℂ) ^ 2 * (ζ₁ : ℂ) ^ 2 * a2
        - (ξ₁ : ℂ) ^ 2 * a1
    exact_mod_cast hc
  -- value at ξ₁
  have h2 : e1 * ((ζ₁ ^ 2 - ξ₁ ^ 2) * (ξ₁ ^ 2 + β ^ 2) * (2 * b * ξ₁ - 2 * k * Real.sin ξ₁))
      = 2 * kp * ξ₁ ^ 3 := by
    have hE := S.exp_ellR ξ₁
    rw [← he1] at hE
    have a1 := kd.gC_factor (ξ₁ : ℂ)
    have a2 := hG3 (ξ₁ : ℂ)
    have a4 : gC k b kp (ξ₁ : ℂ) = kp := by
      unfold gC; rw [hC_ofReal, kd.free_root]; simp
    rw [a4] at a1
    have a3 : H4 k b ξ₁ (ξ₁ : ℂ) * (2 * (ξ₁ : ℂ) ^ 3)
        = -((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ) := by
      rw [kd.H4_root_val (x := ξ₁) rfl]
      have hξc : (ξ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hξ.ne'
      push_cast
      field_simp
      ring
    have hEr : Ered k b kp ξ₁ ζ₁ β (ξ₁ : ℂ) * H4 k b ξ₁ (ξ₁ : ℂ) = G3 k b kp ζ₁ β (ξ₁ : ℂ) := by
      unfold Ered; exact div_mul_cancel₀ _ hH1
    have hc : (e1 : ℂ) * ((((ζ₁ : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2) * ((ξ₁ : ℂ) ^ 2 + (β : ℂ) ^ 2))
        * ((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ)) = 2 * (kp : ℂ) * (ξ₁ : ℂ) ^ 3 := by
      rw [hE]
      linear_combination (((ζ₁ : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2) * ((ξ₁ : ℂ) ^ 2 + (β : ℂ) ^ 2)
          * Ered k b kp ξ₁ ζ₁ β ξ₁) * a3
        - (((ζ₁ : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2) * ((ξ₁ : ℂ) ^ 2 + (β : ℂ) ^ 2) * (2 * (ξ₁ : ℂ) ^ 3)) * hEr
        + (((ζ₁ : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2) * (2 * (ξ₁ : ℂ) ^ 3)) * a2
        - (2 * (ξ₁ : ℂ) ^ 3) * a1
    exact_mod_cast hc
  -- the modulus
  have h1 : ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ ^ 2 * (ξ₁ ^ 2 + β ^ 2) * e1 = β ^ 2 * e0 := by
    rw [S.Up_real ξ₁, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hβ, Complex.norm_exp, Complex.sub_re, div_pow]
    have hn : ‖(ξ₁ : ℂ) + β * I‖ ^ 2 = ξ₁ ^ 2 + β ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have hpos : 0 < ξ₁ ^ 2 + β ^ 2 := by positivity
    rw [hn, div_mul_cancel₀ _ hpos.ne', mul_pow, ← Real.exp_nat_mul, he0, he1, mul_assoc,
      ← Real.exp_add]
    congr 2
    have r0 := S.lap_re_real 0
    have r1 := S.lap_re_real ξ₁
    rw [Complex.ofReal_zero] at r0
    push_cast
    linarith
  have hne : kp * ξ₁ ^ 2 ≠ 0 := by positivity
  have key : (‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ ^ 2 * (2 * (k - b) * ζ₁ ^ 2 * ξ₁)
      - (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) * (ζ₁ ^ 2 - ξ₁ ^ 2)) * (kp * ξ₁ ^ 2) = 0 := by
    linear_combination (-‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ ^ 2 * ζ₁ ^ 2 * (k - b)) * h2
      + (ζ₁ ^ 2 * (k - b) * (ζ₁ ^ 2 - ξ₁ ^ 2) * (2 * b * ξ₁ - 2 * k * Real.sin ξ₁)) * h1
      + ((ζ₁ ^ 2 - ξ₁ ^ 2) * (2 * b * ξ₁ - 2 * k * Real.sin ξ₁)) * h3
  have := (mul_eq_zero.mp key).resolve_right hne
  linarith

/-- **Polar form of the transform ahead of the tip at the wave number**: the exact modulus
times the direction of the elementary value, turned by at most `0.079`. -/
theorem SupKData.Up_xi_polar : ∃ θ : ℝ, |θ| ≤ 0.079 ∧
    Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)
      = ((‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / ‖UpZ ξ₁ β‖ : ℝ) : ℂ) * UpZ ξ₁ β * cexp (θ * I) := by
  have hβ := S.hβ
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0
      - lap (lamF (wS k b kp ξ₁ ζ₁ β)) (ξ₁ : ℂ) := ⟨_, rfl⟩
  have hU := S.Up_xi
  rw [← hδ] at hU
  have hZ : UpZ ξ₁ β ≠ 0 := by
    unfold UpZ
    refine div_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hβ.ne')) ?_
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hβ.ne' this
  have hZn : 0 < ‖UpZ ξ₁ β‖ := norm_pos_iff.mpr hZ
  refine ⟨δ.im, ?_, ?_⟩
  · have h1 := S.lap_le (ξ := (ξ₁ : ℂ)) (by simp)
    have h0 := S.lap_zero_im
    have e : δ.im = -(lap (lamF (wS k b kp ξ₁ ζ₁ β)) (ξ₁ : ℂ)).im := by
      rw [hδ, Complex.sub_im, h0, zero_sub]
    rw [e, abs_neg]
    exact (Complex.abs_im_le_norm _).trans h1
  · have hn : ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ = ‖UpZ ξ₁ β‖ * Real.exp δ.re := by
      rw [hU, norm_mul, Complex.norm_exp]
    have hq : ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / ‖UpZ ξ₁ β‖ = Real.exp δ.re := by
      rw [hn, mul_div_cancel_left₀ _ hZn.ne']
    rw [hq, hU]
    have hd : cexp δ = ((Real.exp δ.re : ℝ) : ℂ) * cexp (δ.im * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      exact (Complex.re_add_im δ).symm
    rw [hd]
    ring

end sup

end LatticeFracture

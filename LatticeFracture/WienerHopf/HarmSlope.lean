/-
The slope of the harmonic crack behind the tip in real form, for the glue `k/10` data:

  `H'(η) = -k_p/(k-b) + (2 k_p ξ₁ / D) Re (U⁺(ξ₁) e^{-iξ₁η}) + O(e^{3η})`   (`η ≤ 0`),

and `U⁺(ξ₁)` is the elementary value `iβ/(ξ₁ + iβ)` up to a relative error `0.183`.
-/
import LatticeFracture.WienerHopf.HarmWave
import LatticeFracture.WienerHopf.UcFReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- Elementary model of the transform ahead of the tip at the wave number. -/
noncomputable def UpZ (ξ₁ β : ℝ) : ℂ := I * β / ((ξ₁ : ℂ) + β * I)

section sup

variable (S : SupKData k b kp ξ₁ ζ₁ β)
include S

theorem SupKData.Up_xi :
    Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) = UpZ ξ₁ β * cexp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0
      - lap (lamF (wS k b kp ξ₁ ζ₁ β)) (ξ₁ : ℂ)) := by
  rw [S.Up_real ξ₁]
  unfold UpZ
  ring

/-- The transform ahead of the tip at the wave number is the elementary value up to `18.3%`. -/
theorem SupKData.Up_xi_close :
    ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) - UpZ ξ₁ β‖ ≤ ‖UpZ ξ₁ β‖ * 0.183 := by
  rw [S.Up_xi]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0
      - lap (lamF (wS k b kp ξ₁ ζ₁ β)) (ξ₁ : ℂ) := ⟨_, rfl⟩
  rw [← hδ]
  have h0 := S.lap_le (ξ := 0) (by simp)
  have h1 := S.lap_le (ξ := (ξ₁ : ℂ)) (by simp)
  have hn : ‖δ‖ ≤ 0.158 := by
    rw [hδ]
    have := norm_sub_le (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0)
      (lap (lamF (wS k b kp ξ₁ ζ₁ β)) (ξ₁ : ℂ))
    linarith
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := δ) (by linarith)
  have h3 : ‖cexp δ - 1‖ ≤ 0.183 := by
    have e : cexp δ - 1 = (cexp δ - 1 - δ) + δ := by ring
    rw [e]
    have := norm_add_le (cexp δ - 1 - δ) δ
    have hsq : ‖δ‖ ^ 2 ≤ 0.158 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith
  have e : UpZ ξ₁ β * cexp δ - UpZ ξ₁ β = UpZ ξ₁ β * (cexp δ - 1) := by ring
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

/-- Reflection symmetry of the transform ahead of the tip on the real axis. -/
theorem SupKData.Up_neg_conj (x : ℝ) :
    Up (LpS k b kp ξ₁ ζ₁ β) ((-x : ℝ) : ℂ) = (starRingEnd ℂ) (Up (LpS k b kp ξ₁ ζ₁ β) (x : ℂ)) := by
  have hβ := S.hβ
  have hsym : ∀ ξ : ℂ, 0 ≤ ξ.im → (starRingEnd ℂ) (LpS k b kp ξ₁ ζ₁ β (-(starRingEnd ℂ) ξ))
      = LpS k b kp ξ₁ ζ₁ β ξ := fun ξ h => S.LpS_symm (by linarith)
  have h0 := hsym 0 (by simp)
  simp only [map_zero, neg_zero] at h0
  have hx := hsym ((-x : ℝ) : ℂ) (by simp)
  have e : -(starRingEnd ℂ) ((-x : ℝ) : ℂ) = (x : ℂ) := by
    rw [conj_ofReal]; push_cast; ring
  rw [e] at hx
  unfold Up cN
  rw [map_div₀, map_mul, map_mul, map_add, conj_I, conj_ofReal, ← Complex.exp_conj,
    ← Complex.exp_conj, h0, hx]
  have n1 : ((-x : ℝ) : ℂ) + I ≠ 0 := mob_ne (by simp)
  have n2 : (x : ℂ) + -I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hep := Complex.exp_ne_zero (LpS k b kp ξ₁ ζ₁ β ((-x : ℝ) : ℂ))
  field_simp
  push_cast
  ring

/-- The slope of the harmonic crack is real. -/
theorem SupKData.U1cF_im {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hσ : σ ≤ β) (η : ℝ) :
    (U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).im = 0 := by
  have h1 : HasDerivAt (fun η : ℝ => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).im)
      (U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).im η := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt η (W.UcF_hasDerivAt η)
    exact this
  have hfun : (fun η : ℝ => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).im) = fun _ => (0 : ℝ) :=
    funext fun t => S.UcF_im W hσ t
  rw [hfun] at h1
  exact h1.unique (hasDerivAt_const η (0 : ℝ))

/-- **The slope of the harmonic crack behind the tip, real form.** -/
theorem SupKData.slope_real {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {η : ℝ} (hη : η ≤ 0) :
    |(U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re - (-(kp / (k - b))
        + 2 * kp * ξ₁ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁)
          * (Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) * cexp (-(I * ξ₁ * η))).re)|
      ≤ kp / k * (β * Real.exp 0.158) / 2.592 * Real.exp (3 * η) := by
  obtain ⟨α₁, h⟩ := S.wake_wave W
  obtain ⟨-, h2⟩ := h η hη
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) * cexp (-(I * ξ₁ * η)) :=
    ⟨_, rfl⟩
  have hc : Up (LpS k b kp ξ₁ ζ₁ β) ((-ξ₁ : ℝ) : ℂ) * cexp (-(I * (-ξ₁ : ℝ) * η))
      = (starRingEnd ℂ) w := by
    rw [hw, map_mul, S.Up_neg_conj ξ₁, ← Complex.exp_conj]
    congr 2
    simp only [map_neg, map_mul, conj_I, conj_ofReal]
    push_cast
    ring
  rw [hc, ← hw] at h2
  have ec : (kp : ℂ) * ξ₁ / ((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ)
      = ((kp * ξ₁ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) : ℝ) : ℂ) := by push_cast; ring
  rw [ec] at h2
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h2)
  congr 1
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.conj_re]
  rw [hw]
  ring

/-- **Strain slope of the harmonic crack behind the tip.**  For a bond with both ends behind
the tip, the difference of the slopes at its two ends is the elementary wave value up to
explicit errors: `18.3%` of the wave amplitude times `ξ₁`, and the evanescent remainders. -/
theorem SupKData.strain_slope_model {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {η : ℝ} (hη : η + 1 ≤ 0) :
    |((U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (η + 1)).re
        - (U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re)
        - 2 * kp * ξ₁ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁)
          * (UpZ ξ₁ β * (cexp (-(I * ξ₁ * ((η + 1 : ℝ) : ℂ))) - cexp (-(I * ξ₁ * η)))).re|
      ≤ 2 * kp * ξ₁ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) * (‖UpZ ξ₁ β‖ * 0.183 * ξ₁)
        + kp / k * (β * Real.exp 0.158) / 2.592 * (Real.exp (3 * (η + 1)) + Real.exp (3 * η)) := by
  have kd := W.kd
  have hξ := kd.hξ
  have hkp := kd.hkp
  have hD : 0 < 2 * b * ξ₁ - 2 * k * Real.sin ξ₁ := by have := kd.free_deriv; linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * kp * ξ₁ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have h1 := S.slope_real W hη
  have h0 := S.slope_real W (η := η) (by linarith)
  rw [← hG] at h1 h0 ⊢
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e1 : ℂ, e1 = cexp (-(I * ξ₁ * ((η + 1 : ℝ) : ℂ))) := ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : ℂ, e0 = cexp (-(I * ξ₁ * η)) := ⟨_, rfl⟩
  rw [← hu, ← he1] at h1
  rw [← hu, ← he0] at h0
  rw [← he1, ← he0]
  have hclose : ‖u - UpZ ξ₁ β‖ ≤ ‖UpZ ξ₁ β‖ * 0.183 := by rw [hu]; exact S.Up_xi_close
  have he : ‖e1 - e0‖ ≤ ξ₁ := by
    have e : e1 - e0 = e0 * (cexp (I * ((-ξ₁ : ℝ) : ℂ)) - 1) := by
      rw [he1, he0, mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hn0 : ‖e0‖ = 1 := by
      rw [he0, Complex.norm_exp]
      simp
    rw [e, norm_mul, hn0, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -ξ₁)).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos hξ]
  have hw : |((u - UpZ ξ₁ β) * (e1 - e0)).re| ≤ ‖UpZ ξ₁ β‖ * 0.183 * ξ₁ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul hclose he (norm_nonneg _) (by positivity)
  have hsplit : (u * e1).re - (u * e0).re
      = (UpZ ξ₁ β * (e1 - e0)).re + ((u - UpZ ξ₁ β) * (e1 - e0)).re := by
    rw [← Complex.sub_re, ← Complex.add_re]
    congr 1
    ring
  have hGw := mul_le_mul_of_nonneg_left hw hG0
  rw [← abs_of_nonneg hG0, ← abs_mul, abs_of_nonneg hG0] at hGw
  have key : ((U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (η + 1)).re
        - (U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re) - G * (UpZ ξ₁ β * (e1 - e0)).re
      = ((U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (η + 1)).re - (-(kp / (k - b)) + G * (u * e1).re))
        - ((U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re - (-(kp / (k - b)) + G * (u * e0).re))
        + G * ((u - UpZ ξ₁ β) * (e1 - e0)).re := by
    have := congrArg (fun t => G * t) hsplit
    beta_reduce at this
    linarith
  rw [key]
  have t1 := abs_add_le
    (((U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (η + 1)).re - (-(kp / (k - b)) + G * (u * e1).re))
      - ((U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re - (-(kp / (k - b)) + G * (u * e0).re)))
    (G * ((u - UpZ ξ₁ β) * (e1 - e0)).re)
  have t2 := abs_sub
    ((U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (η + 1)).re - (-(kp / (k - b)) + G * (u * e1).re))
    ((U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re - (-(kp / (k - b)) + G * (u * e0).re))
  rw [mul_add]
  linarith

end sup

end LatticeFracture

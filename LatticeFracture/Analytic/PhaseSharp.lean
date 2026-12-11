/-
# The phase of the wave behind the tip, sharp version

`χ = arg U⁺(ξ₁) = arctan(ξ₁/β) + θ` with `|θ| ≤ 0.0233`.
-/
import LatticeFracture.Analytic.Phase
import LatticeFracture.WienerHopf.AheadSharp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace LatticeFracture

open Complex

variable {k b kp ξ₁ ζ₁ β : ℝ}

theorem SupKData.waveChi_eq_sharp (S : SupKData k b kp ξ₁ ζ₁ β) :
    ∃ θ : ℝ, |θ| ≤ 0.0233 ∧ waveChi k b kp ξ₁ ζ₁ β = Real.arctan (ξ₁ / β) + θ := by
  have hβ := S.hβ
  have hξ := S.kd.hξ
  obtain ⟨θ, hθ, hU⟩ := S.Up_xi_polar_sharp
  refine ⟨θ, hθ, ?_⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = Real.arctan (ξ₁ / β) := ⟨_, rfl⟩
  have hC : 0 < Real.cos χ := by rw [hχ]; exact Real.cos_arctan_pos _
  have hχ1 : -(Real.pi / 2) < χ := by rw [hχ]; exact Real.neg_pi_div_two_lt_arctan _
  have hχ2 : χ < Real.pi / 2 := by rw [hχ]; exact Real.arctan_lt_pi_div_two _
  have hχ0 : 0 ≤ χ := by rw [hχ]; exact Real.arctan_nonneg.mpr (by positivity)
  have htan : Real.sin χ * β = ξ₁ * Real.cos χ := by
    have h := Real.tan_arctan (ξ₁ / β)
    rw [← hχ, Real.tan_eq_sin_div_cos] at h
    field_simp at h
    linarith
  have hsq := Real.sin_sq_add_cos_sq χ
  have hC2 : Real.cos χ ^ 2 * (β ^ 2 + ξ₁ ^ 2) = β ^ 2 := by
    have : (Real.sin χ * β) ^ 2 = (ξ₁ * Real.cos χ) ^ 2 := by rw [htan]
    nlinarith
  have hden : ((ξ₁ : ℂ) + β * I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hβ.ne' this
  have hZ : UpZ ξ₁ β = ((Real.cos χ : ℝ) : ℂ) * cexp ((χ : ℂ) * I) := by
    unfold UpZ
    rw [div_eq_iff hden, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have e1 : Real.cos χ * Real.cos χ * ξ₁ - Real.cos χ * Real.sin χ * β = 0 := by
      linear_combination (-(Real.cos χ)) * htan
    have e2 : Real.cos χ * Real.cos χ * β + Real.cos χ * Real.sin χ * ξ₁ = β := by
      have : β * (Real.cos χ * Real.cos χ * β + Real.cos χ * Real.sin χ * ξ₁) = β * β := by
        linear_combination hC2 + Real.cos χ * ξ₁ * htan
      exact mul_left_cancel₀ hβ.ne' this
    have c1 : (Complex.cos (χ : ℂ)).re = Real.cos χ := Complex.cos_ofReal_re χ
    have c2 : (Complex.sin (χ : ℂ)).re = Real.sin χ := Complex.sin_ofReal_re χ
    apply Complex.ext
    · simp
      rw [c1, c2]
      linarith
    · simp
      rw [c1, c2]
      linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / ‖UpZ ξ₁ β‖ := ⟨_, rfl⟩
  have hZ0 : UpZ ξ₁ β ≠ 0 := by
    rw [hZ]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hC.ne') (Complex.exp_ne_zero _)
  have hU0 : Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) ≠ 0 := by
    intro h0
    have hn := S.Up_xi_normSq
    rw [h0, norm_zero] at hn
    have hD : 0 < 2 * b * ξ₁ - 2 * k * Real.sin ξ₁ := by linarith [S.kd.free_deriv]
    have h1 : (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) * (ζ₁ ^ 2 - ξ₁ ^ 2) = 0 := by
      rw [← hn]; ring
    have h : ζ₁ ^ 2 - ξ₁ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hD.ne'
      · exact h
    have hζ := S.kd.hζ
    have hz : ζ₁ = ξ₁ := by nlinarith
    have r1 := S.kd.free_root
    have r2 := S.kd.bond_root
    rw [hz] at r2
    linarith [S.kd.hkp]
  have hr0 : 0 < r := by
    rw [hr]
    exact div_pos (norm_pos_iff.mpr hU0) (norm_pos_iff.mpr hZ0)
  rw [← hr, hZ] at hU
  have e : Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)
      = ((r * Real.cos χ : ℝ) : ℂ) * (Complex.cos ((χ + θ : ℝ) : ℂ)
        + Complex.sin ((χ + θ : ℝ) : ℂ) * I) := by
    rw [hU, ← Complex.exp_mul_I]
    push_cast
    rw [show ((χ : ℂ) + θ) * I = χ * I + θ * I by ring, Complex.exp_add]
    ring
  unfold waveChi
  rw [e, ← hχ]
  have hθ' := abs_le.mp hθ
  refine Complex.arg_mul_cos_add_sin_mul_I (mul_pos hr0 hC) ⟨?_, ?_⟩
  · have := Real.pi_gt_three; norm_num at hθ'; linarith
  · have := Real.pi_gt_three; norm_num at hθ'; linarith

end LatticeFracture

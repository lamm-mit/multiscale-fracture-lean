/-
# The scaled force on the line `Im ξ = -3`, with the constant of that line only

Same as `WHData.scaled_line3` and `WHData.scaled_invT3` (text transform of their proofs), but
the constant `N` is only required on the line `Im ξ = -3`, where the transform of a force
supported left of `a + 1` carries the factor `e^{3(a+1)}`.
-/
import LatticeFracture.WienerHopf.GqaSplit

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

/-- **The scaled force on the line `Im ξ = -3`.** -/
theorem WHData.scaled_line3' (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ} {N : ℝ}
    (hF3 : ∀ x : ℝ, ‖(x : ℂ) + ((-3 : ℝ) : ℂ) * I‖ * ‖F ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖ ≤ N) (x : ℝ) :
    ‖F ((x : ℂ) + ((-3 : ℝ) : ℂ) * I) * RMq (qU k b ξ₁) Lm ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖
      ≤ N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (k * (6 + 0.28 * x ^ 2)) := by
  have hk := W.kd.hk
  have hN : 0 ≤ N := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hF3 0)
  set ξ : ℂ := (x : ℂ) + ((-3 : ℝ) : ℂ) * I with hξd
  have him : ξ.im = -3 := by rw [hξd]; simp
  have hre : ξ.re = x := by rw [hξd]; simp
  have h3 : -3 ≤ ξ.im := by rw [him]
  have h0 : ξ.im ≤ 0 := by rw [him]; norm_num
  have hc0 : 0 < k * (6 + 0.28 * x ^ 2) := by positivity
  have hCl : k * (6 + 0.28 * x ^ 2) ≤ ‖hC k b ξ‖ := by
    have := hC_line3_lower hk hb hb2 (-x)
    have e : ((-x : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * I = -ξ := by rw [hξd]; push_cast; ring
    rw [e, hC_neg] at this
    simpa using this
  have hI : 0 < ‖ξ - I‖ := norm_pos_iff.mpr (sub_I_ne_zero' (by linarith))
  have hp1 : 2 ≤ ‖ξ + I‖ := by
    have := Complex.abs_im_le_norm (ξ + I)
    rw [add_im, him, I_im] at this
    norm_num at this
    exact this
  have hm1 : 4 ≤ ‖ξ - I‖ := by
    have := Complex.abs_im_le_norm (ξ - I)
    rw [sub_im, him, I_im] at this
    norm_num at this
    exact this
  have hq8 : 8 ≤ ‖ξ ^ 2 + 1‖ := by
    rw [sq_add_one_factor, norm_mul]; nlinarith
  have hQ : ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ ≤ ‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / 8) := by
    have e : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 = (ξ ^ 2 + 1) - ((1 + ξ₁ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have t := norm_sub_le (ξ ^ 2 + 1) ((1 + ξ₁ ^ 2 : ℝ) : ℂ)
    rw [← e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at t
    nlinarith [sq_nonneg ξ₁]
  have hq0 : 0 < ‖ξ ^ 2 + 1‖ := by linarith
  rw [scaled_eq_gF, norm_mul]
  have hl : ‖ell0 ξ‖ = 1 / ‖ξ ^ 2 + 1‖ := by unfold ell0; rw [norm_div, norm_one]
  rw [hl, mul_one_div, div_le_div_iff₀ hq0 hc0]
  have hg := W.gF_norm_le (Lm := Lm) hb F h3 h0 hc0 hCl
  rw [le_div_iff₀ (mul_pos hc0 hI)] at hg
  -- ‖gF‖ c₀ ‖ξ - i‖ ≤ ‖F‖ ‖ξ‖² ‖Q‖ e^B ≤ N ‖ξ - i‖ ‖ξ²+1‖ (1 + …) e^B
  have hmain : ‖F ξ‖ * ‖ξ‖ ^ 2 * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ * Real.exp B
      ≤ N * ‖ξ - I‖ * (‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / 8)) * Real.exp B := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have e2 : ‖F ξ‖ * ‖ξ‖ ^ 2 * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖
        = (‖ξ‖ * ‖F ξ‖) * ‖ξ‖ * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ := by ring
    rw [e2]
    exact mul_le_mul (mul_le_mul (hF3 x) (norm_le_norm_sub_I h0) (norm_nonneg _) hN) hQ
      (norm_nonneg _) (mul_nonneg hN hI.le)
  have hfin := hg.trans hmain
  have e3 : ‖gF k b ξ₁ Lm F ξ‖ * (k * (6 + 0.28 * x ^ 2) * ‖ξ - I‖)
      = (‖gF k b ξ₁ Lm F ξ‖ * (k * (6 + 0.28 * x ^ 2))) * ‖ξ - I‖ := by ring
  have e4 : N * ‖ξ - I‖ * (‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / 8)) * Real.exp B
      = (N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B * ‖ξ ^ 2 + 1‖) * ‖ξ - I‖ := by ring
  rw [e3, e4] at hfin
  exact le_of_mul_le_mul_right hfin hI

/-- Size of the integral on `Im ξ = -3`. -/
theorem WHData.scaled_invT3' (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ}
    {N : ℝ} (hF3 : ∀ x : ℝ, ‖(x : ℂ) + ((-3 : ℝ) : ℂ) * I‖ * ‖F ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖ ≤ N) (s : ℝ) :
    ‖invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3) s‖
      ≤ N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (6 * k) / (2 * 0.216)
        * Real.exp (-3 * s) := by
  have hk := W.kd.hk
  have hN : 0 ≤ N := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hF3 0)
  refine invT_norm_le_scaled (by norm_num) (fun x => ?_) s
  refine (W.scaled_line3' hb hb2 hF3 x).trans ?_
  rw [div_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith [sq_nonneg x]

end

end LatticeFracture

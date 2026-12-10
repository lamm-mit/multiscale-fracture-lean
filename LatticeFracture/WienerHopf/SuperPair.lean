/-
# The supersonic tip solution as a pair of the soft chain

* `KernelData.exists_supWH`: for `0 < k₁ < b < k` (with `b ≥ k/4` through `KernelData`) the
  Wiener–Hopf data `SupWH` of the supersonic tip problem exist.
* `SupWH.pair`: the solution `supP F`, `supN F` of `gC k b kp · P + q₁ · N = F` is a
  `ViscPair` of the soft chain `k₁` with zero viscosity and forcing `F - κ m P`,
  `κ = k - k₁`, `m = 2 - 2 cos ξ`.  Hence the whole pair theory (equation in physical
  space, decay ahead, flat wake without waves) applies to the supersonic tip.
-/
import LatticeFracture.WienerHopf.SuperSolver

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem qV_zero_visc (k b : ℝ) (ξ : ℂ) : qV k b 0 ξ = qF k b ξ := by
  unfold qV qF; simp

theorem gV_zero_add (k k₁ b kp : ℝ) (ξ : ℂ) :
    gV k₁ b kp 0 ξ + ((k - k₁ : ℝ) : ℂ) * (2 * (1 - Complex.cos ξ)) = gC k b kp ξ := by
  unfold gV hV gC hC; push_cast; ring

/-- **Existence of the Wiener–Hopf data of the supersonic tip.** -/
theorem KernelData.exists_supWH {k b kp ξ₁ ζ₁ k₁ : ℝ} (h : KernelData k b kp ξ₁ ζ₁)
    (hk₁ : 0 < k₁) (hkb : k₁ < b) :
    ∃ (s Bt q0 : ℝ) (Lp Lm : ℂ → ℂ), SupWH k k₁ b kp ζ₁ s Bt q0 Lp Lm := by
  obtain ⟨σ, B, Lp, Lm, hσ, hσh, hLp, hLm, hbp, hbm, hfac⟩ := h.super_factorization hk₁ hkb
  have hb := h.hb
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + 16 * k₁ / b := ⟨_, rfl⟩
  have h16 : 0 ≤ 16 * k₁ / b := by positivity
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  set R : Set ℂ := Icc (-X) X ×ℂ Icc (-(σ / 2)) (σ / 2) with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have h0R : (0 : ℂ) ∈ R := by
    rw [hR, Complex.mem_reProdIm]
    simp only [zero_re, zero_im, mem_Icc]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcont : ContinuousOn (fun ξ : ℂ => ‖qF k₁ b ξ‖) R :=
    (qF_differentiable k₁ b).continuous.norm.continuousOn
  obtain ⟨ξm, hξm, hmin⟩ := hRc.exists_isMinOn ⟨0, h0R⟩ hcont
  have hξm' : |ξm.im| < σ := by
    rw [hR, Complex.mem_reProdIm] at hξm
    exact lt_of_le_of_lt (abs_le.mpr hξm.2) (by linarith)
  have hpos : 0 < ‖qF k₁ b ξm‖ := norm_pos_iff.mpr (hfac ξm hξm').1
  have hqlow : ∀ ξ : ℂ, |ξ.im| ≤ σ / 2 → min ‖qF k₁ b ξm‖ (b / 2) ≤ ‖qF k₁ b ξ‖ := by
    intro ξ him
    rcases le_or_gt |ξ.re| X with hre | hre
    · have hmem : ξ ∈ R := by
        rw [hR, Complex.mem_reProdIm]
        exact ⟨abs_le.mp hre, abs_le.mp him⟩
      exact (min_le_left _ _).trans (hmin hmem)
    · refine (min_le_right _ _).trans ?_
      have hn : X ≤ ‖ξ‖ := hre.le.trans (Complex.abs_re_le_norm ξ)
      have hn1 : 1 ≤ ‖ξ‖ := hX1.trans hn
      have hn2 : 0 < ‖ξ‖ ^ 2 := by positivity
      have hfar : 16 * k₁ ≤ b * ‖ξ‖ ^ 2 := by
        have h3 : 16 * k₁ / b ≤ ‖ξ‖ := by rw [hX] at hn; linarith
        have h4 : 16 * k₁ ≤ b * ‖ξ‖ := by rw [div_le_iff₀ hb] at h3; linarith
        nlinarith
      have hlow := hC_lower hk₁ hb (ξ := ξ) (by linarith) hfar
      rw [hC_eq, norm_mul, norm_pow] at hlow
      by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_left hcon hn2]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbp 0 (by simp; linarith))
  refine ⟨σ / 2, B, min ‖qF k₁ b ξm‖ (b / 2), Lp, Lm, hk₁, hb, h.hkp, h.hζ, by linarith,
    by linarith, lt_min hpos (by linarith), hB0, fun ξ hξ => hLp ξ (by linarith),
    fun ξ hξ => hLm ξ (by linarith), fun ξ hξ => hbp ξ hξ.le, fun ξ hξ => hbm ξ hξ.le,
    fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · rw [qV_zero_visc]; exact hqlow ξ hξ.le
  · rw [qV_zero_visc, h.gC_factor, (hfac ξ (lt_of_lt_of_le hξ (by linarith))).2]; ring

section

variable {k k₁ b kp ζ₁ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ} (W : SupWH k k₁ b kp ζ₁ s Bt q0 Lp Lm)
include W

/-- **The supersonic tip solution is a pair of the soft chain**, with the tail of the
stiffness jump as part of the forcing. -/
theorem SupWH.pair (hκ : k₁ ≤ k) {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) :
    ViscPair k₁ b kp 0 s (q0 * s ^ 2 / 16)
      (fun ξ => F ξ - ((k - k₁ : ℝ) : ℂ) * (2 * (1 - Complex.cos ξ)) * supP k₁ b ζ₁ Lp Lm F ξ)
      (supP k₁ b ζ₁ Lp Lm F) (supN k₁ b ζ₁ Lm F)
      (Nf + 8 * (k - k₁) * supCp ζ₁ s Bt q0 Nf) (supCp ζ₁ s Bt q0 Nf)
      (supCn ζ₁ s Bt q0 Nf) := by
  have hs := W.hs
  have hsh := W.hsh
  have hq0 := W.hq0
  have hζ := W.hζ
  have hκ0 : 0 ≤ k - k₁ := by linarith
  have hNf := hF.nonneg hs
  have hG := W.supGC_nonneg hF
  have hK := W.supK_nonneg hF
  have hCp : 0 ≤ supCp ζ₁ s Bt q0 Nf := by unfold supCp; positivity
  have hCn : 0 ≤ supCn ζ₁ s Bt q0 Nf := by unfold supCn; positivity
  refine ⟨W.hk₁, W.hb, W.hkp, le_rfl, hs, by linarith, by positivity, by positivity, hCp,
    hCn, fun ξ h h0 => ?_, fun x => ?_, fun ξ h => ?_, fun ξ h => ?_,
    fun ξ h => W.supP_diff hF h, fun ξ h => W.supP_bdd hF h, fun ξ h => W.supN_diff hF h,
    fun ξ h => W.supN_bdd hF h, fun ξ h => ?_⟩
  · rw [hV_eq]
    exact mul_ne_zero (pow_ne_zero 2 h0) (W.qV_ne h)
  · have him : ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).im = -(s / 4) := line_im x (-(s / 4))
    have hre : ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).re = x := line_re x (-(s / 4))
    have hin : |((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).im| < s := by
      rw [him, abs_neg, abs_of_pos (by linarith)]; linarith
    have hq := W.q_low _ hin
    set ξ : ℂ := (x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I with hξ
    have hn : ‖ξ‖ ^ 2 = x ^ 2 + (s / 4) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    rw [hV_eq, norm_mul, norm_pow, hn]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have h1 : s ^ 2 / 16 * (1 + x ^ 2) ≤ x ^ 2 + (s / 4) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hs2)]
    calc q0 * s ^ 2 / 16 * (1 + x ^ 2) = (s ^ 2 / 16 * (1 + x ^ 2)) * q0 := by ring
      _ ≤ (x ^ 2 + (s / 4) ^ 2) * ‖qV k₁ b 0 ξ‖ := mul_le_mul h1 hq hq0.le (by positivity)
  · exact (hF.diff ξ h).sub (((differentiableAt_const _).mul ((differentiableAt_const _).mul
      ((differentiableAt_const _).sub Complex.differentiable_cos.differentiableAt))).mul
      (W.supP_diff hF (abs_lt.mp h).1))
  · have hm := norm_m_le (ξ := ξ) (by linarith [h.le])
    have hP := W.supP_bdd hF (abs_lt.mp h).1
    have hpI : 0 < ‖ξ + I‖ := norm_pos_iff.mpr (add_I_ne_zero' (by linarith [(abs_lt.mp h).1]))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hκ0, add_div]
    refine add_le_add (hF.bdd ξ h) ?_
    calc (k - k₁) * ‖2 * (1 - Complex.cos ξ)‖ * ‖supP k₁ b ζ₁ Lp Lm F ξ‖
        ≤ (k - k₁) * 8 * (supCp ζ₁ s Bt q0 Nf / ‖ξ + I‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm hκ0) hP (norm_nonneg _) (by positivity)
      _ = 8 * (k - k₁) * supCp ζ₁ s Bt q0 Nf / ‖ξ + I‖ := by ring
  · have := W.sol_eq hF h
    have hg := gV_zero_add k k₁ b kp ξ
    beta_reduce
    linear_combination this + supP k₁ b ζ₁ Lp Lm F ξ * hg

/-- Lower bound of the soft symbol on the upper line, for the wake estimate. -/
theorem SupWH.hV_upper (x : ℝ) :
    q0 * s ^ 2 / 16 * (1 + x ^ 2) ≤ ‖hV k₁ b 0 ((x : ℂ) + ((s / 4 : ℝ) : ℂ) * I)‖ := by
  have hs := W.hs
  have hsh := W.hsh
  have hq0 := W.hq0
  have him : ((x : ℂ) + ((s / 4 : ℝ) : ℂ) * I).im = s / 4 := line_im x (s / 4)
  have hre : ((x : ℂ) + ((s / 4 : ℝ) : ℂ) * I).re = x := line_re x (s / 4)
  have hin : |((x : ℂ) + ((s / 4 : ℝ) : ℂ) * I).im| < s := by
    rw [him, abs_of_pos (by linarith)]; linarith
  have hq := W.q_low _ hin
  set ξ : ℂ := (x : ℂ) + ((s / 4 : ℝ) : ℂ) * I with hξ
  have hn : ‖ξ‖ ^ 2 = x ^ 2 + (s / 4) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  rw [hV_eq, norm_mul, norm_pow, hn]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have h1 : s ^ 2 / 16 * (1 + x ^ 2) ≤ x ^ 2 + (s / 4) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hs2)]
  calc q0 * s ^ 2 / 16 * (1 + x ^ 2) = (s ^ 2 / 16 * (1 + x ^ 2)) * q0 := by ring
    _ ≤ (x ^ 2 + (s / 4) ^ 2) * ‖qV k₁ b 0 ξ‖ := mul_le_mul h1 hq hq0.le (by positivity)

/-- **Flat wake of the supersonic tip solution**: behind the tip the profile is a straight
line up to an exponentially small error; no wave follows the tip. -/
theorem SupWH.wake (hκ : k₁ ≤ k) {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) :
    ∀ η : ℝ, η ≤ 0 →
      ‖UcG k₁ b kp 0 s
          (fun ξ => F ξ - ((k - k₁ : ℝ) : ℂ) * (2 * (1 - Complex.cos ξ))
            * supP k₁ b ζ₁ Lp Lm F ξ) (supP k₁ b ζ₁ Lp Lm F) η
        - (supN k₁ b ζ₁ Lm F 0 * η + deriv (supN k₁ b ζ₁ Lm F) 0 * I)‖
        ≤ wakeC kp s (q0 * s ^ 2 / 16) (Nf + 8 * (k - k₁) * supCp ζ₁ s Bt q0 Nf)
            (supCp ζ₁ s Bt q0 Nf) (supCn ζ₁ s Bt q0 Nf) / 2 * Real.exp (s / 4 * η) :=
  fun η hη => ((W.pair hκ hF).wake W.hV_upper η hη).1

end

end LatticeFracture

/-
# The solution of the linear supersonic problem: harmonic crack, free response, tip average

`SupWH.tip_split`: the constructed solution of the linear problem with crossing bond
`ηs ≤ -1` is an affine solution (`AffSol`) and splits as in `AffSol.tip_split`: a multiple
of the harmonic crack, the free response of the deficit force, and the convolution term.
(Generated from the proof of `SupWH.stiff_split`.)
-/
import LatticeFracture.WienerHopf.SupSplit
import LatticeFracture.WienerHopf.AffTip

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

set_option maxHeartbeats 800000 in
/-- **The constructed solution: harmonic crack, free response, tip average.** -/
theorem SupWH.tip_split {k k₁ b kp ζs s Bt q0 : ℝ} {Ls Ms : ℂ → ℂ}
    (W : SupWH k k₁ b kp ζs s Bt q0 Ls Ms) (hK : k₁ ≤ k) {ηs : ℝ} (hηs : ηs ≤ -1) (d : ℝ)
    {f : ℝ → ℂ} {ℓ Mf : ℝ} (h : CForce f ℓ Mf)
    (hc : ∀ η : ℝ, η ∉ ({ηs, ηs + 1, -1, 0, 1} : Set ℝ) → ContinuousAt f η)
    (hself : ∀ η : ℝ, f η = ((linF (k - k₁) d ηs (fun x =>
      (GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζs Ls Ms) f x).re) η : ℝ) : ℂ))
    {ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (Wk : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) (hσ : σ ≤ s / 4)
    (hbl : 81 / 100 * k ≤ b) (hbu : b ≤ 49 / 50 * k) :
    ∃ (U U1 : ℝ → ℝ) (ε : ℝ),
      U = (fun η => (GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζs Ls Ms) f η).re) ∧
      AffSol k k₁ kp b ηs d ε ({ηs, ηs + 1, -1, 0, 1} : Set ℝ) U U1 ∧
      ∃ (c M γ : ℝ), 0 < γ ∧ StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1)
          (affG2 k k₁ d U) (affG2' k k₁ U1) ∧
        ∀ η, U η = c * (UcF k b kp σ Lp η).re
          + (invT (fun ξ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ / hC k b ξ)
              (-(σ / 2 / 4)) η).re
          + (cTip k b ξ₁ ζ₁ Lp Lm (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))
              * UcF k b kp σ Lp η).re
          + (I / cN Lp * ∫ s in Ioi (0 : ℝ),
              tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
                * RMq (qU k b ξ₁) Lm ζ) (-3)) s * U1cF k b kp σ Lp (η - s)).re := by
  obtain ⟨ε, hA, -, -⟩ := W.balances hK ηs d h hc hself
  have hS := linF_finite ηs
  have M := W.tipSolver hK
  have hs := W.hs
  have hs4 : 0 < s / 4 := by linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ η : ℝ,
      ‖GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζs Ls Ms) f η‖ ≤ C * Real.exp (-(s / 4) * η) ∧
      ‖GY1c k₁ b kp 0 (k - k₁) s (supP k₁ b ζs Ls Ms) f η‖ ≤ C * Real.exp (-(s / 4) * η) :=
    ⟨_, fun η => M.Yc_decay h hS hc (W.zpairS hK h hS hc) W.hV_upper η⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ η : ℝ, η ≤ 0 →
      ‖GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζs Ls Ms) f η
          - (GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζs Ms) f 0 * η
            + deriv (GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζs Ms) f) 0 * I)‖
        ≤ C' * Real.exp (s / 4 * η) ∧
      ‖GY1c k₁ b kp 0 (k - k₁) s (supP k₁ b ζs Ls Ms) f η
          - GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζs Ms) f 0‖ ≤ C' * Real.exp (s / 4 * η) :=
    ⟨_, fun η hη => M.Yc_wake h hS hc (W.zpairS hK h hS hc) W.hV_upper η hη⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℂ,
      Y = GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζs Ls Ms) f := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ Y1 : ℝ → ℂ,
      Y1 = GY1c k₁ b kp 0 (k - k₁) s (supP k₁ b ζs Ls Ms) f := ⟨_, rfl⟩
  obtain ⟨Z0, hZ0⟩ : ∃ Z0 : ℂ,
      Z0 = GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζs Ms) f 0 := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℂ,
      D0 = deriv (GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζs Ms) f) 0 := ⟨_, rfl⟩
  rw [← hY, ← hY1] at hC hC' hA
  rw [← hZ0, ← hD0] at hC'
  rw [← hY]
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0).1
    simpa using this
  have hC0' : 0 ≤ C' := by
    have := (norm_nonneg _).trans (hC' 0 le_rfl).1
    simpa using this
  have hw1 : ∀ η, η ≤ 0 → |(Y1 η).re - Z0.re| ≤ C' * Real.exp (s / 4 * η) := by
    intro η hη
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hC' η hη).2
  have hexp1 : Tendsto (fun η : ℝ => C' * Real.exp (s / 4 * η)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => s / 4 * η) atBot atBot := tendsto_id.const_mul_atBot hs4
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul C'
    rw [mul_zero] at h2
    exact h2
  have hb1 : Tendsto (fun x => (Y1 x).re) atBot (𝓝 Z0.re) := by
    have h0 : Tendsto (fun x => (Y1 x).re - Z0.re) atBot (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hexp1
      filter_upwards [eventually_le_atBot (0 : ℝ)] with η hη
      rw [Real.norm_eq_abs]
      exact hw1 η hη
    have := h0.add_const Z0.re
    rw [zero_add] at this
    refine this.congr fun x => ?_
    ring
  have hε : ε = Z0.re := tendsto_nhds_unique hA.bot1 hb1
  obtain ⟨c, M, hS, hsplit⟩ := hA.tip_split (γ := s / 4) (C := C + C') (c0 := (D0 * I).re) Wk hbl hbu
    hK hηs hs4 hσ
    (fun η hη => by
      have hE := Real.exp_nonneg (-(s / 4) * η)
      have t := mul_nonneg hC0' hE
      exact ⟨by linarith [(Complex.abs_re_le_norm _).trans (hC η).1],
        by linarith [(Complex.abs_re_le_norm _).trans (hC η).2]⟩)
    (fun η hη => by
      have hE := Real.exp_nonneg (s / 4 * η)
      have t := mul_nonneg hC0 hE
      have e : (Y η).re - (ε * η + (D0 * I).re) = (Y η - (Z0 * η + D0 * I)).re := by
        rw [hε]; simp
      constructor
      · rw [e]
        linarith [(Complex.abs_re_le_norm _).trans (hC' η hη).1]
      · rw [hε]
        linarith [hw1 η hη])
  exact ⟨_, _, ε, rfl, hA, c, M, s / 4, hs4, hS, hsplit⟩

end LatticeFracture

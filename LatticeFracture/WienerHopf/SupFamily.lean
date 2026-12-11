/-
# The family of constructed solutions, one for every crossing position

`SupWH.family`: for every crossing position `ηs ≤ -1` the linear supersonic problem has a
solution (Fredholm alternative with the uniqueness theorem), and it is an affine solution
with the decomposition of `SupWH.tip_split`.
-/
import LatticeFracture.WienerHopf.SupTip
import LatticeFracture.WienerHopf.SuperUnique

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- **A solution for every crossing position**, with its decomposition. -/
theorem SupWH.family {k k₁ b kp ζs s Bt q0 : ℝ} {Ls Ms : ℂ → ℂ}
    (W : SupWH k k₁ b kp ζs s Bt q0 Ls Ms) (hK : k₁ < k) (hb : k₁ < b) {ηs : ℝ}
    (hηs : ηs ≤ -1) (d : ℝ)
    {ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (Wk : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) (hσ : σ ≤ s / 4)
    (hbl : 81 / 100 * k ≤ b) (hbu : b ≤ 49 / 50 * k) :
    ∃ (U U1 : ℝ → ℝ) (ε c M γ : ℝ),
      AffSol k k₁ kp b ηs d ε ({ηs, ηs + 1, -1, 0, 1} : Set ℝ) U U1 ∧
      StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1) ∧
        ∀ η, U η = c * (UcF k b kp σ Lp η).re
          + (invT (fun ξ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ / hC k b ξ)
              (-(σ / 2 / 4)) η).re
          + (cTip k b ξ₁ ζ₁ Lp Lm (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))
              * UcF k b kp σ Lp η).re
          + (I / cN Lp * ∫ s in Ioi (0 : ℝ),
              tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
                * RMq (qU k b ξ₁) Lm ζ) (-3)) s * U1cF k b kp σ Lp (η - s)).re := by
  obtain ⟨f, Mf, hf, hc, hself⟩ := exists_linear_force W hK.le d
    (⟨min_le_right _ _, min_le_left _ _, hηs.trans (by norm_num)⟩ :
      min ηs (-1) ≤ -1 ∧ min ηs (-1) ≤ ηs ∧ ηs ≤ 0)
    (fun f Mf hf hc hself => W.linear_unique hK hb ηs hf hc hself)
  obtain ⟨U, U1, ε, -, hA, c, M, γ, -, hS, hdec⟩ :=
    W.tip_split hK.le hηs d hf hc hself Wk hσ hbl hbu
  exact ⟨U, U1, ε, c, M, γ, hA, hS, hdec⟩

/-- **A solution for every crossing position**, with its decomposition and the force it
comes from (for the final assembly). -/
theorem SupWH.family' {k k₁ b kp ζs s Bt q0 : ℝ} {Ls Ms : ℂ → ℂ}
    (W : SupWH k k₁ b kp ζs s Bt q0 Ls Ms) (hK : k₁ < k) (hb : k₁ < b) {ηs : ℝ}
    (hηs : ηs ≤ -1) (d : ℝ)
    {ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (Wk : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) (hσ : σ ≤ s / 4)
    (hbl : 81 / 100 * k ≤ b) (hbu : b ≤ 49 / 50 * k) :
    ∃ (U U1 : ℝ → ℝ) (ε c M γ : ℝ) (f : ℝ → ℂ) (Mf : ℝ),
      (CForce f (-(min ηs (-1))) Mf ∧
        (∀ η : ℝ, η ∉ ({ηs, ηs + 1, -1, 0, 1} : Set ℝ) → ContinuousAt f η) ∧
        (∀ η : ℝ, f η = ((linF (k - k₁) d ηs (fun x =>
          (GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζs Ls Ms) f x).re) η : ℝ) : ℂ)) ∧
        U = (fun η => (GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζs Ls Ms) f η).re)) ∧
      AffSol k k₁ kp b ηs d ε ({ηs, ηs + 1, -1, 0, 1} : Set ℝ) U U1 ∧
      StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1) ∧
        ∀ η, U η = c * (UcF k b kp σ Lp η).re
          + (invT (fun ξ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ / hC k b ξ)
              (-(σ / 2 / 4)) η).re
          + (cTip k b ξ₁ ζ₁ Lp Lm (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))
              * UcF k b kp σ Lp η).re
          + (I / cN Lp * ∫ s in Ioi (0 : ℝ),
              tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
                * RMq (qU k b ξ₁) Lm ζ) (-3)) s * U1cF k b kp σ Lp (η - s)).re := by
  obtain ⟨f, Mf, hf, hc, hself⟩ := exists_linear_force W hK.le d
    (⟨min_le_right _ _, min_le_left _ _, hηs.trans (by norm_num)⟩ :
      min ηs (-1) ≤ -1 ∧ min ηs (-1) ≤ ηs ∧ ηs ≤ 0)
    (fun f Mf hf hc hself => W.linear_unique hK hb ηs hf hc hself)
  obtain ⟨U, U1, ε, hU, hA, c, M, γ, -, hS, hdec⟩ :=
    W.tip_split hK.le hηs d hf hc hself Wk hσ hbl hbu
  exact ⟨U, U1, ε, c, M, γ, f, Mf, ⟨hf, hc, hself, hU⟩, hA, hS, hdec⟩

end LatticeFracture

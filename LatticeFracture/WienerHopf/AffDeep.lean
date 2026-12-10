/-
# Closeness to the harmonic crack right of the window, free part on the deeper line

`aff_right_close` with the free response bounded on `Im ξ = -7/2` (`LowDeep`): coefficient
`0.1718 / k` with the weights `2/7` (window part) and `2 e^{-7/2} / 7` (wake part) and the decay
`e^{-7/2 (η - ηs - 1)}`, instead of `1 / (2.592 k)`, `1/3`, `e^{-3}/3` and `e^{-3 (η - ηs - 1)}`.
The convolution part is unchanged.
-/
import LatticeFracture.WienerHopf.AffClose
import LatticeFracture.WienerHopf.LowDeep

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- **Size of the free response right of the window, deeper line**: `η ≥ ηs + 1`. -/
theorem affFree_le35 {k k₁ d ηs γ M M₁ M₂ b σ : ℝ} {U U1 : ℝ → ℝ} (hk0 : 0 < k)
    (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) (hσ : 0 < σ) (hσh : σ ≤ 1 / 2)
    (hS : StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1))
    (hM1 : ∀ t, t ≤ ηs → |affG1 k k₁ U t| ≤ M₁)
    (hM2 : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |affG2 k k₁ d U t| ≤ M₂) {η : ℝ} (hη : ηs + 1 ≤ η) :
    ‖invT (fun ξ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ / hC k b ξ) (-(σ / 2 / 4)) η‖
      ≤ (M₂ / (7 / 2) + M₁ * (Real.exp (-(7 / 2)) / (7 / 2))) * 0.1718 / k
          * Real.exp (-(7 / 2) * (η - ηs - 1)) := by
  rw [hS.FhC_shift35 hk0 hb (by linarith) (τ := σ / 2 / 4) (by linarith) (by linarith) hη]
  exact hS.FhC_line35_sharp hk0 hb hb2 hM1 hM2 η

/-- **Right of the window the solution is a multiple of the harmonic crack up to explicit
rests**, with the free part taken on the line `Im ξ = -7/2`. -/
theorem aff_right_close35 {k k₁ kp d ηs γ M b ξ₁ ζ₁ β σ B E₁ E₂ M₁ M₂ h c : ℝ} {U U1 : ℝ → ℝ}
    {Lm : ℂ → ℂ} (S : SupKData k b kp ξ₁ ζ₁ β)
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hσβ : σ ≤ β)
    (hk : k₁ ≤ k) (hηs : ηs ≤ -1)
    (hS : StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1))
    (hM1 : ∀ t, t ≤ ηs → |affG1 k k₁ U t| ≤ M₁)
    (hM2 : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |affG2 k k₁ d U t| ≤ M₂)
    (hE1 : ∀ t, t ≤ ηs → |U1 (t + 1) - 2 * U1 t + U1 (t - 1)| ≤ E₁)
    (hE2 : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |U1 t - U1 (t - 1)| ≤ E₂) {η : ℝ} (hη : ηs + 1 ≤ η)
    (hh : ∀ t, t ≤ η → ‖U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t‖ ≤ h)
    (hdec : U η = c * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re
        + (invT (fun ξ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ / hC k b ξ)
            (-(σ / 2 / 4)) η).re
        + (cTip k b ξ₁ ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))
            * UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re
        + (I / cN (LpS k b kp ξ₁ ζ₁ β) * ∫ s in Ioi (0 : ℝ),
            tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
              * RMq (qU k b ξ₁) Lm ζ) (-3)) s
              * U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (η - s)).re) :
    |U η - (c + (cTip k b ξ₁ ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm
          (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))).re)
        * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re|
      ≤ (M₂ / (7 / 2) + M₁ * (Real.exp (-(7 / 2)) / (7 / 2))) * 0.1718 / k
          * Real.exp (-(7 / 2) * (η - ηs - 1))
        + 4 / 3 * ((affC3 k k₁ d ηs ξ₁ B E₁ E₂ U
          + ‖(ζ₁ : ℂ) - I‖ * (affC3 k k₁ d ηs ξ₁ B E₁ E₂ U / 3)) / 3) / 3 * h
            / ‖cN (LpS k b kp ξ₁ ζ₁ β)‖ := by
  have hfree := affFree_le35 (b := b) (σ := σ) S.kd.hk S.hb S.hb2 W.hσ W.hσh hS hM1 hM2 hη
  have hconv := affConv_le W S.hb S.hb2 hk hηs hS hE1 hE2 hh
  have h1 := (Complex.abs_re_le_norm _).trans hfree
  have h2 := (Complex.abs_re_le_norm _).trans hconv
  rw [S.mul_UcF_re W hσβ] at hdec
  have e : U η - (c + (cTip k b ξ₁ ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm
          (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))).re)
        * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re
      = (invT (fun ξ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ / hC k b ξ)
            (-(σ / 2 / 4)) η).re
        + (I / cN (LpS k b kp ξ₁ ζ₁ β) * ∫ s in Ioi (0 : ℝ),
            tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
              * RMq (qU k b ξ₁) Lm ζ) (-3)) s
              * U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (η - s)).re := by
    rw [hdec]; ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end LatticeFracture

/-
# Closeness to a multiple of the harmonic crack right of the window

For the glue `k/10` data the harmonic crack `H = Re UcF` is real, so the decomposition of
`AffSol.tip_split` reads `U = c' H + (free response) + (convolution term)` with one real
multiple `c' = c + Re cTip`.  Right of the window both rests are explicitly small.
-/
import LatticeFracture.WienerHopf.AffTip
import LatticeFracture.WienerHopf.UcFReal

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- **Right of the window the solution is a multiple of the harmonic crack up to explicit
rests.** -/
theorem aff_right_close {k k₁ kp d ηs γ M b ξ₁ ζ₁ β σ B E₁ E₂ M₁ M₂ h c : ℝ} {U U1 : ℝ → ℝ}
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
      ≤ (M₂ / 3 + M₁ * (Real.exp (-3) / 3)) / (2.592 * k) * Real.exp (-3 * (η - ηs - 1))
        + 4 / 3 * ((affC3 k k₁ d ηs ξ₁ B E₁ E₂ U
          + ‖(ζ₁ : ℂ) - I‖ * (affC3 k k₁ d ηs ξ₁ B E₁ E₂ U / 3)) / 3) / 3 * h
            / ‖cN (LpS k b kp ξ₁ ζ₁ β)‖ := by
  have hfree := affFree_le (b := b) (σ := σ) S.kd.hk S.hb S.hb2 W.hσ W.hσh hS hM1 hM2 hη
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

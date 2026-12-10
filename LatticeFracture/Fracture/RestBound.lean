/-
# The rest right of the window from the strain ranges

`aff_right_close35c` with all its inputs filled in: if the strain of the wake bonds lies in
`[d + gL, d + gU]` and the strain of the window bonds in `[d + hL, d + hU]`, the distance of the
solution from a multiple of the harmonic crack at `η ≥ ηs + 1` is at most

  `F₀ e^{-7/2 (η - ηs - 1)} + δc`,

where `F₀` is linear in the wake range and `δc` (the convolution rest, uniform in `η`) is linear
in `|φ|` and in the force jump `Δ`, with the slope constant `slopeMax` of the harmonic crack.
-/
import LatticeFracture.Fracture.RestInputs
import LatticeFracture.WienerHopf.SlopeUniform

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The slope constant of the harmonic crack valid at every position. -/
noncomputable def slopeMax (k b kp ξ₁ ζ₁ β σ : ℝ) : ℝ :=
  max (slopeBack k b kp ξ₁ ζ₁ β)
    (2 * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re
      + (k * (3 * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re
          + ((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re + slopeBack k b kp ξ₁ ζ₁ β))
        + kp * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re) / b / 2)

/-- The free part of the rest at the right end of the window. -/
noncomputable def restFree (k k₁ gL gU G : ℝ) : ℝ :=
  ((k - k₁) * G / (7 / 2) + (k - k₁) * (gU - gL) * (Real.exp (-(7 / 2)) / (7 / 2))) * 0.1718 / k

/-- The convolution part of the rest. -/
noncomputable def restConv (k k₁ kp b d ηs ξ₁ ζ₁ β σ B Δ : ℝ) (U : ℝ → ℝ) : ℝ :=
  9 / 7 * ((affC35 k k₁ d ηs ξ₁ B (2 * Δ / b) (Δ / b) U
      + ‖(ζ₁ : ℂ) - I‖ * (affC35 k k₁ d ηs ξ₁ B (2 * Δ / b) (Δ / b) U / (7 / 2))) / (7 / 2))
    / (7 / 2) * (slopeMax k b kp ξ₁ ζ₁ β σ * Real.exp B)

theorem AffSol.rest_bound {k k₁ kp b ηs d ε γ M ξ₁ ζ₁ β σ B c : ℝ} {E : Set ℝ}
    {U U1 : ℝ → ℝ} {Lm : ℂ → ℂ} (h : AffSol k k₁ kp b ηs d ε E U U1)
    (S : SupKData k b kp ξ₁ ζ₁ β)
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hσβ : σ ≤ β)
    (hk₁ : 0 ≤ k₁) (hkk : k₁ ≤ k) (hηs : ηs ≤ -1)
    (hS : StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1))
    {gL gU hL hU Δ G : ℝ}
    (hg : ∀ s, s ≤ ηs → gL ≤ U (s + 1) - U s - d ∧ U (s + 1) - U s - d ≤ gU)
    (hw : ∀ s, ηs ≤ s → s ≤ ηs + 1 → hL ≤ U (s + 1) - U s - d ∧ U (s + 1) - U s - d ≤ hU)
    (h1 : k₁ * (gU - gL) ≤ Δ) (h2 : k₁ * gU - k * hL ≤ Δ) (h3 : k * hU - k₁ * gL ≤ Δ)
    (hG1 : gU ≤ G) (hG2 : -G ≤ gL) {η : ℝ} (hη : ηs + 1 ≤ η)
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
      ≤ restFree k k₁ gL gU G * Real.exp (-(7 / 2) * (η - ηs - 1))
        + restConv k k₁ kp b d ηs ξ₁ ζ₁ β σ B Δ U := by
  have hk := S.kd.hk
  have hb := S.kd.hb
  obtain ⟨i1, i2, i3, i4⟩ := h.rest_inputs hb hηs hk₁ hkk hg hw h1 h2 h3 hG1 hG2
  have hh : ∀ t, t ≤ η → ‖U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t‖ ≤ slopeMax k b kp ξ₁ ζ₁ β σ :=
    fun t _ => S.slope_uniform W hσβ t
  have key := aff_right_close35c S W hσβ hkk hηs hS i1 i2 i3 i4 hη hh hdec
  refine key.trans ?_
  have hΔ : 0 ≤ Δ := by
    have := hg ηs le_rfl
    nlinarith [this.1, this.2]
  have hC : 0 ≤ affC35 k k₁ d ηs ξ₁ B (2 * Δ / b) (Δ / b) U := by
    have hκ : 0 ≤ k - k₁ := by linarith
    unfold affC35
    positivity
  have hsm : 0 ≤ slopeMax k b kp ξ₁ ζ₁ β σ :=
    S.slopeBack_nonneg.trans (le_max_left _ _)
  have hn := W.norm_cN_ge
  have hnpos : 0 < ‖cN (LpS k b kp ξ₁ ζ₁ β)‖ := lt_of_lt_of_le (Real.exp_pos _) hn
  have hdiv : slopeMax k b kp ξ₁ ζ₁ β σ / ‖cN (LpS k b kp ξ₁ ζ₁ β)‖
      ≤ slopeMax k b kp ξ₁ ζ₁ β σ * Real.exp B := by
    rw [div_le_iff₀ hnpos]
    have h1' : 1 ≤ Real.exp B * ‖cN (LpS k b kp ξ₁ ζ₁ β)‖ := by
      have := mul_le_mul_of_nonneg_left hn (Real.exp_pos B).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    nlinarith
  have hpre : 0 ≤ 9 / 7 * ((affC35 k k₁ d ηs ξ₁ B (2 * Δ / b) (Δ / b) U
      + ‖(ζ₁ : ℂ) - I‖ * (affC35 k k₁ d ηs ξ₁ B (2 * Δ / b) (Δ / b) U / (7 / 2))) / (7 / 2))
      / (7 / 2) := by positivity
  unfold restFree restConv
  have := mul_le_mul_of_nonneg_left hdiv hpre
  rw [← mul_div_assoc] at this
  linarith

end LatticeFracture

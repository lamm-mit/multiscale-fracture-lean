/-
# A solution of the affine problem: multiple of the harmonic crack plus two explicit rests

`AffSol.stiff_split` and `WHData.UcG_tip` together: a solution with crossing bond `ηs ≤ -1`
is, for every `η`,

  `U = c · H + Re (cTip · UcF) + Re (free response of the deficit force)
       + Re ((i/cN) ∫₀^∞ tipS(s) · U1cF(η - s) ds)`.
-/
import LatticeFracture.WienerHopf.TipResponse
import LatticeFracture.WienerHopf.AffForceSize

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The constant of the class of the scaled deficit force on the line `Im ξ = -3`. -/
noncomputable def affC3 (k k₁ d ηs ξ₁ B E₁ E₂ : ℝ) (U : ℝ → ℝ) : ℝ :=
  ((k - k₁) * |U (ηs + 1) - U ηs - d| * Real.exp (-3)
      + (k - k₁) * |U (ηs + 1) - U ηs - d|
      + (k - k₁) * E₁ * (Real.exp (-3) / 3) + (k - k₁) * E₂ / 3)
    * Real.exp (3 * (ηs + 1)) * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (6 * k) / (2 * 0.216)

theorem AffSol.tip_split {k k₁ kp b ηs d ε ξ₁ ζ₁ σ B γ C c0 : ℝ} {E : Set ℝ}
    {U U1 : ℝ → ℝ} {Lp Lm : ℂ → ℂ}
    (h : AffSol k k₁ kp b ηs d ε E U U1)
    (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k)
    (hk : k₁ ≤ k) (hηs : ηs ≤ -1) (hγ : 0 < γ) (hσγ : σ ≤ γ)
    (ha : ∀ η, 0 ≤ η → |U η| ≤ C * Real.exp (-γ * η) ∧ |U1 η| ≤ C * Real.exp (-γ * η))
    (hw : ∀ η, η ≤ 0 → |U η - (ε * η + c0)| ≤ C * Real.exp (γ * η) ∧
      |U1 η - ε| ≤ C * Real.exp (γ * η)) :
    ∃ (c M : ℝ), StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U)
        (affG2' k k₁ U1) ∧
      ∀ η, U η = c * (UcF k b kp σ Lp η).re
        + (invT (fun ξ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ / hC k b ξ)
            (-(σ / 2 / 4)) η).re
        + (cTip k b ξ₁ ζ₁ Lp Lm (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))
            * UcF k b kp σ Lp η).re
        + (I / cN Lp * ∫ s in Ioi (0 : ℝ),
            tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
              * RMq (qU k b ξ₁) Lm ζ) (-3)) s * U1cF k b kp σ Lp (η - s)).re := by
  have hσ := W.hσ
  have hσh := W.hσh
  obtain ⟨M, hS⟩ := h.stepForce hk hηs hγ hw
  obtain ⟨c, hc⟩ := h.stiff_split_b W hk hηs hγ hσγ ha hw
  have hM := hS.M_nonneg
  have hFc := hS.fclass (s := σ / 2) (by linarith) (by linarith) (by linarith)
  have hF : ∀ ξ : ℂ, ξ.im ≤ 0 →
      DifferentiableAt ℂ (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U)) ξ :=
    fun ξ hξ => hS.sfF_differentiableAt (by linarith)
  have hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 →
      ‖ξ‖ * ‖sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ‖ ≤ M * (4 + 1 / γ) := by
    intro ξ _ h0
    refine (hS.sfF_lower_decay h0).trans ?_
    have hE : Real.exp (-ξ.im * (ηs + 1)) ≤ 1 := by
      have h1 := mul_nonneg (neg_nonneg.mpr h0) (by linarith : (0 : ℝ) ≤ -(ηs + 1))
      have h2 : -ξ.im * (ηs + 1) ≤ 0 := by nlinarith
      have := Real.exp_le_exp.mpr h2
      rwa [Real.exp_zero] at this
    have : 0 ≤ M * (4 + 1 / γ) := by positivity
    calc M * (4 + 1 / γ) * Real.exp (-ξ.im * (ηs + 1)) ≤ M * (4 + 1 / γ) * 1 :=
          mul_le_mul_of_nonneg_left hE this
      _ = M * (4 + 1 / γ) := mul_one _
  refine ⟨c, M, hS, fun η => ?_⟩
  rw [hc η, W.UcG_tip hb hb2 hFc hF hF2 η, Complex.add_re, Complex.add_re]
  ring

/-- **Size of the free response right of the window**: `η ≥ ηs + 1`. -/
theorem affFree_le {k k₁ d ηs γ M M₁ M₂ b σ : ℝ} {U U1 : ℝ → ℝ} (hk0 : 0 < k)
    (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) (hσ : 0 < σ) (hσh : σ ≤ 1 / 2)
    (hS : StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1))
    (hM1 : ∀ t, t ≤ ηs → |affG1 k k₁ U t| ≤ M₁)
    (hM2 : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |affG2 k k₁ d U t| ≤ M₂) {η : ℝ} (hη : ηs + 1 ≤ η) :
    ‖invT (fun ξ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ / hC k b ξ) (-(σ / 2 / 4)) η‖
      ≤ (M₂ / 3 + M₁ * (Real.exp (-3) / 3)) / (2.592 * k) * Real.exp (-3 * (η - ηs - 1)) := by
  rw [hS.FhC_shift hk0 hb (by linarith) (τ := σ / 2 / 4) (by linarith) (by linarith) hη]
  exact hS.FhC_line3_sharp hk0 hb hb2 hM1 hM2 η

/-- **Size of the convolution term**, for every `η`, in terms of the jump of the force, the
strain slopes and the largest slope `h` of the harmonic crack behind `η`. -/
theorem affConv_le {k k₁ kp d ηs γ M b ξ₁ ζ₁ σ B E₁ E₂ h : ℝ} {U U1 : ℝ → ℝ} {Lp Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k)
    (hk : k₁ ≤ k) (hηs : ηs ≤ -1)
    (hS : StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1))
    (hE1 : ∀ t, t ≤ ηs → |U1 (t + 1) - 2 * U1 t + U1 (t - 1)| ≤ E₁)
    (hE2 : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |U1 t - U1 (t - 1)| ≤ E₂) {η : ℝ}
    (hh : ∀ t, t ≤ η → ‖U1cF k b kp σ Lp t‖ ≤ h) :
    ‖I / cN Lp * ∫ s in Ioi (0 : ℝ),
        tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
          * RMq (qU k b ξ₁) Lm ζ) (-3)) s * U1cF k b kp σ Lp (η - s)‖
      ≤ 4 / 3 * ((affC3 k k₁ d ηs ξ₁ B E₁ E₂ U
          + ‖(ζ₁ : ℂ) - I‖ * (affC3 k k₁ d ηs ξ₁ B E₁ E₂ U / 3)) / 3) / 3 * h / ‖cN Lp‖ := by
  have hγ := hS.hγ
  have hM := hS.M_nonneg
  have hF : ∀ ξ : ℂ, ξ.im ≤ 0 →
      DifferentiableAt ℂ (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U)) ξ :=
    fun ξ hξ => hS.sfF_differentiableAt (by linarith)
  have hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 →
      ‖ξ‖ * ‖sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ‖ ≤ M * (4 + 1 / γ) := by
    intro ξ _ h0
    refine (hS.sfF_lower_decay h0).trans ?_
    have hE : Real.exp (-ξ.im * (ηs + 1)) ≤ 1 := by
      have h1 := mul_nonneg (neg_nonneg.mpr h0) (by linarith : (0 : ℝ) ≤ -(ηs + 1))
      have h2 : -ξ.im * (ηs + 1) ≤ 0 := by nlinarith
      have := Real.exp_le_exp.mpr h2
      rwa [Real.exp_zero] at this
    have : 0 ≤ M * (4 + 1 / γ) := by positivity
    calc M * (4 + 1 / γ) * Real.exp (-ξ.im * (ηs + 1)) ≤ M * (4 + 1 / γ) * 1 :=
          mul_le_mul_of_nonneg_left hE this
      _ = M * (4 + 1 / γ) := mul_one _
  have hTc := invT_continuous (W.scaled_lineBdd (Lm := Lm) hb hb2 hF hF2)
  have hTb : ExpBdd (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
      * RMq (qU k b ξ₁) Lm ζ) (-3)) (affC3 k k₁ d ηs ξ₁ B E₁ E₂ U) (-3) :=
    fun s _ => W.scaled_invT3' hb hb2 (affForce_line3 hk hS hE1 hE2) s
  obtain ⟨C, -, h2, -⟩ := W.lineBdd_Phi
  exact W.response_tip_le hTc hTb (by linarith [W.hσ, W.hσh]) h2 hh

end LatticeFracture

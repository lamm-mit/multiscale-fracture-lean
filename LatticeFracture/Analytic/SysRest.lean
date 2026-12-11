/-
# The bound system of a trial position: the rest relation

`AffSol.rest_bound` in the form of the `rest` field of `BoundSys`: the free part is
`cFree1 G + cFree2 (gU - gL)`, the convolution part `cConv1 |φ| + cConv2n / k · Δ`.
-/
import LatticeFracture.Analytic.SysFields

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Coefficient of the wake bound in the free part of the rest. -/
noncomputable def cFree1 (k k₁ : ℝ) : ℝ := (k - k₁) / (7 / 2) * 0.1718 / k

/-- Coefficient of the wake range in the free part of the rest. -/
noncomputable def cFree2 (k k₁ : ℝ) : ℝ :=
  (k - k₁) * (Real.exp (-(7 / 2)) / (7 / 2)) * 0.1718 / k

/-- Common factor of the convolution part of the rest. -/
noncomputable def convK (k b kp ηs ξ₁ ζ₁ β σ B : ℝ) : ℝ :=
  9 / 7 * ((1 + ‖(ζ₁ : ℂ) - I‖ / (7 / 2)) / (7 / 2)) / (7 / 2)
    * (slopeMax k b kp ξ₁ ζ₁ β σ * Real.exp B)
    * (Real.exp (7 / 2 * (ηs + 1)) * (1 + (1 + ξ₁ ^ 2) / (45 / 4)) * Real.exp B * 0.1718 / k)

/-- Coefficient of the crossing strain in the convolution part of the rest. -/
noncomputable def cConv1 (k k₁ b kp ηs ξ₁ ζ₁ β σ B : ℝ) : ℝ :=
  convK k b kp ηs ξ₁ ζ₁ β σ B * ((k - k₁) * (1 + Real.exp (-(7 / 2))))

/-- Coefficient (times `k`) of the force range in the convolution part of the rest. -/
noncomputable def cConv2n (k k₁ b kp ηs ξ₁ ζ₁ β σ B : ℝ) : ℝ :=
  convK k b kp ηs ξ₁ ζ₁ β σ B
    * ((k - k₁) * (2 * (Real.exp (-(7 / 2)) / (7 / 2)) + 1 / (7 / 2))) * k / b

theorem restFree_eq {k k₁ gL gU G : ℝ} :
    restFree k k₁ gL gU G = cFree1 k k₁ * G + cFree2 k k₁ * (gU - gL) := by
  unfold restFree cFree1 cFree2; ring

theorem restConv_eq {k k₁ kp b d ηs ξ₁ ζ₁ β σ B Δ : ℝ} {U : ℝ → ℝ} (hk : k ≠ 0)
    (hb : b ≠ 0) :
    restConv k k₁ kp b d ηs ξ₁ ζ₁ β σ B Δ U
      = cConv1 k k₁ b kp ηs ξ₁ ζ₁ β σ B * |U (ηs + 1) - U ηs - d|
        + cConv2n k k₁ b kp ηs ξ₁ ζ₁ β σ B / k * Δ := by
  unfold restConv affC35 cConv1 cConv2n convK
  field_simp
  ring

/-- Rest relation. -/
theorem AffSol.sys_rest {k k₁ kp b ηs d ε γ M ξ₁ ζ₁ β σ B c : ℝ} {E : Set ℝ}
    {U U1 : ℝ → ℝ} {Lm : ℂ → ℂ} (h : AffSol k k₁ kp b ηs d ε E U U1)
    (S : SupKData k b kp ξ₁ ζ₁ β)
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hσβ : σ ≤ β)
    (hk : 0 < k) (hb : b ≠ 0) (hk₁ : 0 ≤ k₁) (hkk : k₁ ≤ k) (hηs : ηs ≤ -1)
    (hS : StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1))
    (hdec : ∀ η, ηs + 1 ≤ η → U η = c * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re
        + (invT (fun ξ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ / hC k b ξ)
            (-(σ / 2 / 4)) η).re
        + (cTip k b ξ₁ ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))
            * UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re
        + (I / cN (LpS k b kp ξ₁ ζ₁ β) * ∫ s in Ioi (0 : ℝ),
            tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
              * RMq (qU k b ξ₁) Lm ζ) (-3)) s
              * U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (η - s)).re)
    {gL gU hL hU Δ G : ℝ} (hg1 : wkL U ηs d gL) (hg2 : wkU U ηs d gU)
    (hw1 : wnL U ηs d hL) (hw2 : wnU U ηs d hU)
    (h1 : k₁ * (gU - gL) ≤ Δ) (h2 : k₁ * gU - k * hL ≤ Δ) (h3 : k * hU - k₁ * gL ≤ Δ)
    (hG1 : gU ≤ G) (hG2 : -G ≤ gL) :
    restP U (fun η => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re)
      (c + (cTip k b ξ₁ ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm
          (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))).re) ηs
      (cFree1 k k₁ * G + cFree2 k k₁ * (gU - gL))
      (cConv1 k k₁ b kp ηs ξ₁ ζ₁ β σ B * |U (ηs + 1) - U ηs - d|
        + cConv2n k k₁ b kp ηs ξ₁ ζ₁ β σ B / k * Δ) := by
  have hgg : gL ≤ gU := (hg1 ηs le_rfl).trans (hg2 ηs le_rfl)
  rw [← restFree_eq, ← restConv_eq hk.ne' hb]
  refine ⟨?_, fun η hη => ?_⟩
  · unfold restFree
    have e1 : 0 ≤ (k - k₁) * G := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ (k - k₁) * (gU - gL) * (Real.exp (-(7 / 2)) / (7 / 2)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have : 0 ≤ (k - k₁) * G / (7 / 2) := by positivity
    positivity
  · exact h.rest_bound S W hσβ hk₁ hkk hηs hS (fun s hs => ⟨hg1 s hs, hg2 s hs⟩)
      (fun s hs1 hs2 => ⟨hw1 s hs1 hs2, hw2 s hs1 hs2⟩) h1 h2 h3 hG1 hG2 hη (hdec η hη)

end LatticeFracture

/-
# The forced harmonic tip solution: free response + harmonic crack + convolution

`WHData.response_tip` on the line of `UcG`, with the harmonic crack profile `UcF` and its
derivative `U1cF` of the same Wiener–Hopf data.
-/
import LatticeFracture.WienerHopf.TipConv
import LatticeFracture.WienerHopf.UcFMono

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The free response `F/hV` is line-bounded on the line of a low pair. -/
theorem LowPair.lineBdd_FhV {k b kp c σ ch Nf Cp Cn : ℝ} {F P Nw : ℂ → ℂ}
    (G : LowPair k b kp c σ ch F P Nw Nf Cp Cn) :
    LineBdd (fun ξ => F ξ / hV k b c ξ) (-(σ / 4)) (2 * Nf / ch) := by
  have hσ := G.hσ
  have hσh := G.hσh
  have hch := G.hch
  have hne : ∀ x : ℝ, hV k b c ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) ≠ 0 := by
    intro x
    have hlow := G.hV_low x
    have : 0 < ch * (1 + x ^ 2) := by positivity
    exact norm_pos_iff.mp (lt_of_lt_of_le this hlow)
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  refine ⟨G.F_line_continuous.div ((hV_differentiable k b c).continuous.comp hl) hne, fun x => ?_⟩
  obtain ⟨hm1, -, hm3⟩ := G.line_mem x
  have hlow := G.hV_low x
  set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
  have hhalf : 1 / 2 ≤ ‖ξ + I‖ := half_le_norm_add_I (by linarith)
  have hF := G.F_bdd ξ hm1
  have hF2 : ‖F ξ‖ ≤ 2 * Nf := by
    refine hF.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [G.hNf]
  have hx : 0 < 1 + x ^ 2 := by positivity
  rw [norm_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hlow) hx]
  calc ‖F ξ‖ * (1 + x ^ 2) ≤ 2 * Nf * (1 + x ^ 2) := by gcongr
    _ = 2 * Nf / ch * (ch * (1 + x ^ 2)) := by field_simp
    _ ≤ 2 * Nf / ch * ‖hV k b c ξ‖ :=
        mul_le_mul_of_nonneg_left hlow (div_nonneg (by linarith [G.hNf]) hch.le)

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

/-- **The forced harmonic tip solution** is the free response of the chain, plus a multiple
of the harmonic crack, plus a convolution with the slope of the harmonic crack. -/
theorem WHData.UcG_tip (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ}
    {Nf N : ℝ} (hFc : FClass F (σ / 2) Nf)
    (hF : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ F ξ)
    (hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ξ‖ * ‖F ξ‖ ≤ N) (η : ℝ) :
    UcG k b kp 0 (σ / 2) F (gqP (qU k b ξ₁) ζ₁ Lp Lm F) η
      = invT (fun ξ => F ξ / hC k b ξ) (-(σ / 2 / 4)) η
        + cTip k b ξ₁ ζ₁ Lp Lm F * UcF k b kp σ Lp η
        + I / cN Lp * ∫ s in Ioi (0 : ℝ),
            tipS ζ₁ (invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3)) s
              * U1cF k b kp σ Lp (η - s) := by
  have hσ := W.hσ
  have hσh := W.hσh
  obtain ⟨q0, Q⟩ := W.qwh
  have G := W.lowPair Q hFc
  have W2 := W.mono (σ' := σ / 2) (by linarith) (by linarith)
  obtain ⟨C, h1, h2, -⟩ := W2.lineBdd_Phi
  have hFL : LineBdd (fun ξ => F ξ / hC k b ξ) (-(σ / 2 / 4)) _ :=
    LineBdd.congr G.lineBdd_FhV (fun x => by beta_reduce; rw [hV_zero_hC])
  unfold UcG
  rw [W.response_tip hb hb2 hF hF2 (by linarith) h1 h2 hFL η,
    ← W.UcF_mono (σ' := σ / 2) (by linarith) (by linarith),
    ← W.U1cF_mono (σ' := σ / 2) (by linarith) (by linarith)]
  rfl

end

end LatticeFracture

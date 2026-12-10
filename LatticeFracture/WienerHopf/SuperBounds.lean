/-
# The forced supersonic solution: linearity and bounds

For a bounded force `f` with compact support the forced solution
`Y = GYc k₁ b kp 0 (k - k₁) s (supP …) f` of the supersonic tip problem is linear in `f`,
decays ahead of the tip, has a flat wake, and all its bond stretches are bounded, with
constants times `sup |f|`.
-/
import LatticeFracture.WienerHopf.SuperForced
import LatticeFracture.WienerHopf.GenForcedBounds

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem supA_congr (k₁ b : ℝ) (Lm : ℂ → ℂ) {F₁ F₂ : ℂ → ℂ} (h : ∀ x : ℝ, F₁ x = F₂ x) :
    supA k₁ b Lm F₁ = supA k₁ b Lm F₂ := by
  funext ξ
  unfold supA splitP
  rw [lamF_congr (ℓ₁ := fun ζ => F₁ ζ * RM k₁ b 0 Lm ζ) (ℓ₂ := fun ζ => F₂ ζ * RM k₁ b 0 Lm ζ)
    (fun x => by beta_reduce; rw [h x])]

theorem supP_congr (k₁ b ζ₁ : ℝ) (Lp Lm : ℂ → ℂ) {F₁ F₂ : ℂ → ℂ} (h : ∀ x : ℝ, F₁ x = F₂ x) :
    supP k₁ b ζ₁ Lp Lm F₁ = supP k₁ b ζ₁ Lp Lm F₂ := by
  funext ξ
  unfold supP supG
  rw [supA_congr k₁ b Lm h]

theorem supCp_lin (ζ₁ s Bt q0 N : ℝ) : supCp ζ₁ s Bt q0 N = supCp ζ₁ s Bt q0 1 * N := by
  unfold supCp supGC supK; ring

theorem supCn_lin (ζ₁ s Bt q0 N : ℝ) : supCn ζ₁ s Bt q0 N = supCn ζ₁ s Bt q0 1 * N := by
  unfold supCn supGC supK; ring

/-- Constant of the forcing of the remainder. -/
noncomputable def supNf (k k₁ b kp ζ₁ s Bt q0 : ℝ) : ℝ :=
  (1 + 8 * (k - k₁) * supCp ζ₁ s Bt q0 1) * fzC k₁ b kp 0 (k - k₁)

/-- Constant of the plus and minus functions of the remainder. -/
noncomputable def supCpn (k k₁ b kp ζ₁ s Bt q0 : ℝ) : ℝ :=
  max (supCp ζ₁ s Bt q0 1) (supCn ζ₁ s Bt q0 1) * fzC k₁ b kp 0 (k - k₁)

section

variable {k k₁ b kp ζ₁ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ} (W : SupWH k k₁ b kp ζ₁ s Bt q0 Lp Lm)
  (hK : k₁ ≤ k)
include W hK

omit hK in
theorem SupWH.hlin (F F₁ F₂ : ℂ → ℂ) (N₁ N₂ : ℝ) (h₁ : FClass F₁ s N₁) (h₂ : FClass F₂ s N₂)
    (hF : ∀ x : ℝ, F x = F₁ x - F₂ x) (ξ : ℂ) (hξ : -s < ξ.im) :
    supP k₁ b ζ₁ Lp Lm F ξ = supP k₁ b ζ₁ Lp Lm F₁ ξ - supP k₁ b ζ₁ Lp Lm F₂ ξ := by
  rw [supP_congr k₁ b ζ₁ Lp Lm (F₁ := F) (F₂ := fun ζ => F₁ ζ - F₂ ζ) hF]
  exact W.supP_sub h₁ h₂ hξ

/-- The pair of the remainder with constants proportional to `sup |f|`. -/
theorem SupWH.zpairS {f : ℝ → ℂ} {ℓ Mf : ℝ} (h : CForce f ℓ Mf) {S : Set ℝ} (hS : S.Finite)
    (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η) :
    ViscPair k₁ b kp 0 s (q0 * s ^ 2 / 16) (GZF k₁ b kp 0 (k - k₁) (supP k₁ b ζ₁ Lp Lm) f)
      (GZP k₁ b kp 0 (k - k₁) (supP k₁ b ζ₁ Lp Lm) f)
      (GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζ₁ Lm) f)
      (supNf k k₁ b kp ζ₁ s Bt q0 * (Mf * Real.exp ℓ))
      (supCpn k k₁ b kp ζ₁ s Bt q0 * (Mf * Real.exp ℓ))
      (supCpn k k₁ b kp ζ₁ s Bt q0 * (Mf * Real.exp ℓ)) := by
  have hM := h.nonneg
  have hE : 0 ≤ Mf * Real.exp ℓ := by positivity
  have hκ : 0 ≤ k - k₁ := sub_nonneg.mpr hK
  have hb := W.hb
  have hk₁ := W.hk₁
  have hkp := W.hkp
  have h0 : 0 ≤ fzC k₁ b kp 0 (k - k₁) := by unfold fzC; positivity
  have hX0 : 0 ≤ fzC k₁ b kp 0 (k - k₁) * (Mf * Real.exp ℓ) := mul_nonneg h0 hE
  refine ((W.tipSolver hK).zpair h hS hc).mono ?_ ?_ ?_
  · beta_reduce
    rw [supCp_lin]
    unfold supNf
    exact le_of_eq (by ring)
  · rw [supCp_lin]
    unfold supCpn
    have := mul_le_mul_of_nonneg_right
      (le_max_left (supCp ζ₁ s Bt q0 1) (supCn ζ₁ s Bt q0 1)) hX0
    linarith
  · rw [supCn_lin]
    unfold supCpn
    have := mul_le_mul_of_nonneg_right
      (le_max_right (supCp ζ₁ s Bt q0 1) (supCn ζ₁ s Bt q0 1)) hX0
    linarith

end

end LatticeFracture

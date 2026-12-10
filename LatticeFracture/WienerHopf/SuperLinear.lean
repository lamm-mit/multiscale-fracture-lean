/-
# The supersonic tip solver is linear in the forcing
-/
import LatticeFracture.WienerHopf.SuperPair

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem dslope_congr_near {f g : ℂ → ℂ} {c z : ℂ} (hfg : f =ᶠ[𝓝 c] g) (hz : f z = g z) :
    dslope f c z = dslope g c z := by
  by_cases h0 : z = c
  · rw [h0, dslope_same, dslope_same, hfg.deriv_eq]
  · rw [dslope_of_ne _ h0, dslope_of_ne _ h0, slope_def_field, slope_def_field, hz, hfg.eq_of_nhds]

theorem dslope_sub_fun {f g : ℂ → ℂ} {c : ℂ} (hf : DifferentiableAt ℂ f c)
    (hg : DifferentiableAt ℂ g c) (z : ℂ) :
    dslope (fun w => f w - g w) c z = dslope f c z - dslope g c z := by
  by_cases h0 : z = c
  · rw [h0, dslope_same, dslope_same, dslope_same]
    exact deriv_sub hf hg
  · rw [dslope_of_ne _ h0, dslope_of_ne _ h0, dslope_of_ne _ h0, slope_def_field, slope_def_field,
      slope_def_field]
    ring

section

variable {k k₁ b kp ζ₁ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ} (W : SupWH k k₁ b kp ζ₁ s Bt q0 Lp Lm)
include W

theorem SupWH.supA_sub {F₁ F₂ : ℂ → ℂ} {N₁ N₂ : ℝ} (h₁ : FClass F₁ s N₁) (h₂ : FClass F₂ s N₂)
    {ξ : ℂ} (h : -s < ξ.im) :
    supA k₁ b Lm (fun ζ => F₁ ζ - F₂ ζ) ξ = supA k₁ b Lm F₁ ξ - supA k₁ b Lm F₂ ξ := by
  have e : (fun ζ => (F₁ ζ - F₂ ζ) * RM k₁ b 0 Lm ζ)
      = fun ζ => F₁ ζ * RM k₁ b 0 Lm ζ - F₂ ζ * RM k₁ b 0 Lm ζ := by
    funext ζ; ring
  unfold supA
  rw [e, (W.stripBdd h₁).splitP_sub W.hs (W.stripBdd h₂) h]

theorem SupWH.supA_sub_near {F₁ F₂ : ℂ → ℂ} {N₁ N₂ : ℝ} (h₁ : FClass F₁ s N₁)
    (h₂ : FClass F₂ s N₂) {c : ℂ} (hc : -s < c.im) :
    supA k₁ b Lm (fun ζ => F₁ ζ - F₂ ζ)
      =ᶠ[𝓝 c] fun w => supA k₁ b Lm F₁ w - supA k₁ b Lm F₂ w := by
  filter_upwards [(isOpen_dom s).mem_nhds hc] with w hw
  exact W.supA_sub h₁ h₂ hw

theorem SupWH.supG_sub {F₁ F₂ : ℂ → ℂ} {N₁ N₂ : ℝ} (h₁ : FClass F₁ s N₁) (h₂ : FClass F₂ s N₂)
    {ξ : ℂ} (h : -s < ξ.im) :
    supG k₁ b ζ₁ Lm (fun ζ => F₁ ζ - F₂ ζ) ξ
      = supG k₁ b ζ₁ Lm F₁ ξ - supG k₁ b ζ₁ Lm F₂ ξ := by
  have hs := W.hs
  have hζ : -s < ((ζ₁ : ℝ) : ℂ).im := by simpa using hs
  unfold supG
  rw [dslope_congr_near (W.supA_sub_near h₁ h₂ hζ) (W.supA_sub h₁ h₂ h),
    dslope_sub_fun (W.supA_diff h₁ hζ) (W.supA_diff h₂ hζ), W.supA_sub h₁ h₂ h]
  ring

theorem SupWH.supG_sub_near {F₁ F₂ : ℂ → ℂ} {N₁ N₂ : ℝ} (h₁ : FClass F₁ s N₁)
    (h₂ : FClass F₂ s N₂) {c : ℂ} (hc : -s < c.im) :
    supG k₁ b ζ₁ Lm (fun ζ => F₁ ζ - F₂ ζ)
      =ᶠ[𝓝 c] fun w => supG k₁ b ζ₁ Lm F₁ w - supG k₁ b ζ₁ Lm F₂ w := by
  filter_upwards [(isOpen_dom s).mem_nhds hc] with w hw
  exact W.supG_sub h₁ h₂ hw

/-- The solver is linear (plus function). -/
theorem SupWH.supP_sub {F₁ F₂ : ℂ → ℂ} {N₁ N₂ : ℝ} (h₁ : FClass F₁ s N₁) (h₂ : FClass F₂ s N₂)
    {ξ : ℂ} (h : -s < ξ.im) :
    supP k₁ b ζ₁ Lp Lm (fun ζ => F₁ ζ - F₂ ζ) ξ
      = supP k₁ b ζ₁ Lp Lm F₁ ξ - supP k₁ b ζ₁ Lp Lm F₂ ξ := by
  have hs := W.hs
  have hζ : -s < (-((ζ₁ : ℝ) : ℂ)).im := by simpa using hs
  unfold supP
  rw [dslope_congr_near (W.supG_sub_near h₁ h₂ hζ) (W.supG_sub h₁ h₂ h),
    dslope_sub_fun (W.supG_diff h₁ hζ) (W.supG_diff h₂ hζ), sub_div]

/-- The solver is linear (minus function). -/
theorem SupWH.supN_sub {F₁ F₂ : ℂ → ℂ} {N₁ N₂ : ℝ} (h₁ : FClass F₁ s N₁) (h₂ : FClass F₂ s N₂)
    {ξ : ℂ} (h : ξ.im < s) :
    supN k₁ b ζ₁ Lm (fun ζ => F₁ ζ - F₂ ζ) ξ
      = supN k₁ b ζ₁ Lm F₁ ξ - supN k₁ b ζ₁ Lm F₂ ξ := by
  have hs := W.hs
  have hζ : -s < ((ζ₁ : ℝ) : ℂ).im := by simpa using hs
  have hζ' : -s < (-((ζ₁ : ℝ) : ℂ)).im := by simpa using hs
  have e : (fun ζ => (F₁ ζ - F₂ ζ) * RM k₁ b 0 Lm ζ)
      = fun ζ => F₁ ζ * RM k₁ b 0 Lm ζ - F₂ ζ * RM k₁ b 0 Lm ζ := by
    funext ζ; ring
  unfold supN
  rw [e, (W.stripBdd h₁).splitM_sub W.hs (W.stripBdd h₂) h, W.supA_sub h₁ h₂ hζ,
    W.supG_sub h₁ h₂ hζ']
  ring

end

end LatticeFracture

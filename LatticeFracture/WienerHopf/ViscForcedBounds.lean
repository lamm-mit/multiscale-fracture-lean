/-
# Bounds and linearity of the forced solution

For `κ ≤ 1` the forced solution `Y = W + Z` of `ViscForcedEq` obeys bounds that are linear in
`sup |f|` with constants that do not depend on `κ` or `f`: decay ahead, a flat wake, all bond
stretches.  `Y` is linear in `f`.
-/
import LatticeFracture.WienerHopf.ViscForcedEq

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem ViscPair.mono {k b kp c σ ch Nf Cp Cn : ℝ} {F P Nw : ℂ → ℂ}
    (G : ViscPair k b kp c σ ch F P Nw Nf Cp Cn) {Nf' Cp' Cn' : ℝ} (h1 : Nf ≤ Nf')
    (h2 : Cp ≤ Cp') (h3 : Cn ≤ Cn') : ViscPair k b kp c σ ch F P Nw Nf' Cp' Cn' where
  hk := G.hk
  hb := G.hb
  hkp := G.hkp
  hc := G.hc
  hσ := G.hσ
  hσh := G.hσh
  hch := G.hch
  hNf := G.hNf.trans h1
  hCp := G.hCp.trans h2
  hCn := G.hCn.trans h3
  hV_ne := G.hV_ne
  hV_low := G.hV_low
  F_diff := G.F_diff
  F_bdd := fun ξ h => (G.F_bdd ξ h).trans (div_le_div_of_nonneg_right h1 (norm_nonneg _))
  P_diff := G.P_diff
  P_bdd := fun ξ h => (G.P_bdd ξ h).trans (div_le_div_of_nonneg_right h2 (norm_nonneg _))
  N_diff := G.N_diff
  N_bdd := fun ξ h => (G.N_bdd ξ h).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  eq := G.eq

theorem phiC_smul (kp σ ch a p E : ℝ) : phiC kp σ ch (a * E) (p * E) = phiC kp σ ch a p * E := by
  unfold phiC; ring

theorem wakeC_smul (kp σ ch a p n E : ℝ) :
    wakeC kp σ ch (a * E) (p * E) (n * E) = wakeC kp σ ch a p n * E := by
  unfold wakeC; ring

theorem lamF_congr {ℓ₁ ℓ₂ : ℂ → ℂ} (h : ∀ x : ℝ, ℓ₁ x = ℓ₂ x) : lamF ℓ₁ = lamF ℓ₂ := by
  funext t
  unfold lamF
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce; rw [h x]

theorem solP_congr (k b c : ℝ) (Lp Lm : ℂ → ℂ) {F₁ F₂ : ℂ → ℂ} (h : ∀ x : ℝ, F₁ x = F₂ x) :
    solP k b c Lp Lm F₁ = solP k b c Lp Lm F₂ := by
  funext ξ
  unfold solP splitP
  rw [lamF_congr (ℓ₁ := fun ζ => F₁ ζ * RM k b c Lm ζ) (ℓ₂ := fun ζ => F₂ ζ * RM k b c Lm ζ)
    (fun x => by beta_reduce; rw [h x])]

theorem solN_congr (k b c : ℝ) (Lm : ℂ → ℂ) {F₁ F₂ : ℂ → ℂ} (h : ∀ x : ℝ, F₁ x = F₂ x) :
    solN k b c Lm F₁ = solN k b c Lm F₂ := by
  funext ξ
  unfold solN splitM
  rw [lamF_congr (ℓ₁ := fun ζ => F₁ ζ * RM k b c Lm ζ) (ℓ₂ := fun ζ => F₂ ζ * RM k b c Lm ζ)
    (fun x => by beta_reduce; rw [h x])]

/-- Constant of the forcing of the remainder (for `κ ≤ 1`). -/
noncomputable def nfC (k b kp c s Bt q0 : ℝ) : ℝ := (1 + 8 * solA s Bt q0) * fzC k b kp c 1

/-- Constant of the plus and minus functions of the remainder (for `κ ≤ 1`). -/
noncomputable def cpC (k b kp c s Bt q0 : ℝ) : ℝ := solA s Bt q0 * fzC k b kp c 1

/-- Decay constant of the forced solution. -/
noncomputable def yDC (b kp s ch nf cp : ℝ) : ℝ := 1 / b + phiC kp s ch nf cp / 2

/-- Wake constant of the forced solution. -/
noncomputable def yWC (b kp s ch nf cp : ℝ) : ℝ := 1 / b + wakeC kp s ch nf cp cp / 2

/-- Stretch constant of the forced solution. -/
noncomputable def ySC (b kp s ch nf cp : ℝ) : ℝ :=
  2 / b + (cp + wakeC kp s ch nf cp cp + 2 * phiC kp s ch nf cp)

section lin

variable {k b kp c κ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ} (M : MixWH k b kp c κ s Bt q0 Lp Lm)
  {f g : ℝ → ℂ} {ℓ Mf Mg : ℝ} (h : CForce f ℓ Mf) (hg : CForce g ℓ Mg) {S S' : Set ℝ}
  (hS : S.Finite) (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η) (hS' : S'.Finite)
  (hc' : ∀ η : ℝ, η ∉ S' → ContinuousAt g η)
include M h hg hS hc hS' hc'

theorem MixWH.ZP_sub {ξ : ℂ} (hξ : -s < ξ.im) :
    ZP k b kp c κ Lp Lm (fun t => f t - g t) ξ
      = ZP k b kp c κ Lp Lm f ξ - ZP k b kp c κ Lp Lm g ξ := by
  have hsh := M.hsh
  have hFf := h.FZ_class M.hk.le M.hb M.hkp.le M.hc.le M.hκ hS hc (s := s) (by linarith)
  have hFg := hg.FZ_class M.hk.le M.hb M.hkp.le M.hc.le M.hκ hS' hc' (s := s) (by linarith)
  unfold ZP
  rw [solP_congr k b c Lp Lm (F₁ := FZ k b kp c κ (fun t => f t - g t))
    (F₂ := fun ζ => FZ k b kp c κ f ζ - FZ k b kp c κ g ζ)
    (fun x => h.FZ_sub hg M.hb k kp c κ (by simp))]
  exact M.solP_sub hFf hFg hξ

theorem MixWH.ZF_sub {ξ : ℂ} (hξ : |ξ.im| < s) :
    ZF k b kp c κ Lp Lm (fun t => f t - g t) ξ
      = ZF k b kp c κ Lp Lm f ξ - ZF k b kp c κ Lp Lm g ξ := by
  have hsh := M.hsh
  unfold ZF
  rw [h.FZ_sub hg M.hb k kp c κ (by linarith), M.ZP_sub h hg hS hc hS' hc' (abs_lt.mp hξ).1]
  ring

theorem MixWH.Zc_sub (η : ℝ) :
    Zc k b kp c κ s Lp Lm (fun t => f t - g t) η
      = Zc k b kp c κ s Lp Lm f η - Zc k b kp c κ s Lp Lm g η ∧
    Z1c k b kp c κ s Lp Lm (fun t => f t - g t) η
      = Z1c k b kp c κ s Lp Lm f η - Z1c k b kp c κ s Lp Lm g η := by
  have hs := M.hs
  have Gf := M.zpair h hS hc
  have Gg := M.zpair hg hS' hc'
  have hl : ∀ x : ℝ, |((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).im| < s
      ∧ -s < ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).im := by
    intro x
    rw [line_im, abs_neg, abs_of_pos (by linarith)]
    constructor <;> linarith
  have e : ∀ x : ℝ, PhiG k b kp c (ZF k b kp c κ Lp Lm (fun t => f t - g t))
        (ZP k b kp c κ Lp Lm (fun t => f t - g t)) ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I)
      = PhiG k b kp c (fun ξ => ZF k b kp c κ Lp Lm f ξ - ZF k b kp c κ Lp Lm g ξ)
        (fun ξ => ZP k b kp c κ Lp Lm f ξ - ZP k b kp c κ Lp Lm g ξ)
        ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I) := by
    intro x
    unfold PhiG
    rw [M.ZF_sub h hg hS hc hS' hc' (hl x).1, M.ZP_sub h hg hS hc hS' hc' (hl x).2]
  constructor
  · unfold Zc
    rw [← Gf.UcG_sub Gg η]
    unfold UcG
    exact invT_congr e η
  · unfold Z1c
    rw [← Gf.U1cG_sub Gg η]
    unfold U1cG
    refine invT_congr (G₁ := fun ξ => -(I * ξ) * PhiG k b kp c
        (ZF k b kp c κ Lp Lm (fun t => f t - g t)) (ZP k b kp c κ Lp Lm (fun t => f t - g t)) ξ)
      (G₂ := fun ξ => -(I * ξ) * PhiG k b kp c
        (fun ξ => ZF k b kp c κ Lp Lm f ξ - ZF k b kp c κ Lp Lm g ξ)
        (fun ξ => ZP k b kp c κ Lp Lm f ξ - ZP k b kp c κ Lp Lm g ξ) ξ) (fun x => ?_) η
    beta_reduce
    rw [e x]

/-- The forced solution is linear in the forcing. -/
theorem MixWH.Yc_sub (η : ℝ) :
    Yc k b kp c κ s Lp Lm (fun t => f t - g t) η
      = Yc k b kp c κ s Lp Lm f η - Yc k b kp c κ s Lp Lm g η ∧
    Y1c k b kp c κ s Lp Lm (fun t => f t - g t) η
      = Y1c k b kp c κ s Lp Lm f η - Y1c k b kp c κ s Lp Lm g η := by
  obtain ⟨z1, z2⟩ := M.Zc_sub h hg hS hc hS' hc' η
  obtain ⟨w1, w2⟩ := h.Wk_sub' hg b η
  unfold Yc Y1c
  rw [z1, z2, w1, w2]
  constructor <;> ring

end lin

section bounds

variable {k b kp c κ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ} (M : MixWH k b kp c κ s Bt q0 Lp Lm)
  {f : ℝ → ℂ} {ℓ Mf : ℝ} (h : CForce f ℓ Mf) {S : Set ℝ} (hS : S.Finite)
  (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η) (hκ1 : κ ≤ 1)
include M h hS hc hκ1

theorem MixWH.solA_nonneg : 0 ≤ solA s Bt q0 := by
  have := M.hs; have := M.hq0
  unfold solA; positivity

/-- The pair of the remainder with constants free of `κ`. -/
theorem MixWH.zpair' :
    ViscPair k b kp c s (q0 * s ^ 2 / 16) (ZF k b kp c κ Lp Lm f) (ZP k b kp c κ Lp Lm f)
      (ZN k b kp c κ Lm f) (nfC k b kp c s Bt q0 * (Mf * Real.exp ℓ))
      (cpC k b kp c s Bt q0 * (Mf * Real.exp ℓ)) (cpC k b kp c s Bt q0 * (Mf * Real.exp ℓ)) := by
  have hA := M.solA_nonneg h hS hc hκ1
  have hM := h.nonneg
  have hE : 0 ≤ Mf * Real.exp ℓ := by positivity
  have hκ := M.hκ
  have hb := M.hb
  have hk := M.hk
  have hkp := M.hkp
  have hc0 := M.hc
  have h0 : 0 ≤ fzC k b kp c κ := by unfold fzC; positivity
  have h1 : fzC k b kp c κ ≤ fzC k b kp c 1 := by
    unfold fzC
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  have hX : fzC k b kp c κ * (Mf * Real.exp ℓ) ≤ fzC k b kp c 1 * (Mf * Real.exp ℓ) :=
    mul_le_mul_of_nonneg_right h1 hE
  have hX0 : 0 ≤ fzC k b kp c κ * (Mf * Real.exp ℓ) := mul_nonneg h0 hE
  have hAX : solA s Bt q0 * (fzC k b kp c κ * (Mf * Real.exp ℓ))
      ≤ solA s Bt q0 * (fzC k b kp c 1 * (Mf * Real.exp ℓ)) := mul_le_mul_of_nonneg_left hX hA
  have hAX0 : 0 ≤ solA s Bt q0 * (fzC k b kp c κ * (Mf * Real.exp ℓ)) := mul_nonneg hA hX0
  refine (M.zpair h hS hc).mono ?_ ?_ ?_
  · unfold nfC
    nlinarith [mul_le_mul_of_nonneg_right hκ1 hAX0, mul_nonneg hκ hAX0]
  · unfold cpC; linarith
  · unfold cpC; linarith

theorem MixWH.Y1c_continuous : Continuous (Y1c k b kp c κ s Lp Lm f) :=
  (h.Wk_continuous b).2.add (M.zpair h hS hc).U1cG_continuous

/-- Decay of the forced solution. -/
theorem MixWH.Yc_decay (η : ℝ) :
    ‖Yc k b kp c κ s Lp Lm f η‖
      ≤ yDC b kp s (q0 * s ^ 2 / 16) (nfC k b kp c s Bt q0) (cpC k b kp c s Bt q0)
        * (Mf * Real.exp ℓ) * Real.exp (-(s / 4) * η) ∧
    ‖Y1c k b kp c κ s Lp Lm f η‖
      ≤ yDC b kp s (q0 * s ^ 2 / 16) (nfC k b kp c s Bt q0) (cpC k b kp c s Bt q0)
        * (Mf * Real.exp ℓ) * Real.exp (-(s / 4) * η) := by
  have G := M.zpair' h hS hc hκ1
  have hs := M.hs
  have hsh := M.hsh
  have hb := M.hb
  have hM := h.nonneg
  obtain ⟨d1, d2⟩ := G.decay (k := k) (b := b) η
  rw [phiC_smul] at d1 d2
  obtain ⟨w1, w2⟩ := h.Wk_le hb η
  have he : Mf / b * Real.exp (ℓ - |η|)
      ≤ 1 / b * (Mf * Real.exp ℓ) * Real.exp (-(s / 4) * η) := by
    have e1 : Real.exp (ℓ - |η|) ≤ Real.exp ℓ * Real.exp (-(s / 4) * η) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [le_abs_self η, abs_nonneg η]
    calc Mf / b * Real.exp (ℓ - |η|) ≤ Mf / b * (Real.exp ℓ * Real.exp (-(s / 4) * η)) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = _ := by ring
  unfold Yc Y1c Zc Z1c yDC
  constructor
  · refine (norm_add_le _ _).trans ?_
    nlinarith
  · refine (norm_add_le _ _).trans ?_
    nlinarith

/-- The wake of the forced solution is flat. -/
theorem MixWH.Yc_wake (η : ℝ) (hη : η ≤ 0) :
    ‖Yc k b kp c κ s Lp Lm f η - (ZN k b kp c κ Lm f 0 * η + deriv (ZN k b kp c κ Lm f) 0 * I)‖
      ≤ yWC b kp s (q0 * s ^ 2 / 16) (nfC k b kp c s Bt q0) (cpC k b kp c s Bt q0)
        * (Mf * Real.exp ℓ) * Real.exp (s / 4 * η) ∧
    ‖Y1c k b kp c κ s Lp Lm f η - ZN k b kp c κ Lm f 0‖
      ≤ yWC b kp s (q0 * s ^ 2 / 16) (nfC k b kp c s Bt q0) (cpC k b kp c s Bt q0)
        * (Mf * Real.exp ℓ) * Real.exp (s / 4 * η) := by
  have G := M.zpair' h hS hc hκ1
  have hs := M.hs
  have hsh := M.hsh
  have hb := M.hb
  have hM := h.nonneg
  obtain ⟨d1, d2⟩ := G.wake M.hV_upper η hη
  rw [wakeC_smul] at d1 d2
  obtain ⟨w1, w2⟩ := h.Wk_le hb η
  have he : Mf / b * Real.exp (ℓ - |η|)
      ≤ 1 / b * (Mf * Real.exp ℓ) * Real.exp (s / 4 * η) := by
    have e1 : Real.exp (ℓ - |η|) ≤ Real.exp ℓ * Real.exp (s / 4 * η) := by
      rw [← Real.exp_add, abs_of_nonpos hη]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    calc Mf / b * Real.exp (ℓ - |η|) ≤ Mf / b * (Real.exp ℓ * Real.exp (s / 4 * η)) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = _ := by ring
  unfold Yc Y1c Zc Z1c yWC
  constructor
  · have e : Wk b f η + UcG k b kp c s (ZF k b kp c κ Lp Lm f) (ZP k b kp c κ Lp Lm f) η
        - (ZN k b kp c κ Lm f 0 * η + deriv (ZN k b kp c κ Lm f) 0 * I)
        = Wk b f η + (UcG k b kp c s (ZF k b kp c κ Lp Lm f) (ZP k b kp c κ Lp Lm f) η
          - (ZN k b kp c κ Lm f 0 * η + deriv (ZN k b kp c κ Lm f) 0 * I)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith
  · have e : W1k b f η + U1cG k b kp c s (ZF k b kp c κ Lp Lm f) (ZP k b kp c κ Lp Lm f) η
        - ZN k b kp c κ Lm f 0
        = W1k b f η + (U1cG k b kp c s (ZF k b kp c κ Lp Lm f) (ZP k b kp c κ Lp Lm f) η
          - ZN k b kp c κ Lm f 0) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith

/-- Every bond stretch of the forced solution. -/
theorem MixWH.Yc_stretch (x : ℝ) :
    ‖Yc k b kp c κ s Lp Lm f (x + 1) - Yc k b kp c κ s Lp Lm f x‖
      ≤ ySC b kp s (q0 * s ^ 2 / 16) (nfC k b kp c s Bt q0) (cpC k b kp c s Bt q0)
        * (Mf * Real.exp ℓ) := by
  have G := M.zpair' h hS hc hκ1
  have hb := M.hb
  have hM := h.nonneg
  have d := G.stretch_le M.hV_upper x
  rw [wakeC_smul, phiC_smul] at d
  have hw : ∀ t : ℝ, ‖Wk b f t‖ ≤ 1 / b * (Mf * Real.exp ℓ) := by
    intro t
    refine (h.Wk_le hb t).1.trans ?_
    have e1 : Real.exp (ℓ - |t|) ≤ Real.exp ℓ :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg t])
    calc Mf / b * Real.exp (ℓ - |t|) ≤ Mf / b * Real.exp ℓ :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = _ := by ring
  have w1 := hw (x + 1)
  have w2 := hw x
  unfold Yc Zc ySC
  have e : Wk b f (x + 1) + UcG k b kp c s (ZF k b kp c κ Lp Lm f) (ZP k b kp c κ Lp Lm f) (x + 1)
        - (Wk b f x + UcG k b kp c s (ZF k b kp c κ Lp Lm f) (ZP k b kp c κ Lp Lm f) x)
      = (Wk b f (x + 1) - Wk b f x)
        + (UcG k b kp c s (ZF k b kp c κ Lp Lm f) (ZP k b kp c κ Lp Lm f) (x + 1)
          - UcG k b kp c s (ZF k b kp c κ Lp Lm f) (ZP k b kp c κ Lp Lm f) x) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (Wk b f (x + 1)) (Wk b f x)
  refine (add_le_add (this.trans (add_le_add w1 w2)) d).trans (le_of_eq ?_)
  ring

end bounds

end LatticeFracture

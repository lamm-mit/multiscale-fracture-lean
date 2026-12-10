/-
# Bounds and linearity of the forced solution, for an abstract tip solver

The statements of `ViscForcedBounds` for a `TipSolver`: the forced solution is linear in the
force (given linearity of the solver), decays ahead of the tip, has a flat wake and bounded
bond stretches, all with constants times `sup |f|`.
-/
import LatticeFracture.WienerHopf.GenForcedEq
import LatticeFracture.WienerHopf.ViscForcedBounds

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

section lin

variable {k b kp c κ s ch : ℝ} {Sp Sn : (ℂ → ℂ) → ℂ → ℂ} {cF cP cN : ℝ → ℝ}
  (M : TipSolver k b kp c κ s ch Sp Sn cF cP cN)
  (hlin : ∀ (F F₁ F₂ : ℂ → ℂ) (N₁ N₂ : ℝ), FClass F₁ s N₁ → FClass F₂ s N₂ →
    (∀ x : ℝ, F x = F₁ x - F₂ x) → ∀ ξ : ℂ, -s < ξ.im → Sp F ξ = Sp F₁ ξ - Sp F₂ ξ)
  {f g : ℝ → ℂ} {ℓ Mf Mg : ℝ} (h : CForce f ℓ Mf) (hg : CForce g ℓ Mg) {S S' : Set ℝ}
  (hS : S.Finite) (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η) (hS' : S'.Finite)
  (hc' : ∀ η : ℝ, η ∉ S' → ContinuousAt g η)
include M hlin h hg hS hc hS' hc'

theorem TipSolver.ZP_sub {ξ : ℂ} (hξ : -s < ξ.im) :
    GZP k b kp c κ Sp (fun t => f t - g t) ξ
      = GZP k b kp c κ Sp f ξ - GZP k b kp c κ Sp g ξ := by
  have hsh := M.hsh
  have hFf := h.FZ_class M.hk.le M.hb M.hkp.le M.hc M.hκ hS hc (s := s) (by linarith)
  have hFg := hg.FZ_class M.hk.le M.hb M.hkp.le M.hc M.hκ hS' hc' (s := s) (by linarith)
  unfold GZP
  exact hlin _ _ _ _ _ hFf hFg (fun x => h.FZ_sub hg M.hb k kp c κ (by simp)) ξ hξ

theorem TipSolver.ZF_sub {ξ : ℂ} (hξ : |ξ.im| < s) :
    GZF k b kp c κ Sp (fun t => f t - g t) ξ
      = GZF k b kp c κ Sp f ξ - GZF k b kp c κ Sp g ξ := by
  have hsh := M.hsh
  unfold GZF
  rw [h.FZ_sub hg M.hb k kp c κ (by linarith), M.ZP_sub hlin h hg hS hc hS' hc' (abs_lt.mp hξ).1]
  ring

theorem TipSolver.Zc_sub (η : ℝ) :
    GZc k b kp c κ s Sp (fun t => f t - g t) η
      = GZc k b kp c κ s Sp f η - GZc k b kp c κ s Sp g η ∧
    GZ1c k b kp c κ s Sp (fun t => f t - g t) η
      = GZ1c k b kp c κ s Sp f η - GZ1c k b kp c κ s Sp g η := by
  have hs := M.hs
  have Gf := M.zpair h hS hc
  have Gg := M.zpair hg hS' hc'
  have hl : ∀ x : ℝ, |((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).im| < s
      ∧ -s < ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).im := by
    intro x
    rw [line_im, abs_neg, abs_of_pos (by linarith)]
    constructor <;> linarith
  have e : ∀ x : ℝ, PhiG k b kp c (GZF k b kp c κ Sp (fun t => f t - g t))
        (GZP k b kp c κ Sp (fun t => f t - g t)) ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I)
      = PhiG k b kp c (fun ξ => GZF k b kp c κ Sp f ξ - GZF k b kp c κ Sp g ξ)
        (fun ξ => GZP k b kp c κ Sp f ξ - GZP k b kp c κ Sp g ξ)
        ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I) := by
    intro x
    unfold PhiG
    rw [M.ZF_sub hlin h hg hS hc hS' hc' (hl x).1, M.ZP_sub hlin h hg hS hc hS' hc' (hl x).2]
  constructor
  · unfold GZc
    rw [← Gf.UcG_sub Gg η]
    unfold UcG
    exact invT_congr e η
  · unfold GZ1c
    rw [← Gf.U1cG_sub Gg η]
    unfold U1cG
    refine invT_congr (G₁ := fun ξ => -(I * ξ) * PhiG k b kp c
        (GZF k b kp c κ Sp (fun t => f t - g t)) (GZP k b kp c κ Sp (fun t => f t - g t)) ξ)
      (G₂ := fun ξ => -(I * ξ) * PhiG k b kp c
        (fun ξ => GZF k b kp c κ Sp f ξ - GZF k b kp c κ Sp g ξ)
        (fun ξ => GZP k b kp c κ Sp f ξ - GZP k b kp c κ Sp g ξ) ξ) (fun x => ?_) η
    beta_reduce
    rw [e x]

/-- The forced solution is linear in the forcing. -/
theorem TipSolver.Yc_sub (η : ℝ) :
    GYc k b kp c κ s Sp (fun t => f t - g t) η
      = GYc k b kp c κ s Sp f η - GYc k b kp c κ s Sp g η ∧
    GY1c k b kp c κ s Sp (fun t => f t - g t) η
      = GY1c k b kp c κ s Sp f η - GY1c k b kp c κ s Sp g η := by
  obtain ⟨z1, z2⟩ := M.Zc_sub hlin h hg hS hc hS' hc' η
  obtain ⟨w1, w2⟩ := h.Wk_sub' hg b η
  unfold GYc GY1c
  rw [z1, z2, w1, w2]
  constructor <;> ring

end lin

section bounds

variable {k b kp c κ s ch : ℝ} {Sp Sn : (ℂ → ℂ) → ℂ → ℂ} {cF cP cN : ℝ → ℝ}
  (M : TipSolver k b kp c κ s ch Sp Sn cF cP cN)
  {f : ℝ → ℂ} {ℓ Mf : ℝ} (h : CForce f ℓ Mf) {S : Set ℝ} (hS : S.Finite)
  (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η) {nf cp : ℝ}
  (hZ : ViscPair k b kp c s ch (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f)
    (GZN k b kp c κ Sn f) (nf * (Mf * Real.exp ℓ)) (cp * (Mf * Real.exp ℓ))
    (cp * (Mf * Real.exp ℓ)))
  (hup : ∀ x : ℝ, ch * (1 + x ^ 2) ≤ ‖hV k b c ((x : ℂ) + ((s / 4 : ℝ) : ℂ) * I)‖)
include M h hS hc hZ hup

omit hZ hup in
theorem TipSolver.Y1c_continuous : Continuous (GY1c k b kp c κ s Sp f) :=
  (h.Wk_continuous b).2.add (M.zpair h hS hc).U1cG_continuous

/-- Decay of the forced solution. -/
theorem TipSolver.Yc_decay (η : ℝ) :
    ‖GYc k b kp c κ s Sp f η‖
      ≤ yDC b kp s ch nf cp
        * (Mf * Real.exp ℓ) * Real.exp (-(s / 4) * η) ∧
    ‖GY1c k b kp c κ s Sp f η‖
      ≤ yDC b kp s ch nf cp
        * (Mf * Real.exp ℓ) * Real.exp (-(s / 4) * η) := by
  have G := hZ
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
  unfold GYc GY1c GZc GZ1c yDC
  constructor
  · refine (norm_add_le _ _).trans ?_
    nlinarith
  · refine (norm_add_le _ _).trans ?_
    nlinarith

/-- The wake of the forced solution is flat. -/
theorem TipSolver.Yc_wake (η : ℝ) (hη : η ≤ 0) :
    ‖GYc k b kp c κ s Sp f η - (GZN k b kp c κ Sn f 0 * η + deriv (GZN k b kp c κ Sn f) 0 * I)‖
      ≤ yWC b kp s ch nf cp
        * (Mf * Real.exp ℓ) * Real.exp (s / 4 * η) ∧
    ‖GY1c k b kp c κ s Sp f η - GZN k b kp c κ Sn f 0‖
      ≤ yWC b kp s ch nf cp
        * (Mf * Real.exp ℓ) * Real.exp (s / 4 * η) := by
  have G := hZ
  have hs := M.hs
  have hsh := M.hsh
  have hb := M.hb
  have hM := h.nonneg
  obtain ⟨d1, d2⟩ := G.wake hup η hη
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
  unfold GYc GY1c GZc GZ1c yWC
  constructor
  · have e : Wk b f η + UcG k b kp c s (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f) η
        - (GZN k b kp c κ Sn f 0 * η + deriv (GZN k b kp c κ Sn f) 0 * I)
        = Wk b f η + (UcG k b kp c s (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f) η
          - (GZN k b kp c κ Sn f 0 * η + deriv (GZN k b kp c κ Sn f) 0 * I)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith
  · have e : W1k b f η + U1cG k b kp c s (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f) η
        - GZN k b kp c κ Sn f 0
        = W1k b f η + (U1cG k b kp c s (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f) η
          - GZN k b kp c κ Sn f 0) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith

/-- Every bond stretch of the forced solution. -/
theorem TipSolver.Yc_stretch (x : ℝ) :
    ‖GYc k b kp c κ s Sp f (x + 1) - GYc k b kp c κ s Sp f x‖
      ≤ ySC b kp s ch nf cp
        * (Mf * Real.exp ℓ) := by
  have G := hZ
  have hb := M.hb
  have hM := h.nonneg
  have d := G.stretch_le hup x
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
  unfold GYc GZc ySC
  have e : Wk b f (x + 1) + UcG k b kp c s (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f) (x + 1)
        - (Wk b f x + UcG k b kp c s (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f) x)
      = (Wk b f (x + 1) - Wk b f x)
        + (UcG k b kp c s (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f) (x + 1)
          - UcG k b kp c s (GZF k b kp c κ Sp f) (GZP k b kp c κ Sp f) x) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (Wk b f (x + 1)) (Wk b f x)
  refine (add_le_add (this.trans (add_le_add w1 w2)) d).trans (le_of_eq ?_)
  ring

end bounds

end LatticeFracture

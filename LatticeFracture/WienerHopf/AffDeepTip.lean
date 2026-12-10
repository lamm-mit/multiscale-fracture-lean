/-
# The tip part of the force response with the deeper-line constants

`TipDeep` bounds the function `T = invT (F · RMq) (-3)` by `C e^{-7s/2}` with the piecewise
symbol bound on `Im ξ = -7/2`.  Here the two tail operations and the convolution with the
slope of the harmonic crack are redone in the class `e^{-7s/2}`, the size of the deficit
force of the affine problem is taken on the deeper line (`affForce_line35`, factor
`e^{7/2 (ηs + 1)}`), and `aff_right_close35c` states the closeness to the harmonic crack right
of the window with both rests on the deeper line.  At `w/c = 0.975` the convolution rest is
about `0.11 e^{7/2 (ηs + 1)}` per unit of force data instead of `0.39 e^{3 (ηs + 1)}`.
-/
import LatticeFracture.WienerHopf.TipDeep
import LatticeFracture.WienerHopf.AffDeep

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

section

variable {T : ℝ → ℂ} {C : ℝ} {ζ₁ : ℝ}

theorem tailJ35_expBdd (hT : Continuous T) (hb : ExpBdd T C (-(7 / 2))) {a : ℂ}
    (ha : a.im = 0) : ExpBdd (tailJ a T) (C / (7 / 2)) (-(7 / 2)) := by
  have := tailJ_expBdd hT hb (a := a) (by rw [ha]; norm_num)
  rwa [ha, show (0 : ℝ) - -(7 / 2) = 7 / 2 by norm_num] at this

theorem tipT2_expBdd35 (hT : Continuous T) (hb : ExpBdd T C (-(7 / 2))) :
    ExpBdd (tipT2 ζ₁ T) (C + ‖(ζ₁ : ℂ) - I‖ * (C / (7 / 2))) (-(7 / 2)) := by
  intro u hu
  have h1 := hb u hu
  have h2 := tailJ35_expBdd hT hb (a := (ζ₁ : ℂ)) (by simp) u hu
  unfold tipT2
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, add_mul, mul_assoc]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

theorem tipT_expBdd35 (hT : Continuous T) (hb : ExpBdd T C (-(7 / 2))) :
    ExpBdd (tipT ζ₁ T) ((C + ‖(ζ₁ : ℂ) - I‖ * (C / (7 / 2))) / (7 / 2)) (-(7 / 2)) :=
  tailJ35_expBdd (tipT2_continuous hT) (tipT2_expBdd35 hT hb) (by simp)

theorem tipS_expBdd35 (hT : Continuous T) (hb : ExpBdd T C (-(7 / 2))) :
    ExpBdd (tipS ζ₁ T) (9 / 7 * ((C + ‖(ζ₁ : ℂ) - I‖ * (C / (7 / 2))) / (7 / 2)))
      (-(7 / 2)) := by
  intro u hu
  have h1 := tipT_expBdd35 (ζ₁ := ζ₁) hT hb u hu
  have h2 := tailJ35_expBdd (tipT_continuous (ζ₁ := ζ₁) hT) (tipT_expBdd35 hT hb)
    (a := (0 : ℂ)) (by simp) u hu
  unfold tipS
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  linarith

end

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

/-- **Size of the convolution term in the class `e^{-7s/2}`.** -/
theorem WHData.response_tip_le35 {T : ℝ → ℂ} {C y C2 h : ℝ} (hT : Continuous T)
    (hTb : ExpBdd T C (-(7 / 2))) (hy : -(7 / 2) < y)
    (hΦ1 : LineBdd (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) y C2) {η : ℝ}
    (hh : ∀ t, t ≤ η → ‖invT (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) y t‖ ≤ h) :
    ‖I / cN Lp * ∫ s in Ioi (0 : ℝ),
        tipS ζ₁ T s * invT (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) y (η - s)‖
      ≤ 9 / 7 * ((C + ‖(ζ₁ : ℂ) - I‖ * (C / (7 / 2))) / (7 / 2)) / (7 / 2) * h / ‖cN Lp‖ := by
  have hSc := tipS_continuous (ζ₁ := ζ₁) hT
  have hSb := tipS_expBdd35 (ζ₁ := ζ₁) hT hTb
  have key := invT_lap_mul_le hSc hSb (by norm_num) hy hΦ1 hh
  rw [invT_lap_mul hSc hSb hy hΦ1] at key
  have hcN : 0 < ‖cN Lp‖ := norm_pos_iff.mpr W.cN_ne_zero
  rw [norm_mul, norm_div, Complex.norm_I, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hcN.le
  refine key.trans (le_of_eq ?_)
  rw [neg_neg]

end

/-- **The transform of the deficit force on the line `Im ξ = -7/2`.** -/
theorem affForce_line35 {k k₁ d ηs γ M E₁ E₂ : ℝ} {U U1 : ℝ → ℝ} (hk : k₁ ≤ k)
    (hS : StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1))
    (hE1 : ∀ t, t ≤ ηs → |U1 (t + 1) - 2 * U1 t + U1 (t - 1)| ≤ E₁)
    (hE2 : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |U1 t - U1 (t - 1)| ≤ E₂) (x : ℝ) :
    ‖(x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I‖
        * ‖sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I)‖
      ≤ ((k - k₁) * |U (ηs + 1) - U ηs - d| * Real.exp (-(7 / 2))
          + (k - k₁) * |U (ηs + 1) - U ηs - d|
          + (k - k₁) * E₁ * (Real.exp (-(7 / 2)) / (7 / 2)) + (k - k₁) * E₂ / (7 / 2))
        * Real.exp (7 / 2 * (ηs + 1)) := by
  have hκ : 0 ≤ k - k₁ := by linarith
  refine hS.sfF_line35_decay_sharp (le_of_eq ?_) (le_of_eq ?_) (fun t ht => ?_)
    (fun t h1 h2 => ?_) x
  · unfold affG1 affG2
    have : -((k - k₁) * (U (ηs + 1) - 2 * U ηs + U (ηs - 1))) - (k - k₁) * (U ηs - U (ηs - 1) - d)
        = -((k - k₁) * (U (ηs + 1) - U ηs - d)) := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hκ]
  · unfold affG2
    have : U (ηs + 1) - U (ηs + 1 - 1) - d = U (ηs + 1) - U ηs - d := by
      rw [add_sub_cancel_right]
    rw [this, abs_mul, abs_of_nonneg hκ]
  · unfold affG1
    rw [abs_neg, abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left (hE1 t ht) hκ
  · unfold affG2'
    rw [abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left (hE2 t h1 h2) hκ

/-- Class constant of the function `T` of the affine problem on the deeper line. -/
noncomputable def affC35 (k k₁ d ηs ξ₁ B E₁ E₂ : ℝ) (U : ℝ → ℝ) : ℝ :=
  ((k - k₁) * |U (ηs + 1) - U ηs - d| * Real.exp (-(7 / 2))
      + (k - k₁) * |U (ηs + 1) - U ηs - d|
      + (k - k₁) * E₁ * (Real.exp (-(7 / 2)) / (7 / 2)) + (k - k₁) * E₂ / (7 / 2))
    * Real.exp (7 / 2 * (ηs + 1)) * (1 + (1 + ξ₁ ^ 2) / (45 / 4)) * Real.exp B * 0.1718 / k

/-- **Size of the convolution term with the deeper-line constants.** -/
theorem affConv_le35 {k k₁ kp d ηs γ M b ξ₁ ζ₁ σ B E₁ E₂ h : ℝ} {U U1 : ℝ → ℝ}
    {Lp Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k)
    (hk : k₁ ≤ k) (hηs : ηs ≤ -1)
    (hS : StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1))
    (hE1 : ∀ t, t ≤ ηs → |U1 (t + 1) - 2 * U1 t + U1 (t - 1)| ≤ E₁)
    (hE2 : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |U1 t - U1 (t - 1)| ≤ E₂) {η : ℝ}
    (hh : ∀ t, t ≤ η → ‖U1cF k b kp σ Lp t‖ ≤ h) :
    ‖I / cN Lp * ∫ s in Ioi (0 : ℝ),
        tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
          * RMq (qU k b ξ₁) Lm ζ) (-3)) s * U1cF k b kp σ Lp (η - s)‖
      ≤ 9 / 7 * ((affC35 k k₁ d ηs ξ₁ B E₁ E₂ U
          + ‖(ζ₁ : ℂ) - I‖ * (affC35 k k₁ d ηs ξ₁ B E₁ E₂ U / (7 / 2))) / (7 / 2)) / (7 / 2)
        * h / ‖cN Lp‖ := by
  have hγ := hS.hγ
  have hM := hS.M_nonneg
  have hF : ∀ ξ : ℂ, ξ.im ≤ 0 →
      DifferentiableAt ℂ (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U)) ξ :=
    fun ξ hξ => hS.sfF_differentiableAt (by linarith)
  have hF0 : ∀ ξ : ℂ, ξ.im ≤ 0 →
      ‖ξ‖ * ‖sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ‖ ≤ M * (4 + 1 / γ) := by
    intro ξ h0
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
  have hTc := invT_continuous (W.scaled_lineBdd (Lm := Lm) hb hb2 hF (fun ξ _ h0 => hF0 ξ h0))
  have hTb : ExpBdd (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
      * RMq (qU k b ξ₁) Lm ζ) (-3)) (affC35 k k₁ d ηs ξ₁ B E₁ E₂ U) (-(7 / 2)) :=
    fun s hs => W.scaled_invT35 hb hb2 hF (fun ξ _ h3 => hF0 ξ (by linarith))
      (affForce_line35 hk hS hE1 hE2) hs
  obtain ⟨C, -, h2, -⟩ := W.lineBdd_Phi
  exact W.response_tip_le35 hTc hTb (by linarith [W.hσ, W.hσh]) h2 hh

/-- **Right of the window the solution is a multiple of the harmonic crack up to explicit
rests**, both taken on the line `Im ξ = -7/2`. -/
theorem aff_right_close35c {k k₁ kp d ηs γ M b ξ₁ ζ₁ β σ B E₁ E₂ M₁ M₂ h c : ℝ}
    {U U1 : ℝ → ℝ} {Lm : ℂ → ℂ} (S : SupKData k b kp ξ₁ ζ₁ β)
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
        + 9 / 7 * ((affC35 k k₁ d ηs ξ₁ B E₁ E₂ U
          + ‖(ζ₁ : ℂ) - I‖ * (affC35 k k₁ d ηs ξ₁ B E₁ E₂ U / (7 / 2))) / (7 / 2)) / (7 / 2)
            * h / ‖cN (LpS k b kp ξ₁ ζ₁ β)‖ := by
  have hfree := affFree_le35 (b := b) (σ := σ) S.kd.hk S.hb S.hb2 W.hσ W.hσh hS hM1 hM2 hη
  have hconv := affConv_le35 W S.hb S.hb2 hk hηs hS hE1 hE2 hh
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

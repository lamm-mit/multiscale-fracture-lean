/-
# The tip part of the force response as a convolution with the harmonic crack

`gqP F = cTip · Up + (i/cN) · lap(tipS) · (-(iξ) Up)`: the plus function of the forced problem
is a multiple of the plus function `Up` of the harmonic crack plus a Laplace multiplier
applied to its derivative.  Hence the response is

  `F/hC`-part + `cTip` · (harmonic crack) + `(i/cN) ∫₀^∞ tipS(s) · (harmonic crack)'(η - s) ds`,

and the last term is bounded, for every `η`, by `‖tipS‖₁ / ‖cN‖` times the largest slope of
the harmonic crack.
-/
import LatticeFracture.WienerHopf.TipRest
import LatticeFracture.WienerHopf.ConvRep
import LatticeFracture.WienerHopf.GqaSharp
import LatticeFracture.WienerHopf.UndLow

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The function whose transform is `((ξ + i) lap(tipT) - i lap(tipT)(0))/ξ`. -/
noncomputable def tipS (ζ₁ : ℝ) (T : ℝ → ℂ) (u : ℝ) : ℂ :=
  tipT ζ₁ T u + I * tailJ 0 (tipT ζ₁ T) u

section

variable {T : ℝ → ℂ} {C : ℝ} {ζ₁ : ℝ}

theorem tipS_continuous (hT : Continuous T) : Continuous (tipS ζ₁ T) :=
  (tipT_continuous hT).add (continuous_const.mul (tailJ_continuous (tipT_continuous hT) _))

theorem tipS_expBdd (hT : Continuous T) (hb : ExpBdd T C (-3)) :
    ExpBdd (tipS ζ₁ T) (4 / 3 * ((C + ‖(ζ₁ : ℂ) - I‖ * (C / 3)) / 3)) (-3) := by
  intro u hu
  have h1 := tipT_expBdd (ζ₁ := ζ₁) hT hb u hu
  have h2 := tailJ3_expBdd (tipT_continuous (ζ₁ := ζ₁) hT) (tipT_expBdd hT hb)
    (a := (0 : ℂ)) (by simp) u hu
  unfold tipS
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  linarith

theorem lap_tipS (hT : Continuous T) (hb : ExpBdd T C (-3)) {ξ : ℂ} (hξ : -3 < ξ.im) :
    ξ * lap (tipS ζ₁ T) ξ
      = (ξ + I) * lap (tipT ζ₁ T) ξ - I * lap (tipT ζ₁ T) 0 := by
  have hPc := tipT_continuous (ζ₁ := ζ₁) hT
  have hPb := tipT_expBdd (ζ₁ := ζ₁) hT hb
  unfold tipS
  rw [lap_add_const_mul hPc (tailJ_continuous hPc _) hPb (tailJ3_expBdd hPc hPb (by simp)) _ hξ,
    ← dslope_lap hPc hPb (a := (0 : ℂ)) (by simp) hξ]
  have := sub_smul_dslope (lap (tipT ζ₁ T)) 0 ξ
  rw [smul_eq_mul, sub_zero] at this
  linear_combination I * this

theorem lap_tipS_le (hT : Continuous T) (hb : ExpBdd T C (-3)) {ξ : ℂ} (hξ : -3 < ξ.im) :
    ‖lap (tipS ζ₁ T) ξ‖ ≤ 4 / 3 * ((C + ‖(ζ₁ : ℂ) - I‖ * (C / 3)) / 3) / (ξ.im + 3) := by
  have := lap_norm_le (tipS_expBdd (ζ₁ := ζ₁) hT hb) hξ
  simpa using this

/-- A Laplace transform of the class times a line-bounded function is line-bounded. -/
theorem LineBdd.lap_mul {G : ℂ → ℂ} {y CG Cs : ℝ} {S : ℝ → ℂ} (hS : Continuous S)
    (hSb : ExpBdd S Cs (-3)) (hy : -3 < y) (hG : LineBdd G y CG) :
    LineBdd (fun ξ => lap S ξ * G ξ) y (Cs / (y + 3) * CG) := by
  refine ⟨?_, fun x => ?_⟩
  · exact (line_continuous (F := lap S) (y := y)
      (fun ξ hξ => lap_differentiableAt hS hSb (by rw [hξ]; exact hy))).mul hG.cont
  · rw [norm_mul, mul_div_assoc]
    have h1 := lap_norm_le hSb (ξ := (x : ℂ) + y * I) (by simp; linarith)
    have e : ((x : ℂ) + y * I).im - -3 = y + 3 := by simp
    rw [e] at h1
    exact mul_le_mul h1 (hG.bdd x) (norm_nonneg _)
      (div_nonneg hSb.nonneg (by linarith))

end

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

/-- The multiple of the harmonic crack in the plus function of the forced problem. -/
noncomputable def cTip (k b ξ₁ ζ₁ : ℝ) (Lp Lm F : ℂ → ℂ) : ℂ :=
  -(gF k b ξ₁ Lm F (-I)) / (((ζ₁ : ℂ) ^ 2 + 1) * cN Lp)
    + I * lap (tipT ζ₁ (invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3))) 0 / cN Lp

/-- **The plus function of the forced problem**: multiple of `Up` plus a Laplace multiplier
on `-(iξ) Up`. -/
theorem WHData.gqP_tip (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ}
    {N : ℝ} (hF : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ F ξ)
    (hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ξ‖ * ‖F ξ‖ ≤ N) {ξ : ℂ} (hξ : -1 < ξ.im) :
    gqP (qU k b ξ₁) ζ₁ Lp Lm F ξ
      = cTip k b ξ₁ ζ₁ Lp Lm F * Up Lp ξ
        + I / cN Lp * (lap (tipS ζ₁ (invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3))) ξ
          * (-(I * ξ) * Up Lp ξ)) := by
  set T : ℝ → ℂ := invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3) with hTd
  have hTc : Continuous T := invT_continuous (W.scaled_lineBdd hb hb2 hF hF2)
  have hTb : ExpBdd T (N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (6 * k) / (2 * 0.216)) (-3) :=
    fun s _ => W.scaled_invT3 hb hb2 hF2 s
  have h3 : -3 < ξ.im := by linarith
  have key := lap_tipS (ζ₁ := ζ₁) hTc hTb h3
  have hne : ξ + I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hcN := W.cN_ne_zero
  have hE : cexp (Lp ξ) ≠ 0 := Complex.exp_ne_zero _
  have hUp : lap (tipT ζ₁ T) ξ / cexp (Lp ξ) = (ξ + I) * lap (tipT ζ₁ T) ξ / cN Lp * Up Lp ξ := by
    unfold Up
    field_simp
  rw [W.gqP_split hb hb2 hF hF2 hξ, dP_lap hTc hTb Lp h3, hUp]
  unfold cTip
  rw [← hTd]
  have hI : I / cN Lp * (lap (tipS ζ₁ T) ξ * (-(I * ξ) * Up Lp ξ))
      = (ξ * lap (tipS ζ₁ T) ξ) * Up Lp ξ / cN Lp := by
    field_simp
    linear_combination (-(lap (tipS ζ₁ T) ξ * ξ * Up Lp ξ)) * I_mul_I
  rw [hI, key]
  field_simp
  ring

/-- **The forced response as free response + multiple of the harmonic crack + convolution
with the slope of the harmonic crack**, on any line `Im ξ = y > -1` on which the three
transforms are line-bounded. -/
theorem WHData.response_tip (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ}
    {N : ℝ} (hF : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ F ξ)
    (hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ξ‖ * ‖F ξ‖ ≤ N) {y C1 C2 CF : ℝ} (hy : -1 < y)
    (hΦ : LineBdd (Phi k b kp Lp) y C1)
    (hΦ1 : LineBdd (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) y C2)
    (hFL : LineBdd (fun ξ => F ξ / hC k b ξ) y CF) (η : ℝ) :
    invT (PhiG k b kp 0 F (gqP (qU k b ξ₁) ζ₁ Lp Lm F)) y η
      = invT (fun ξ => F ξ / hC k b ξ) y η
        + cTip k b ξ₁ ζ₁ Lp Lm F * invT (Phi k b kp Lp) y η
        + I / cN Lp * ∫ s in Ioi (0 : ℝ),
            tipS ζ₁ (invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3)) s
              * invT (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) y (η - s) := by
  set T : ℝ → ℂ := invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3) with hTd
  have hTc : Continuous T := invT_continuous (W.scaled_lineBdd hb hb2 hF hF2)
  have hTb : ExpBdd T (N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (6 * k) / (2 * 0.216)) (-3) :=
    fun s _ => W.scaled_invT3 hb hb2 hF2 s
  have hSc := tipS_continuous (ζ₁ := ζ₁) hTc
  have hSb := tipS_expBdd (ζ₁ := ζ₁) hTc hTb
  have hpt : ∀ x : ℝ, PhiG k b kp 0 F (gqP (qU k b ξ₁) ζ₁ Lp Lm F) ((x : ℂ) + y * I)
      = (F ((x : ℂ) + y * I) / hC k b ((x : ℂ) + y * I)
          + cTip k b ξ₁ ζ₁ Lp Lm F * Phi k b kp Lp ((x : ℂ) + y * I))
        + I / cN Lp * (lap (tipS ζ₁ T) ((x : ℂ) + y * I)
          * (-(I * ((x : ℂ) + y * I)) * Phi k b kp Lp ((x : ℂ) + y * I))) := by
    intro x
    unfold PhiG Phi
    rw [hV_zero_hC, W.gqP_tip hb hb2 hF hF2 (by simpa using hy), ← hTd]
    ring
  have hL := LineBdd.lap_mul hSc hSb (by linarith : (-3 : ℝ) < y) hΦ1
  rw [invT_congr (G₂ := fun ξ => (F ξ / hC k b ξ + cTip k b ξ₁ ζ₁ Lp Lm F * Phi k b kp Lp ξ)
      + I / cN Lp * (lap (tipS ζ₁ T) ξ * (-(I * ξ) * Phi k b kp Lp ξ))) hpt,
    invT_add (hFL.add (hΦ.const_mul (cTip k b ξ₁ ζ₁ Lp Lm F))) (hL.const_mul (I / cN Lp)),
    invT_add hFL (hΦ.const_mul (cTip k b ξ₁ ζ₁ Lp Lm F)), invT_const_mul, invT_const_mul,
    invT_lap_mul hSc hSb (by linarith : (-3 : ℝ) < y) hΦ1]

/-- **Size of the convolution term**: at most `‖tipS‖₁/‖cN‖` times the largest slope of the
harmonic crack behind `η`. -/
theorem WHData.response_tip_le {T : ℝ → ℂ} {C y C2 h : ℝ} (hT : Continuous T)
    (hTb : ExpBdd T C (-3)) (hy : -3 < y)
    (hΦ1 : LineBdd (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) y C2) {η : ℝ}
    (hh : ∀ t, t ≤ η → ‖invT (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) y t‖ ≤ h) :
    ‖I / cN Lp * ∫ s in Ioi (0 : ℝ),
        tipS ζ₁ T s * invT (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) y (η - s)‖
      ≤ 4 / 3 * ((C + ‖(ζ₁ : ℂ) - I‖ * (C / 3)) / 3) / 3 * h / ‖cN Lp‖ := by
  have hSc := tipS_continuous (ζ₁ := ζ₁) hT
  have hSb := tipS_expBdd (ζ₁ := ζ₁) hT hTb
  have key := invT_lap_mul_le hSc hSb (by norm_num) hy hΦ1 hh
  rw [invT_lap_mul hSc hSb hy hΦ1] at key
  have hcN : 0 < ‖cN Lp‖ := norm_pos_iff.mpr W.cN_ne_zero
  rw [norm_mul, norm_div, Complex.norm_I, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hcN.le
  refine key.trans (le_of_eq ?_)
  norm_num

end

end LatticeFracture

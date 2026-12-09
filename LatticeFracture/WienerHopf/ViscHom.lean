/-
# Differences of forced pairs, and the homogeneous mixed solution

* The difference of two pairs is a pair (`ViscPair.sub_of_bounds`), and the profiles
  subtract (`ViscPair.UcG_sub`).  So the distance of two solutions is controlled by the
  generic decay and wake estimates applied to the difference.
* `ViscPair.stretch_le`: all bond stretches of a pair are bounded linearly in its data.
* The homogeneous solution of the mixed problem (`homP`, `homN`, `MixWH.hom_pair`), with
  tip value `1` when the plus factor vanishes at `+i∞` (`MixWH.hom_tip`).
-/
import LatticeFracture.WienerHopf.ViscSolver
import LatticeFracture.WienerHopf.ViscSign

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

section pairs

variable {k b kp c σ ch : ℝ} {F₁ P₁ N₁ F₂ P₂ N₂ : ℂ → ℂ} {Nf₁ Cp₁ Cn₁ Nf₂ Cp₂ Cn₂ : ℝ}

/-- The difference of two pairs is a pair; its bounds are supplied. -/
theorem ViscPair.sub_of_bounds (G₁ : ViscPair k b kp c σ ch F₁ P₁ N₁ Nf₁ Cp₁ Cn₁)
    (G₂ : ViscPair k b kp c σ ch F₂ P₂ N₂ Nf₂ Cp₂ Cn₂) {Nf Cp Cn : ℝ}
    (hF : ∀ ξ : ℂ, |ξ.im| < σ → ‖F₁ ξ - F₂ ξ‖ ≤ Nf / ‖ξ + I‖)
    (hP : ∀ ξ : ℂ, -σ < ξ.im → ‖P₁ ξ - P₂ ξ‖ ≤ Cp / ‖ξ + I‖)
    (hN : ∀ ξ : ℂ, ξ.im < σ → ‖N₁ ξ - N₂ ξ‖ ≤ Cn * (‖ξ‖ + 1)) :
    ViscPair k b kp c σ ch (fun ξ => F₁ ξ - F₂ ξ) (fun ξ => P₁ ξ - P₂ ξ)
      (fun ξ => N₁ ξ - N₂ ξ) Nf Cp Cn := by
  have hσ := G₁.hσ
  have hNf : 0 ≤ Nf := by
    have := (norm_nonneg _).trans (hF 0 (by simpa using hσ))
    simpa using this
  have hCp : 0 ≤ Cp := by
    have := (norm_nonneg _).trans (hP 0 (by simpa using hσ))
    simpa using this
  have hCn : 0 ≤ Cn := by
    have := (norm_nonneg _).trans (hN 0 (by simpa using hσ))
    simpa using this
  refine ⟨G₁.hk, G₁.hb, G₁.hkp, G₁.hc, hσ, G₁.hσh, G₁.hch, hNf, hCp, hCn, G₁.hV_ne, G₁.hV_low,
    fun ξ h => (G₁.F_diff ξ h).sub (G₂.F_diff ξ h), hF,
    fun ξ h => (G₁.P_diff ξ h).sub (G₂.P_diff ξ h), hP,
    fun ξ h => (G₁.N_diff ξ h).sub (G₂.N_diff ξ h), hN, fun ξ h => ?_⟩
  have e1 := G₁.eq ξ h
  have e2 := G₂.eq ξ h
  beta_reduce
  linear_combination e1 - e2

theorem ViscPair.UcG_sub (G₁ : ViscPair k b kp c σ ch F₁ P₁ N₁ Nf₁ Cp₁ Cn₁)
    (G₂ : ViscPair k b kp c σ ch F₂ P₂ N₂ Nf₂ Cp₂ Cn₂) (η : ℝ) :
    UcG k b kp c σ (fun ξ => F₁ ξ - F₂ ξ) (fun ξ => P₁ ξ - P₂ ξ) η
      = UcG k b kp c σ F₁ P₁ η - UcG k b kp c σ F₂ P₂ η := by
  obtain ⟨h1, -, -⟩ := G₁.lineBdd_Phi
  obtain ⟨h2, -, -⟩ := G₂.lineBdd_Phi
  have e : ∀ ξ : ℂ, PhiG k b kp c (fun ξ => F₁ ξ - F₂ ξ) (fun ξ => P₁ ξ - P₂ ξ) ξ
      = PhiG k b kp c F₁ P₁ ξ + (-1) * PhiG k b kp c F₂ P₂ ξ := by
    intro ξ; unfold PhiG; ring
  unfold UcG
  refine (invT_congr (G₂ := fun ξ => PhiG k b kp c F₁ P₁ ξ + (-1) * PhiG k b kp c F₂ P₂ ξ)
    (fun x => e _) η).trans ((invT_add h1 (h2.const_mul (-1)) η).trans ?_)
  rw [invT_const_mul]; ring

theorem ViscPair.U1cG_sub (G₁ : ViscPair k b kp c σ ch F₁ P₁ N₁ Nf₁ Cp₁ Cn₁)
    (G₂ : ViscPair k b kp c σ ch F₂ P₂ N₂ Nf₂ Cp₂ Cn₂) (η : ℝ) :
    U1cG k b kp c σ (fun ξ => F₁ ξ - F₂ ξ) (fun ξ => P₁ ξ - P₂ ξ) η
      = U1cG k b kp c σ F₁ P₁ η - U1cG k b kp c σ F₂ P₂ η := by
  obtain ⟨-, h1, -⟩ := G₁.lineBdd_Phi
  obtain ⟨-, h2, -⟩ := G₂.lineBdd_Phi
  have e : ∀ ξ : ℂ,
      -(I * ξ) * PhiG k b kp c (fun ξ => F₁ ξ - F₂ ξ) (fun ξ => P₁ ξ - P₂ ξ) ξ
      = -(I * ξ) * PhiG k b kp c F₁ P₁ ξ + (-1) * (-(I * ξ) * PhiG k b kp c F₂ P₂ ξ) := by
    intro ξ; unfold PhiG; ring
  unfold U1cG
  refine (invT_congr (G₂ := fun ξ => -(I * ξ) * PhiG k b kp c F₁ P₁ ξ
      + (-1) * (-(I * ξ) * PhiG k b kp c F₂ P₂ ξ))
    (fun x => e _) η).trans ((invT_add h1 (h2.const_mul (-1)) η).trans ?_)
  rw [invT_const_mul]; ring

end pairs

section onepair

variable {k b kp c σ ch Nf Cp Cn : ℝ} {F P Nw : ℂ → ℂ}
  (G : ViscPair k b kp c σ ch F P Nw Nf Cp Cn)
include G

theorem ViscPair.phiC_nonneg : 0 ≤ phiC kp σ ch Nf Cp := by
  have := (norm_nonneg _).trans (G.decay (k := k) (b := b) 0).1
  simp only [mul_zero, Real.exp_zero, mul_one] at this
  linarith

theorem ViscPair.window_le {ℓ x : ℝ} (hx : -ℓ ≤ x) :
    ‖UcG k b kp c σ F P x‖ ≤ phiC kp σ ch Nf Cp / 2 * Real.exp (σ / 4 * ℓ) ∧
    ‖U1cG k b kp c σ F P x‖ ≤ phiC kp σ ch Nf Cp / 2 * Real.exp (σ / 4 * ℓ) := by
  have hσ := G.hσ
  have h0 := G.phiC_nonneg
  have he : Real.exp (-(σ / 4) * x) ≤ Real.exp (σ / 4 * ℓ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  obtain ⟨h1, h2⟩ := G.decay (k := k) (b := b) x
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left he (by linarith)),
    h2.trans (mul_le_mul_of_nonneg_left he (by linarith))⟩

theorem ViscPair.ahead_le {x : ℝ} (hx : 0 ≤ x) :
    ‖UcG k b kp c σ F P x‖ ≤ phiC kp σ ch Nf Cp / 2 := by
  have := (G.window_le (ℓ := 0) (x := x) (by linarith)).1
  simpa using this

/-- Every bond stretch of a pair is bounded linearly in the data. -/
theorem ViscPair.stretch_le
    (hup : ∀ x : ℝ, ch * (1 + x ^ 2) ≤ ‖hV k b c ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I)‖) (x : ℝ) :
    ‖UcG k b kp c σ F P (x + 1) - UcG k b kp c σ F P x‖
      ≤ Cn + wakeC kp σ ch Nf Cp Cn + 2 * phiC kp σ ch Nf Cp := by
  have hσ := G.hσ
  have hσh := G.hσh
  have h0 := G.phiC_nonneg
  have hCn := G.hCn
  have hw0 : 0 ≤ wakeC kp σ ch Nf Cp Cn := by
    have := (norm_nonneg _).trans (G.wake hup 0 le_rfl).1
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    linarith
  rcases le_or_gt x (-1) with hx | hx
  · obtain ⟨w1, -⟩ := G.wake hup (x + 1) (by linarith)
    obtain ⟨w2, -⟩ := G.wake hup x (by linarith)
    have e1 : Real.exp (σ / 4 * (x + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have e2 : Real.exp (σ / 4 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have w1' := w1.trans (mul_le_of_le_one_right (by linarith) e1)
    have w2' := w2.trans (mul_le_of_le_one_right (by linarith) e2)
    have hNw := G.Nw_zero_le
    have e : UcG k b kp c σ F P (x + 1) - UcG k b kp c σ F P x
        = (UcG k b kp c σ F P (x + 1) - (Nw 0 * ((x + 1 : ℝ) : ℂ) + deriv Nw 0 * I))
          - (UcG k b kp c σ F P x - (Nw 0 * (x : ℂ) + deriv Nw 0 * I)) + Nw 0 := by
      push_cast; ring
    rw [e]
    have t1 := norm_add_le
      ((UcG k b kp c σ F P (x + 1) - (Nw 0 * ((x + 1 : ℝ) : ℂ) + deriv Nw 0 * I))
          - (UcG k b kp c σ F P x - (Nw 0 * (x : ℂ) + deriv Nw 0 * I))) (Nw 0)
    have t2 := norm_sub_le
      (UcG k b kp c σ F P (x + 1) - (Nw 0 * ((x + 1 : ℝ) : ℂ) + deriv Nw 0 * I))
      (UcG k b kp c σ F P x - (Nw 0 * (x : ℂ) + deriv Nw 0 * I))
    linarith
  · have a1 := G.ahead_le (x := x + 1) (by linarith)
    have a2 := (G.window_le (ℓ := 1) (x := x) (by linarith)).1
    have he : Real.exp (σ / 4 * 1) ≤ 2 := by
      have h1 : Real.exp (σ / 4 * 1) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      have h2 := Real.exp_one_lt_d9
      have h3 : Real.exp (σ / 4 * 1) ≤ Real.exp (1 / 8) := Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
        have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 8) (by norm_num) (by norm_num)
        linarith [this]
      linarith
    have a2' := a2.trans (mul_le_mul_of_nonneg_left he (by linarith))
    have := norm_sub_le (UcG k b kp c σ F P (x + 1)) (UcG k b kp c σ F P x)
    linarith

end onepair

/-- Plus function of the homogeneous solution. -/
noncomputable def homP (Lp : ℂ → ℂ) (ξ : ℂ) : ℂ := I / ((ξ + I) * cexp (Lp ξ))

/-- Minus function of the homogeneous solution. -/
noncomputable def homN (Lm : ℂ → ℂ) (ξ : ℂ) : ℂ := -(I * (ξ - I) * cexp (Lm ξ))

section hom

variable {k b kp c κ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ} (M : MixWH k b kp c κ s Bt q0 Lp Lm)
include M

theorem MixWH.homP_bdd {ξ : ℂ} (h : -s < ξ.im) : ‖homP Lp ξ‖ ≤ Real.exp Bt / ‖ξ + I‖ := by
  have hsh := M.hsh
  have hpI : 0 < ‖ξ + I‖ := norm_pos_iff.mpr (add_I_ne_zero' (by linarith))
  have hE : Real.exp (-Bt) ≤ ‖cexp (Lp ξ)‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg (M.Lp_bdd ξ h))).trans (norm_cexp_ge _)
  have hE0 : 0 < Real.exp (-Bt) := Real.exp_pos _
  have hEE : Real.exp Bt * Real.exp (-Bt) = 1 := by rw [← Real.exp_add]; simp
  unfold homP
  rw [norm_div, Complex.norm_I, norm_mul]
  calc 1 / (‖ξ + I‖ * ‖cexp (Lp ξ)‖) ≤ 1 / (‖ξ + I‖ * Real.exp (-Bt)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hE hpI.le)
    _ = Real.exp Bt / ‖ξ + I‖ := by
        field_simp
        rw [mul_comm]; exact hEE.symm

/-- **The homogeneous solution of the mixed problem as a pair.** -/
theorem MixWH.hom_pair :
    ViscPair k b kp c s (q0 * s ^ 2 / 16)
      (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * homP Lp ξ)) (homP Lp) (homN Lm)
      (8 * κ * Real.exp Bt) (Real.exp Bt) (Real.exp Bt) := by
  have hs := M.hs
  have hsh := M.hsh
  have hq0 := M.hq0
  have hκ := M.hκ
  have hPd : ∀ ξ : ℂ, -s < ξ.im → DifferentiableAt ℂ (homP Lp) ξ := by
    intro ξ h
    have hI : ξ + I ≠ 0 := add_I_ne_zero' (by linarith)
    have hd : DifferentiableAt ℂ (fun ξ : ℂ => (ξ + I) * cexp (Lp ξ)) ξ :=
      (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => ξ + I) ξ).mul (M.Lp_diff ξ h).cexp
    have e : homP Lp = fun ζ : ℂ => I * ((ζ + I) * cexp (Lp ζ))⁻¹ := by
      funext ζ; unfold homP; rw [div_eq_mul_inv]
    rw [e]
    exact (differentiableAt_const _).mul (hd.inv (mul_ne_zero hI (Complex.exp_ne_zero _)))
  refine ⟨M.hk, M.hb, M.hkp, M.hc, hs, by linarith, by positivity, by positivity, by positivity,
    by positivity, fun ξ h h0 => ?_, fun x => ?_, fun ξ h => ?_, fun ξ h => ?_,
    hPd, fun ξ h => M.homP_bdd h, fun ξ h => ?_, fun ξ h => ?_, fun ξ h => ?_⟩
  · rw [hV_eq]
    exact mul_ne_zero (pow_ne_zero 2 h0) (M.qV_ne h)
  · have him : ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).im = -(s / 4) := line_im x (-(s / 4))
    have hre : ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).re = x := line_re x (-(s / 4))
    have hin : |((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).im| < s := by
      rw [him, abs_neg, abs_of_pos (by linarith)]; linarith
    have hq := M.q_low _ hin
    set ξ : ℂ := (x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I with hξ
    have hn : ‖ξ‖ ^ 2 = x ^ 2 + (s / 4) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    rw [hV_eq, norm_mul, norm_pow, hn]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have h1 : s ^ 2 / 16 * (1 + x ^ 2) ≤ x ^ 2 + (s / 4) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hs2)]
    calc q0 * s ^ 2 / 16 * (1 + x ^ 2) = (s ^ 2 / 16 * (1 + x ^ 2)) * q0 := by ring
      _ ≤ (x ^ 2 + (s / 4) ^ 2) * ‖qV k b c ξ‖ := mul_le_mul h1 hq hq0.le (by positivity)
  · exact ((((differentiableAt_const _).mul ((differentiableAt_const _).mul
      ((differentiableAt_const _).sub Complex.differentiable_cos.differentiableAt))).mul
      (hPd ξ (abs_lt.mp h).1))).neg
  · have hm := norm_m_le (ξ := ξ) (by linarith [h.le])
    have hP := M.homP_bdd (abs_lt.mp h).1
    have hpI : 0 < ‖ξ + I‖ := norm_pos_iff.mpr (add_I_ne_zero' (by linarith [(abs_lt.mp h).1]))
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_of_nonneg hκ]
    calc κ * ‖2 * (1 - Complex.cos ξ)‖ * ‖homP Lp ξ‖
        ≤ κ * 8 * (Real.exp Bt / ‖ξ + I‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm hκ) hP (norm_nonneg _) (by positivity)
      _ = 8 * κ * Real.exp Bt / ‖ξ + I‖ := by ring
  · have hd : DifferentiableAt ℂ (fun ξ : ℂ => I * (ξ - I) * cexp (Lm ξ)) ξ :=
      (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => I * (ξ - I)) ξ).mul (M.Lm_diff ξ h).cexp
    unfold homN
    exact hd.neg
  · have hE : ‖cexp (Lm ξ)‖ ≤ Real.exp Bt :=
      (norm_cexp_le _).trans (Real.exp_le_exp.mpr (M.Lm_bdd ξ h))
    unfold homN
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_comm]
    exact mul_le_mul hE (norm_sub_I_le ξ) (norm_nonneg _) (Real.exp_pos _).le
  · obtain ⟨h1, h2⟩ := abs_lt.mp h
    have hpI : ξ + I ≠ 0 := add_I_ne_zero' (by linarith)
    have hfacI : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by
      have : (ξ + I) * (ξ - I) = ξ ^ 2 - I ^ 2 := by ring
      rw [this, I_sq]; ring
    have hfac := M.fac ξ h
    rw [hfacI] at hfac
    have hep := Complex.exp_ne_zero (Lp ξ)
    have key : (gV k b kp c ξ + κ * (2 * (1 - Complex.cos ξ))) * homP Lp ξ
        + qV k b c ξ * homN Lm ξ = 0 := by
      rw [hfac]
      unfold homP homN
      field_simp
      ring
    beta_reduce
    linear_combination key

/-- The tip value of the homogeneous solution is `1` when `L₊(i s) → 0`. -/
theorem MixWH.hom_tip (hlim : Tendsto (fun t : ℝ => Lp ((t : ℂ) * I)) atTop (𝓝 0)) :
    UcG k b kp c s (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * homP Lp ξ)) (homP Lp) 0 = 1 := by
  have ht := M.hom_pair.tip_tendsto
  have h1 : Tendsto (fun t : ℝ => ((t / (t + 1) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun t : ℝ => 1 - 1 / (t + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id))
    rw [sub_zero] at h2
    have h3 : Tendsto (fun t : ℝ => t / (t + 1)) atTop (𝓝 1) := by
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
      field_simp
      ring
    have h6 := (continuous_ofReal.tendsto (1 : ℝ)).comp h3
    rw [ofReal_one] at h6
    exact h6
  have h4 : Tendsto (fun t : ℝ => cexp (-(Lp ((t : ℂ) * I)))) atTop (𝓝 1) := by
    have h6 := (Complex.continuous_exp.tendsto (-(0 : ℂ))).comp hlim.neg
    rw [neg_zero, Complex.exp_zero] at h6
    exact h6
  have h5 := h1.mul h4
  rw [mul_one] at h5
  refine tendsto_nhds_unique ht (h5.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
  have hne : (t : ℂ) * I + I ≠ 0 := by
    have : (t : ℂ) * I + I = ((t + 1 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]
    exact mul_ne_zero (ofReal_ne_zero.mpr (by linarith)) I_ne_zero
  have ht1 : ((t + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hep := Complex.exp_ne_zero (Lp ((t : ℂ) * I))
  beta_reduce
  unfold homP
  rw [Complex.exp_neg]
  push_cast
  push_cast at ht1
  field_simp

end hom

end LatticeFracture

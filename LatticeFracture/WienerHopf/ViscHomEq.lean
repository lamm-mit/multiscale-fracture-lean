/-
# The homogeneous solution of the mixed chain

* equation of motion of the homogeneous solution `Hc` of the mixed chain (stiffness `k + κ`
  ahead of the tip in the second difference of the bonded part);
* the difference of the homogeneous solutions for `κ` and for `0` is a pair with bounds of
  order `κ`;
* at `κ = 0` the wake slope of the homogeneous solution is a negative real number.
-/
import LatticeFracture.WienerHopf.ViscForcedBounds

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The homogeneous solution of the mixed chain. -/
noncomputable def Hc (k b kp c κ s : ℝ) (Lp : ℂ → ℂ) : ℝ → ℂ :=
  UcG k b kp c s (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * homP Lp ξ)) (homP Lp)

/-- Its derivative. -/
noncomputable def H1c (k b kp c κ s : ℝ) (Lp : ℂ → ℂ) : ℝ → ℂ :=
  U1cG k b kp c s (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * homP Lp ξ)) (homP Lp)

section

variable {k b kp c σ ch Nf Cp Cn κ : ℝ} {P Nw : ℂ → ℂ}
  (G : ViscPair k b kp c σ ch (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * P ξ)) P Nw Nf Cp Cn)
include G

set_option maxHeartbeats 800000 in
/-- The forcing `-κ m P` in real space: `κ` times the second difference of the bonded part. -/
theorem ViscPair.LamG_m_hasDerivAt {η : ℝ} (h0 : η ≠ 0) (h1 : η + 1 ≠ 0) (h2 : η + -1 ≠ 0) :
    HasDerivAt (LamG σ (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * P ξ)))
      (κ * (2 * (if 0 < η then
            UcG k b kp c σ (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * P ξ)) P η else 0)
        - (if 0 < η + 1 then
            UcG k b kp c σ (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * P ξ)) P (η + 1) else 0)
        - (if 0 < η + -1 then
            UcG k b kp c σ (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * P ξ)) P (η + -1)
            else 0))) η := by
  have L4 := G.lineBdd_Up
  have e : ∀ x : ℝ, (fun ξ => (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * P ξ)) ξ / (I * ξ))
        (x + (-(σ / 4) : ℝ) * I)
      = (fun ξ => (-(κ : ℂ)) * ((2 * (1 - Complex.cos ξ)) * (P ξ / (I * ξ))))
        (x + (-(σ / 4) : ℝ) * I) := by
    intro x; beta_reduce; ring
  have hH : ∀ x : ℝ, invT (fun ξ => P ξ / (I * ξ)) (-(σ / 4)) x = V0G σ P - VcG σ P x := by
    intro x; rw [G.VcG_eq x]; ring
  have hfun : ∀ x : ℝ, LamG σ (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * P ξ)) x
      = (-(κ : ℂ)) * (2 * (V0G σ P - VcG σ P x) - (V0G σ P - VcG σ P (x + 1))
        - (V0G σ P - VcG σ P (x + -1))) := by
    intro x
    unfold LamG
    rw [invT_congr (G₁ := fun ξ => (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * P ξ)) ξ / (I * ξ))
      (G₂ := fun ξ => (-(κ : ℂ)) * ((2 * (1 - Complex.cos ξ)) * (P ξ / (I * ξ)))) e x,
      invT_const_mul, invT_m L4 x, hH, hH, hH]
  have dH : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun η => V0G σ P - VcG σ P η)
      (-(if 0 < x then
        UcG k b kp c σ (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * P ξ)) P x else 0)) x :=
    fun x hx => (G.VcG_hasDerivAt hx).const_sub _
  have hall := (hasDerivAt_m (dH η h0) (dH (η + 1) h1) (dH (η + -1) h2)).const_mul (-(κ : ℂ))
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun x => hfun x)).congr_deriv ?_
  ring

end

section

variable {k b kp c κ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ} (M : MixWH k b kp c κ s Bt q0 Lp Lm)
include M

theorem MixWH.Hc_hasDerivAt (η : ℝ) :
    HasDerivAt (Hc k b kp c κ s Lp) (H1c k b kp c κ s Lp η) η :=
  M.hom_pair.UcG_hasDerivAt η

theorem MixWH.H1c_continuous : Continuous (H1c k b kp c κ s Lp) := M.hom_pair.U1cG_continuous

/-- **Equation of motion of the homogeneous solution of the mixed chain.** -/
theorem MixWH.H1c_hasDerivAt {η : ℝ} (h0 : η ≠ 0) (h1 : η + 1 ≠ 0) (h2 : η + -1 ≠ 0) :
    HasDerivAt (H1c k b kp c κ s Lp)
      ((k * (Hc k b kp c κ s Lp (η + 1) - 2 * Hc k b kp c κ s Lp η + Hc k b kp c κ s Lp (η + -1))
        - c * (H1c k b kp c κ s Lp (η + 1) - 2 * H1c k b kp c κ s Lp η
            + H1c k b kp c κ s Lp (η + -1))
        - kp * (if 0 < η then Hc k b kp c κ s Lp η else 0)
        + κ * ((if 0 < η + 1 then Hc k b kp c κ s Lp (η + 1) else 0)
            - 2 * (if 0 < η then Hc k b kp c κ s Lp η else 0)
            + (if 0 < η + -1 then Hc k b kp c κ s Lp (η + -1) else 0))) / b) η := by
  have G := M.hom_pair
  have d := G.U1cG_hasDerivAt h0 (G.LamG_m_hasDerivAt h0 h1 h2)
  refine d.congr_deriv ?_
  unfold Hc H1c
  ring

/-- The homogeneous pair with constants free of `κ ≤ 1`. -/
theorem MixWH.hom_pair' (hκ1 : κ ≤ 1) :
    ViscPair k b kp c s (q0 * s ^ 2 / 16)
      (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * homP Lp ξ)) (homP Lp) (homN Lm)
      (8 * Real.exp Bt) (Real.exp Bt) (Real.exp Bt) := by
  refine M.hom_pair.mono ?_ le_rfl le_rfl
  have := Real.exp_pos Bt
  nlinarith

end

theorem homP_eq (L : ℂ → ℂ) (ξ : ℂ) : homP L ξ = I / (ξ + I) * cexp (-L ξ) := by
  unfold homP
  rw [Complex.exp_neg, ← div_eq_mul_inv, div_div]

/-- The homogeneous solutions for `κ` and for `0` differ by a pair of order `κ`. -/
theorem hom_close {k b kp c κ s Bt q0 A : ℝ} {Lp Lm Lp0 Lm0 : ℂ → ℂ}
    (M : MixWH k b kp c κ s Bt q0 Lp Lm) (M0 : MixWH k b kp c 0 s Bt q0 Lp0 Lm0)
    (hA : 0 ≤ A) (hAκ : A * κ ≤ 1)
    (hP : ∀ ξ : ℂ, -s < ξ.im → ‖Lp ξ - Lp0 ξ‖ ≤ A * κ)
    (hN : ∀ ξ : ℂ, ξ.im < s → ‖Lm ξ - Lm0 ξ‖ ≤ A * κ) :
    ViscPair k b kp c s (q0 * s ^ 2 / 16)
      (fun ξ => -(κ * (2 * (1 - Complex.cos ξ)) * homP Lp ξ)
        - -(((0 : ℝ) : ℂ) * (2 * (1 - Complex.cos ξ)) * homP Lp0 ξ))
      (fun ξ => homP Lp ξ - homP Lp0 ξ) (fun ξ => homN Lm ξ - homN Lm0 ξ)
      (8 * κ * Real.exp Bt) (2 * A * κ * Real.exp Bt) (2 * A * κ * Real.exp Bt) := by
  have hs := M.hs
  have hsh := M.hsh
  have hκ := M.hκ
  have hE := Real.exp_pos Bt
  refine M.hom_pair.sub_of_bounds M0.hom_pair (fun ξ hξ => ?_) (fun ξ hξ => ?_) (fun ξ hξ => ?_)
  · simp only [ofReal_zero, zero_mul, neg_zero, sub_zero]
    have hm := norm_m_le (ξ := ξ) (by linarith)
    have hp := M.homP_bdd (ξ := ξ) (abs_lt.mp hξ).1
    have hn : 0 < ‖ξ + I‖ := by
      have := half_le_norm_add_I (ξ := ξ) (by linarith [(abs_lt.mp hξ).1]); linarith
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_of_nonneg hκ]
    calc κ * ‖2 * (1 - Complex.cos ξ)‖ * ‖homP Lp ξ‖ ≤ κ * 8 * (Real.exp Bt / ‖ξ + I‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm hκ) hp (norm_nonneg _) (by positivity)
      _ = 8 * κ * Real.exp Bt / ‖ξ + I‖ := by ring
  · have hd := hP ξ hξ
    have h1 : ‖-(Lp ξ - Lp0 ξ)‖ ≤ 1 := by rw [norm_neg]; linarith
    have h2 := Complex.norm_exp_sub_one_le h1
    rw [norm_neg] at h2
    have h3 : ‖cexp (-Lp0 ξ)‖ ≤ Real.exp Bt :=
      (norm_cexp_le _).trans (Real.exp_le_exp.mpr (by rw [norm_neg]; exact M0.Lp_bdd ξ hξ))
    have e : homP Lp ξ - homP Lp0 ξ
        = I / (ξ + I) * (cexp (-Lp0 ξ) * (cexp (-(Lp ξ - Lp0 ξ)) - 1)) := by
      rw [homP_eq, homP_eq, mul_sub, ← Complex.exp_add, mul_one, ← mul_sub]
      congr 3; ring
    rw [e, norm_mul, norm_mul, norm_div, Complex.norm_I]
    calc 1 / ‖ξ + I‖ * (‖cexp (-Lp0 ξ)‖ * ‖cexp (-(Lp ξ - Lp0 ξ)) - 1‖)
        ≤ 1 / ‖ξ + I‖ * (Real.exp Bt * (2 * (A * κ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3 (by linarith) (norm_nonneg _) hE.le)
            (by positivity)
      _ = 2 * A * κ * Real.exp Bt / ‖ξ + I‖ := by ring
  · have hd := hN ξ hξ
    have h1 : ‖Lm ξ - Lm0 ξ‖ ≤ 1 := by linarith
    have h2 := Complex.norm_exp_sub_one_le h1
    have h3 : ‖cexp (Lm0 ξ)‖ ≤ Real.exp Bt :=
      (norm_cexp_le _).trans (Real.exp_le_exp.mpr (M0.Lm_bdd ξ hξ))
    have e : homN Lm ξ - homN Lm0 ξ
        = -(I * (ξ - I)) * (cexp (Lm0 ξ) * (cexp (Lm ξ - Lm0 ξ) - 1)) := by
      have ee : cexp (Lm0 ξ) * cexp (Lm ξ - Lm0 ξ) = cexp (Lm ξ) := by
        rw [← Complex.exp_add]; congr 1; ring
      unfold homN
      rw [← ee]; ring
    have h4 := norm_sub_I_le ξ
    rw [e, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, norm_mul]
    calc ‖ξ - I‖ * (‖cexp (Lm0 ξ)‖ * ‖cexp (Lm ξ - Lm0 ξ) - 1‖)
        ≤ (‖ξ‖ + 1) * (Real.exp Bt * (2 * (A * κ))) :=
          mul_le_mul h4 (mul_le_mul h3 (by linarith) (norm_nonneg _) hE.le)
            (by positivity) (by positivity)
      _ = 2 * A * κ * Real.exp Bt * (‖ξ‖ + 1) := by ring

/-- At `κ = 0` the wake slope of the homogeneous solution is a negative real number. -/
theorem MixWH.homN_zero_neg {k b kp c s Bt q0 : ℝ} {Lp0 Lm0 : ℂ → ℂ}
    (M0 : MixWH k b kp c 0 s Bt q0 Lp0 Lm0) (hbk : b < k) (him : (Lp0 0).im = 0) :
    ∃ εh : ℝ, 0 < εh ∧ homN Lm0 0 = -(εh : ℂ) := by
  have hs := M0.hs
  have hkp := M0.hkp
  have hf := M0.fac 0 (by simpa using hs)
  have hg : gV k b kp c 0 = kp := by unfold gV hV; simp
  rw [hg, qV_zero] at hf
  simp only [ofReal_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, mul_one] at hf
  have hL : Lp0 0 = (((Lp0 0).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hE : cexp (Lp0 0) = ((Real.exp (Lp0 0).re : ℝ) : ℂ) := by
    rw [hL, ← Complex.ofReal_exp]; simp
  have hkb : (0 : ℝ) < k - b := by linarith
  have hEp := Real.exp_pos (Lp0 0).re
  refine ⟨kp / ((k - b) * Real.exp (Lp0 0).re), by positivity, ?_⟩
  have hne : ((k : ℂ) - b) * ((Real.exp (Lp0 0).re : ℝ) : ℂ) ≠ 0 := by
    have : ((k : ℂ) - b) = ((k - b : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← ofReal_mul, ofReal_ne_zero]
    positivity
  have hm : cexp (Lm0 0) = (kp : ℂ) / (((k : ℂ) - b) * ((Real.exp (Lp0 0).re : ℝ) : ℂ)) := by
    rw [eq_div_iff hne, hf, hE]; ring
  unfold homN
  rw [hm]
  push_cast
  have : I * ((0 : ℂ) - I) = 1 := by rw [zero_sub, mul_neg, I_mul_I, neg_neg]
  rw [this, one_mul]

end LatticeFracture

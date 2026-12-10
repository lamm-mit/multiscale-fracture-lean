/-
# The forced harmonic tip solution as a pair below the real axis

The solution `gqP F`, `gqN F` of the solver for the harmonic chain (`q = qU`) gives a
`LowPair` of the chain without viscosity: the minus function `gqN (ξ² + 1)/(ξ² - ξ₁²)` has
the wave poles `±ξ₁` on the real axis and is used below it only.  Hence the pair theory of
`UndPair` applies: profile in physical space, equation of motion, decay ahead of the tip.
-/
import LatticeFracture.WienerHopf.UndData
import LatticeFracture.WienerHopf.UndPair
import LatticeFracture.WienerHopf.SuperPair

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem hV_zero_hC (k b : ℝ) (ξ : ℂ) : hV k b 0 ξ = hC k b ξ := by
  unfold hV hC; push_cast; ring

/-- Constant comparing `ξ² + 1` and `ξ² - ξ₁²` away from the real axis. -/
noncomputable def cR (s ξ₁ : ℝ) : ℝ := 16 * ((2 * ξ₁ + 2) ^ 2 + 1) / s ^ 2 + 2

theorem norm_sq_add_one_le {s ξ₁ : ℝ} (hs : 0 < s) (hξ₁ : 0 < ξ₁) {ξ : ℂ}
    (h : s / 4 ≤ |ξ.im|) : ‖ξ ^ 2 + 1‖ ≤ cR s ξ₁ * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ := by
  have hA : 0 ≤ 16 * ((2 * ξ₁ + 2) ^ 2 + 1) / s ^ 2 := by positivity
  have hn1 : ‖ξ ^ 2 + 1‖ ≤ ‖ξ‖ ^ 2 + 1 := by
    have := norm_add_le (ξ ^ 2) 1
    rwa [norm_pow, norm_one] at this
  by_cases hbig : 2 * ξ₁ + 2 ≤ ‖ξ‖
  · have hlow : ‖ξ‖ ^ 2 - ξ₁ ^ 2 ≤ ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ := by
      have := norm_sub_norm_le (ξ ^ 2) ((ξ₁ : ℂ) ^ 2)
      rwa [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    have h2 : ‖ξ‖ ^ 2 + 1 ≤ 2 * (‖ξ‖ ^ 2 - ξ₁ ^ 2) := by nlinarith
    have h0 : 0 ≤ ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ := norm_nonneg _
    unfold cR
    nlinarith [mul_nonneg hA h0]
  · have hsm : ‖ξ‖ ^ 2 ≤ (2 * ξ₁ + 2) ^ 2 := by
      have := not_le.mp hbig
      nlinarith [norm_nonneg ξ]
    have e : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 = (ξ - ξ₁) * (ξ + ξ₁) := by ring
    have i1 : s / 4 ≤ ‖ξ - (ξ₁ : ℂ)‖ := by
      have := Complex.abs_im_le_norm (ξ - (ξ₁ : ℂ))
      simp only [sub_im, ofReal_im, sub_zero] at this
      linarith
    have i2 : s / 4 ≤ ‖ξ + (ξ₁ : ℂ)‖ := by
      have := Complex.abs_im_le_norm (ξ + (ξ₁ : ℂ))
      simp only [add_im, ofReal_im, add_zero] at this
      linarith
    have hprod : (s / 4) * (s / 4) ≤ ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ := by
      rw [e, norm_mul]
      exact mul_le_mul i1 i2 (by positivity) (by linarith [norm_nonneg (ξ - (ξ₁ : ℂ))])
    have hkey : (2 * ξ₁ + 2) ^ 2 + 1
        ≤ 16 * ((2 * ξ₁ + 2) ^ 2 + 1) / s ^ 2 * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ := by
      have hc : (2 * ξ₁ + 2) ^ 2 + 1
          = 16 * ((2 * ξ₁ + 2) ^ 2 + 1) / s ^ 2 * ((s / 4) * (s / 4)) := by
        field_simp; ring
      exact hc.le.trans (mul_le_mul_of_nonneg_left hprod hA)
    have h0 : 0 ≤ ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ := norm_nonneg _
    unfold cR
    nlinarith

/-- Minus function of the harmonic chain below the real axis. -/
noncomputable def undN (k b ξ₁ ζ₁ : ℝ) (Lm F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  gqN (qU k b ξ₁) ζ₁ Lm F ξ * ((ξ ^ 2 + 1) / (ξ ^ 2 - (ξ₁ : ℂ) ^ 2))

theorem sq_sub_ne_of_im {ξ₁ : ℝ} {ξ : ℂ} (h : ξ.im ≠ 0) : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 ≠ 0 := by
  have e : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 = (ξ - ξ₁) * (ξ + ξ₁) := by ring
  rw [e]
  refine mul_ne_zero ?_ ?_ <;> intro h0 <;> have := congrArg Complex.im h0 <;> simp at this <;>
    exact h this

section

variable {k b kp ξ₁ ζ₁ σ B q0 : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
  (Q : QWH k b kp ζ₁ (σ / 2) B q0 (qU k b ξ₁) Lp Lm)
include W Q

set_option maxHeartbeats 800000 in
/-- **The forced harmonic tip solution is a pair below the real axis.** -/
theorem WHData.lowPair {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F (σ / 2) Nf) :
    LowPair k b kp 0 (σ / 2) (q0 * (σ / 2) ^ 2 / (16 * cR (σ / 2) ξ₁)) F
      (gqP (qU k b ξ₁) ζ₁ Lp Lm F) (undN k b ξ₁ ζ₁ Lm F) Nf
      (supCp ζ₁ (σ / 2) B q0 Nf) (supCn ζ₁ (σ / 2) B q0 Nf * cR (σ / 2) ξ₁) := by
  have hσ := W.hσ
  have hσh := W.hσh
  have hs : 0 < σ / 2 := by linarith
  have hq0 := Q.hq0
  have hζ := Q.hζ
  have hξ₁ := W.kd.hξ
  have hNf := hF.nonneg hs
  have hG := Q.supGC_nonneg hF
  have hK := Q.supK_nonneg hF
  have hCp : 0 ≤ supCp ζ₁ (σ / 2) B q0 Nf := by unfold supCp; positivity
  have hCn : 0 ≤ supCn ζ₁ (σ / 2) B q0 Nf := by unfold supCn; positivity
  have hcR : 0 < cR (σ / 2) ξ₁ := by unfold cR; positivity
  refine ⟨W.kd.hk, W.kd.hb, W.kd.hkp, le_rfl, hs, by linarith, by positivity, hNf, hCp,
    by positivity, fun ξ h h0 => ?_, fun x => ?_, hF.diff, hF.bdd,
    fun ξ h => Q.supP_diff hF h, fun ξ h => Q.supP_bdd hF h, fun ξ h => ?_, fun ξ h => ?_,
    fun ξ h h0 => ?_⟩
  · rw [hV_zero_hC, W.kd.hC_factor]
    have hξ0 : ξ ≠ 0 := by
      intro e; rw [e] at h0; simp at h0
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hξ0) (sq_sub_ne_of_im h0.ne))
      (W.fac ξ (by linarith)).1
  · have him : ((x : ℂ) + ((-(σ / 2 / 4) : ℝ) : ℂ) * I).im = -(σ / 2 / 4) :=
      line_im x (-(σ / 2 / 4))
    have hre : ((x : ℂ) + ((-(σ / 2 / 4) : ℝ) : ℂ) * I).re = x := line_re x (-(σ / 2 / 4))
    set ξ : ℂ := (x : ℂ) + ((-(σ / 2 / 4) : ℝ) : ℂ) * I with hξ
    have hin : |ξ.im| < σ / 2 := by
      rw [him, abs_neg, abs_of_pos (by linarith)]; linarith
    have hq := Q.q_low ξ hin
    have hr := norm_sq_add_one_le hs hξ₁ (ξ := ξ) (by
      rw [him, abs_neg, abs_of_pos (by linarith)])
    have hn : ‖ξ‖ ^ 2 = x ^ 2 + (σ / 2 / 4) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    have hs2 : (σ / 2) ^ 2 ≤ 1 := by nlinarith
    have h1 : (σ / 2) ^ 2 / 16 * (1 + x ^ 2) ≤ ‖ξ‖ ^ 2 := by
      rw [hn]; nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hs2)]
    -- q0 ≤ ‖H4‖ ‖ξ² + 1‖ ≤ cR ‖H4‖ ‖ξ² - ξ₁²‖
    have hH : q0 / cR (σ / 2) ξ₁ ≤ ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ * ‖H4 k b ξ₁ ξ‖ := by
      rw [div_le_iff₀ hcR]
      have : ‖qU k b ξ₁ ξ‖ = ‖H4 k b ξ₁ ξ‖ * ‖ξ ^ 2 + 1‖ := by unfold qU; rw [norm_mul]
      rw [this] at hq
      nlinarith [mul_le_mul_of_nonneg_left hr (norm_nonneg (H4 k b ξ₁ ξ))]
    rw [hV_zero_hC, W.kd.hC_factor, norm_mul, norm_mul, norm_pow, mul_assoc]
    have hH0 : 0 ≤ q0 / cR (σ / 2) ξ₁ := by positivity
    calc q0 * (σ / 2) ^ 2 / (16 * cR (σ / 2) ξ₁) * (1 + x ^ 2)
        = ((σ / 2) ^ 2 / 16 * (1 + x ^ 2)) * (q0 / cR (σ / 2) ξ₁) := by field_simp
      _ ≤ ‖ξ‖ ^ 2 * (‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ * ‖H4 k b ξ₁ ξ‖) :=
          mul_le_mul h1 hH hH0 (by positivity)
  · unfold undN
    have a1 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 + 1) ξ := by fun_prop
    have a2 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 - (ξ₁ : ℂ) ^ 2) ξ := by fun_prop
    exact (Q.supN_diff hF (by linarith)).mul (a1.div a2 (sq_sub_ne_of_im h.ne))
  · have hN := Q.supN_bdd hF (ξ := ξ) (by linarith)
    have hr := norm_sq_add_one_le hs hξ₁ (ξ := ξ) (by
      rw [abs_of_neg (by linarith)]; linarith)
    have hd : 0 < ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ :=
      norm_pos_iff.mpr (sq_sub_ne_of_im (by linarith : ξ.im < 0).ne)
    have hrat : ‖(ξ ^ 2 + 1) / (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)‖ ≤ cR (σ / 2) ξ₁ := by
      rw [norm_div, div_le_iff₀ hd]; exact hr
    unfold undN
    rw [norm_mul]
    calc ‖gqN (qU k b ξ₁) ζ₁ Lm F ξ‖ * ‖(ξ ^ 2 + 1) / (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)‖
        ≤ supCn ζ₁ (σ / 2) B q0 Nf * (‖ξ‖ + 1) * cR (σ / 2) ξ₁ :=
          mul_le_mul hN hrat (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have := Q.sol_eq hF h
    have hd := sq_sub_ne_of_im (ξ₁ := ξ₁) h0.ne
    have e1 : gV k b kp 0 ξ = gC k b kp ξ := by unfold gV gC; rw [hV_zero_hC]
    rw [e1, qV_zero_visc, W.kd.qF_factor]
    unfold undN
    have hq : qU k b ξ₁ ξ = H4 k b ξ₁ ξ * (ξ ^ 2 + 1) := rfl
    rw [hq] at this
    have hx : (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * ((ξ ^ 2 + 1) / (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) = ξ ^ 2 + 1 :=
      mul_div_cancel₀ _ hd
    linear_combination this + H4 k b ξ₁ ξ * gqN (qU k b ξ₁) ζ₁ Lm F ξ * hx

end

end LatticeFracture

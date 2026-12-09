/-
# Forced Wiener–Hopf problem of the viscous chain: a general plus/minus pair

A *pair* is a function `P` analytic and `O(1/ξ)` in an upper half plane and a function `Nw`
analytic in a lower half plane with

  `gV P + qV Nw = F`   on the strip,

where `F = O(1/ξ)` is the transform of a forcing.  Then `Φ = (F - k_p P)/hV = P + Nw/ξ²` is the
transform of a profile `U` (`UcG`) with

  `b U'' = k Δ₂U - c Δ₂U' - k_p U·[η > 0] - Λ'`,

`Λ = invT (F/(iξ))` (`LamG`; minus an antiderivative of the forcing).  All bounds are explicit and linear in the bounds
`Nf`, `Cp`, `Cn` of `F`, `P`, `Nw`.  The homogeneous crack of `ViscExistence` is the case
`F = 0`.  This file follows `ViscSolution` and `ViscSolutionEq`.
-/
import LatticeFracture.WienerHopf.ViscSolutionEq

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Transform of the whole profile of the forced problem. -/
noncomputable def PhiG (k b kp c : ℝ) (F P : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (F ξ - kp * P ξ) / hV k b c ξ

/-- Transform of the profile behind the tip. -/
noncomputable def QG (Nw : ℂ → ℂ) (ξ : ℂ) : ℂ := Nw ξ / ξ ^ 2

/-- The complex profile. -/
noncomputable def UcG (k b kp c σ : ℝ) (F P : ℂ → ℂ) : ℝ → ℂ :=
  invT (PhiG k b kp c F P) (-(σ / 4))

/-- Its derivative. -/
noncomputable def U1cG (k b kp c σ : ℝ) (F P : ℂ → ℂ) : ℝ → ℂ :=
  invT (fun ξ => -(I * ξ) * PhiG k b kp c F P ξ) (-(σ / 4))

/-- An antiderivative of the profile. -/
noncomputable def JcG (k b kp c σ : ℝ) (F P : ℂ → ℂ) : ℝ → ℂ :=
  invT (fun ξ => PhiG k b kp c F P ξ / (-(I * ξ))) (-(σ / 4))

/-- The integral of the profile over the bonded part `[0, η]`. -/
noncomputable def VcG (σ : ℝ) (P : ℂ → ℂ) (η : ℝ) : ℂ :=
  1 / (2 * Real.pi) * lineInt (fun ξ => P ξ * KerE η ξ) (-(σ / 4))

/-- The constant `(1/2π) ∫ P/(iξ)`. -/
noncomputable def V0G (σ : ℝ) (P : ℂ → ℂ) : ℂ :=
  1 / (2 * Real.pi) * ∫ x : ℝ, P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
    / (I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))

/-- Minus an antiderivative of the forcing `φ = invT F`. -/
noncomputable def LamG (σ : ℝ) (F : ℂ → ℂ) : ℝ → ℂ :=
  invT (fun ξ => F ξ / (I * ξ)) (-(σ / 4))

/-- A solution of the forced Wiener–Hopf problem on the transform side, with its bounds. -/
structure ViscPair (k b kp c σ ch : ℝ) (F P Nw : ℂ → ℂ) (Nf Cp Cn : ℝ) : Prop where
  hk : 0 < k
  hb : 0 < b
  hkp : 0 < kp
  hc : 0 < c
  hσ : 0 < σ
  hσh : σ ≤ 1 / 2
  hch : 0 < ch
  hNf : 0 ≤ Nf
  hCp : 0 ≤ Cp
  hCn : 0 ≤ Cn
  hV_ne : ∀ ξ : ℂ, |ξ.im| < σ → ξ ≠ 0 → hV k b c ξ ≠ 0
  hV_low : ∀ x : ℝ, ch * (1 + x ^ 2) ≤ ‖hV k b c ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)‖
  F_diff : ∀ ξ : ℂ, |ξ.im| < σ → DifferentiableAt ℂ F ξ
  F_bdd : ∀ ξ : ℂ, |ξ.im| < σ → ‖F ξ‖ ≤ Nf / ‖ξ + I‖
  P_diff : ∀ ξ : ℂ, -σ < ξ.im → DifferentiableAt ℂ P ξ
  P_bdd : ∀ ξ : ℂ, -σ < ξ.im → ‖P ξ‖ ≤ Cp / ‖ξ + I‖
  N_diff : ∀ ξ : ℂ, ξ.im < σ → DifferentiableAt ℂ Nw ξ
  N_bdd : ∀ ξ : ℂ, ξ.im < σ → ‖Nw ξ‖ ≤ Cn * (‖ξ‖ + 1)
  eq : ∀ ξ : ℂ, |ξ.im| < σ → gV k b kp c ξ * P ξ + qV k b c ξ * Nw ξ = F ξ

/-- The constant in the line bounds of `Φ`. -/
noncomputable def phiC (kp σ ch Nf Cp : ℝ) : ℝ := 5 * (Nf + kp * Cp) / ch * (1 + 4 / σ)

section

variable {k b kp c σ ch Nf Cp Cn : ℝ} {F P Nw : ℂ → ℂ}
  (G : ViscPair k b kp c σ ch F P Nw Nf Cp Cn)
include G

theorem ViscPair.Up_bdd {ξ : ℂ} (h : -(σ / 2) ≤ ξ.im) : ‖P ξ‖ ≤ Cp / ‖ξ + I‖ :=
  G.P_bdd ξ (by linarith [G.hσ])

theorem ViscPair.Up_differentiableAt {ξ : ℂ} (h : -σ < ξ.im) : DifferentiableAt ℂ P ξ :=
  G.P_diff ξ h

theorem ViscPair.hC_ne_zero {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ.im ≠ 0) : hV k b c ξ ≠ 0 :=
  G.hV_ne ξ h (ne_zero_of_im h0)

theorem ViscPair.Phi_differentiableAt {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ.im ≠ 0) :
    DifferentiableAt ℂ (PhiG k b kp c F P) ξ := by
  unfold PhiG
  exact ((G.F_diff ξ h).sub ((differentiableAt_const _).mul (G.P_diff ξ (abs_lt.mp h).1))).div
    (hV_differentiable k b c ξ) (G.hC_ne_zero h h0)

/-- **`Φ - P = Nw/ξ²`**, analytic in the lower half plane. -/
theorem ViscPair.Phi_sub_Up {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ.im ≠ 0) :
    PhiG k b kp c F P ξ - P ξ = QG Nw ξ := by
  have hξ0 : ξ ≠ 0 := ne_zero_of_im h0
  have h1 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ0
  have hC0 := G.hC_ne_zero h h0
  have he := G.eq ξ h
  have hq : qV k b c ξ ≠ 0 := by
    intro hq0
    rw [hV_eq, hq0, mul_zero] at hC0
    exact hC0 rfl
  unfold PhiG QG
  rw [div_sub' hC0, div_eq_div_iff hC0 h1, ← he]
  unfold gV
  rw [hV_eq]
  ring

theorem ViscPair.line_mem (x : ℝ) :
    |((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I).im| < σ ∧ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I).im ≠ 0 ∧
      -(σ / 2) ≤ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I).im := by
  have hσ := G.hσ
  rw [line_im]
  refine ⟨?_, by linarith, by linarith⟩
  rw [abs_neg, abs_of_pos (by linarith)]; linarith

theorem ViscPair.Phi_line_continuous :
    Continuous fun x : ℝ => PhiG k b kp c F P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨h1, h2, -⟩ := G.line_mem x
  have hc : ContinuousAt (PhiG k b kp c F P) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) :=
    (G.Phi_differentiableAt h1 h2).continuousAt
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  exact ContinuousAt.comp (g := PhiG k b kp c F P) hc hl.continuousAt

theorem ViscPair.Up_line_continuous :
    Continuous fun x : ℝ => P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc : ContinuousAt P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) :=
    (G.Up_differentiableAt (by rw [line_im]; linarith [G.hσ])).continuousAt
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  exact ContinuousAt.comp (g := P) hc hl.continuousAt

theorem ViscPair.F_line_continuous :
    Continuous fun x : ℝ => F ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc : ContinuousAt F ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) :=
    (G.F_diff _ (G.line_mem x).1).continuousAt
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  exact ContinuousAt.comp (g := F) hc hl.continuousAt

/-- Decay of `Φ` on the line, linear in the bounds of `F` and `P`. -/
theorem ViscPair.Phi_line_bound (x : ℝ) :
    ‖PhiG k b kp c F P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)‖
      * (1 + ‖(x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I‖) ≤ (5 * (Nf + kp * Cp) / ch) / (1 + x ^ 2) := by
  obtain ⟨hm1, hm2, hm3⟩ := G.line_mem x
  have hσ := G.hσ
  have hσh := G.hσh
  have hch := G.hch
  have hlow := G.hV_low x
  set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
  have hhalf : 1 / 2 ≤ ‖ξ + I‖ := half_le_norm_add_I (by linarith)
  have hnI : ‖ξ‖ ≤ ‖ξ + I‖ + 1 := by
    have := norm_sub_le (ξ + I) I
    rw [add_sub_cancel_right, Complex.norm_I] at this
    exact this
  have hnum : ‖F ξ - kp * P ξ‖ ≤ (Nf + kp * Cp) / ‖ξ + I‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg G.hkp.le, add_div, mul_div_assoc]
    exact add_le_add (G.F_bdd ξ hm1) (mul_le_mul_of_nonneg_left (G.P_bdd ξ (by linarith)) G.hkp.le)
  have hN : 0 ≤ Nf + kp * Cp := add_nonneg G.hNf (mul_nonneg G.hkp.le G.hCp)
  have hx : 0 < 1 + x ^ 2 := by positivity
  unfold PhiG
  rw [norm_div, div_mul_eq_mul_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hlow) hx]
  calc ‖F ξ - kp * P ξ‖ * (1 + ‖ξ‖) * (1 + x ^ 2)
      ≤ (Nf + kp * Cp) / ‖ξ + I‖ * (5 * ‖ξ + I‖) * (1 + x ^ 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hnum (by linarith) (by positivity)
          (by positivity)) hx.le
    _ = 5 * (Nf + kp * Cp) / ch * (ch * (1 + x ^ 2)) := by field_simp
    _ ≤ 5 * (Nf + kp * Cp) / ch * ‖hV k b c ξ‖ :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

theorem ViscPair.line_ne_zero (x : ℝ) : (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I ≠ 0 :=
  ne_zero_of_im (G.line_mem x).2.1

theorem ViscPair.line_norm_ge (x : ℝ) : σ / 4 ≤ ‖(x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
  rw [line_im, abs_neg, abs_of_pos (by linarith [G.hσ])] at this
  exact this

/-- The three decay statements for `Φ` on the line. -/
theorem ViscPair.lineBdd_Phi :
    LineBdd (PhiG k b kp c F P) (-(σ / 4)) (phiC kp σ ch Nf Cp) ∧
    LineBdd (fun ξ => -(I * ξ) * PhiG k b kp c F P ξ) (-(σ / 4)) (phiC kp σ ch Nf Cp) ∧
    LineBdd (fun ξ => PhiG k b kp c F P ξ / (-(I * ξ))) (-(σ / 4)) (phiC kp σ ch Nf Cp) := by
  obtain ⟨CΦ, hCΦdef⟩ : ∃ CΦ : ℝ, CΦ = 5 * (Nf + kp * Cp) / ch := ⟨_, rfl⟩
  have hCΦ := G.Phi_line_bound
  rw [← hCΦdef] at hCΦ
  have hσ := G.hσ
  unfold phiC
  rw [← hCΦdef]
  have hC0 : 0 ≤ CΦ := by
    have := hCΦ 0
    have h2 : 0 ≤ ‖PhiG k b kp c F P (((0 : ℝ) : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)‖
        * (1 + ‖((0 : ℝ) : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I‖) := by positivity
    have h3 := h2.trans this
    simpa using h3
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  refine ⟨⟨G.Phi_line_continuous, fun x => ?_⟩,
    ⟨(continuous_const.mul hl).neg.mul G.Phi_line_continuous, fun x => ?_⟩,
    ⟨G.Phi_line_continuous.div (continuous_const.mul hl).neg fun x => ?_, fun x => ?_⟩⟩
  all_goals
    have hq := hCΦ x
    have hn := G.line_norm_ge x
    set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
    have hP : 0 ≤ ‖PhiG k b kp c F P ξ‖ := norm_nonneg _
    have hmono : CΦ / (1 + x ^ 2) ≤ CΦ * (1 + 4 / σ) / (1 + x ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ CΦ * (4 / σ) := by positivity
      linarith
  · refine le_trans ?_ (hq.trans hmono)
    nlinarith [norm_nonneg ξ]
  · rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
    refine le_trans ?_ (hq.trans hmono)
    nlinarith [norm_nonneg ξ]
  · exact neg_ne_zero.mpr (mul_ne_zero I_ne_zero (G.line_ne_zero x))
  · rw [norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul]
    have hn0 : 0 < ‖ξ‖ := by linarith
    rw [div_le_iff₀ hn0]
    have h1 : ‖PhiG k b kp c F P ξ‖ ≤ CΦ / (1 + x ^ 2) := by
      refine le_trans ?_ hq
      nlinarith [norm_nonneg ξ]
    have h2 : 1 ≤ (1 + 4 / σ) * ‖ξ‖ := by
      have : 4 / σ * (σ / 4) = 1 := by field_simp
      have h3 : 0 < 4 / σ := by positivity
      nlinarith
    have h4 : 0 ≤ CΦ / (1 + x ^ 2) := by positivity
    calc ‖PhiG k b kp c F P ξ‖ ≤ CΦ / (1 + x ^ 2) := h1
      _ ≤ CΦ / (1 + x ^ 2) * ((1 + 4 / σ) * ‖ξ‖) := le_mul_of_one_le_right h4 h2
      _ = CΦ * (1 + 4 / σ) / (1 + x ^ 2) * ‖ξ‖ := by ring

/-- Decay of `U⁺(ξ)/(iξ)` on the line. -/
theorem ViscPair.lineBdd_Up : LineBdd (fun ξ => P ξ / (I * ξ)) (-(σ / 4))
    (16 * Cp / σ) := by
  have hσ := G.hσ
  have hσh := G.hσh
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  refine ⟨G.Up_line_continuous.div (continuous_const.mul hl) fun x =>
    mul_ne_zero I_ne_zero (G.line_ne_zero x), fun x => ?_⟩
  have hn := G.line_norm_ge x
  obtain ⟨-, -, hm3⟩ := G.line_mem x
  have hUp := G.Up_bdd hm3
  set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
  set Cu : ℝ := Cp with hCu
  have hCu0 : 0 ≤ Cu := G.hCp
  have hhalf : 1 / 2 ≤ ‖ξ + I‖ := half_le_norm_add_I (by rw [hξ, line_im]; linarith)
  have hxI : |x| ≤ ‖ξ + I‖ := by
    have := abs_re_le_norm_add_I ξ
    rwa [hξ, line_re] at this
  have hxn : |x| ≤ ‖ξ‖ := by
    have := Complex.abs_re_le_norm ξ
    rwa [hξ, line_re] at this
  have hn0 : 0 < ‖ξ‖ := by linarith
  have hprod : σ / 16 * (1 + x ^ 2) ≤ ‖ξ + I‖ * ‖ξ‖ := by
    rcases le_total |x| 1 with h1 | h1
    · have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      have : 1 / 2 * (σ / 4) ≤ ‖ξ + I‖ * ‖ξ‖ :=
        mul_le_mul hhalf hn (by positivity) (by positivity)
      nlinarith
    · have hx2 : x ^ 2 ≤ ‖ξ + I‖ * ‖ξ‖ := by
        rw [← sq_abs, sq]
        exact mul_le_mul hxI hxn (abs_nonneg _) (by positivity)
      have hx1 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
      nlinarith
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, div_le_div_iff₀ hn0 (by positivity)]
  have h1 : ‖P ξ‖ * ‖ξ + I‖ ≤ Cu := by
    rw [← le_div_iff₀ (by linarith)]; exact hUp
  have h2 : ‖P ξ‖ * (σ / 16 * (1 + x ^ 2)) ≤ ‖P ξ‖ * (‖ξ + I‖ * ‖ξ‖) :=
    mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
  have h3 : ‖P ξ‖ * (‖ξ + I‖ * ‖ξ‖) ≤ Cu * ‖ξ‖ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hn0.le
  have h4 : 16 * Cu / σ * ‖ξ‖ = 16 / σ * (Cu * ‖ξ‖) := by ring
  rw [h4]
  have h5 : ‖P ξ‖ * (1 + x ^ 2) = 16 / σ * (‖P ξ‖ * (σ / 16 * (1 + x ^ 2))) := by
    field_simp
  rw [h5]
  exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)

/-- Decay of `F(ξ)/(iξ)` on the line. -/
theorem ViscPair.lineBdd_F : LineBdd (fun ξ => F ξ / (I * ξ)) (-(σ / 4))
    (16 * Nf / σ) := by
  have hσ := G.hσ
  have hσh := G.hσh
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  refine ⟨G.F_line_continuous.div (continuous_const.mul hl) fun x =>
    mul_ne_zero I_ne_zero (G.line_ne_zero x), fun x => ?_⟩
  have hn := G.line_norm_ge x
  obtain ⟨hm3, -, -⟩ := G.line_mem x
  have hUp := G.F_bdd _ hm3
  set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
  set Cu : ℝ := Nf with hCu
  have hCu0 : 0 ≤ Cu := G.hNf
  have hhalf : 1 / 2 ≤ ‖ξ + I‖ := half_le_norm_add_I (by rw [hξ, line_im]; linarith)
  have hxI : |x| ≤ ‖ξ + I‖ := by
    have := abs_re_le_norm_add_I ξ
    rwa [hξ, line_re] at this
  have hxn : |x| ≤ ‖ξ‖ := by
    have := Complex.abs_re_le_norm ξ
    rwa [hξ, line_re] at this
  have hn0 : 0 < ‖ξ‖ := by linarith
  have hprod : σ / 16 * (1 + x ^ 2) ≤ ‖ξ + I‖ * ‖ξ‖ := by
    rcases le_total |x| 1 with h1 | h1
    · have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      have : 1 / 2 * (σ / 4) ≤ ‖ξ + I‖ * ‖ξ‖ :=
        mul_le_mul hhalf hn (by positivity) (by positivity)
      nlinarith
    · have hx2 : x ^ 2 ≤ ‖ξ + I‖ * ‖ξ‖ := by
        rw [← sq_abs, sq]
        exact mul_le_mul hxI hxn (abs_nonneg _) (by positivity)
      have hx1 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
      nlinarith
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, div_le_div_iff₀ hn0 (by positivity)]
  have h1 : ‖F ξ‖ * ‖ξ + I‖ ≤ Cu := by
    rw [← le_div_iff₀ (by linarith)]; exact hUp
  have h2 : ‖F ξ‖ * (σ / 16 * (1 + x ^ 2)) ≤ ‖F ξ‖ * (‖ξ + I‖ * ‖ξ‖) :=
    mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
  have h3 : ‖F ξ‖ * (‖ξ + I‖ * ‖ξ‖) ≤ Cu * ‖ξ‖ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hn0.le
  have h4 : 16 * Cu / σ * ‖ξ‖ = 16 / σ * (Cu * ‖ξ‖) := by ring
  rw [h4]
  have h5 : ‖F ξ‖ * (1 + x ^ 2) = 16 / σ * (‖F ξ‖ * (σ / 16 * (1 + x ^ 2))) := by
    field_simp
  rw [h5]
  exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)

/-- `U1cF` is the derivative of the profile. -/
theorem ViscPair.UcG_hasDerivAt (η : ℝ) :
    HasDerivAt (UcG k b kp c σ F P) (U1cG k b kp c σ F P η) η := by
  obtain ⟨h1, h2, -⟩ := G.lineBdd_Phi
  unfold UcG U1cG
  exact invT_hasDerivAt h1 h2 η

theorem ViscPair.U1cG_continuous : Continuous (U1cG k b kp c σ F P) := by
  obtain ⟨-, h2, -⟩ := G.lineBdd_Phi
  unfold U1cG
  exact invT_continuous h2

theorem ViscPair.UcG_continuous : Continuous (UcG k b kp c σ F P) := by
  obtain ⟨h1, -, -⟩ := G.lineBdd_Phi
  unfold UcG
  exact invT_continuous h1

/-- The profile and its derivative decay exponentially ahead of the tip (and are bounded by
the same exponential everywhere). -/
theorem ViscPair.decay (η : ℝ) :
    ‖UcG k b kp c σ F P η‖ ≤ phiC kp σ ch Nf Cp / 2 * Real.exp (-(σ / 4) * η) ∧
    ‖U1cG k b kp c σ F P η‖ ≤ phiC kp σ ch Nf Cp / 2 * Real.exp (-(σ / 4) * η) := by
  obtain ⟨h1, h2, -⟩ := G.lineBdd_Phi
  unfold UcG U1cG
  exact ⟨invT_norm_le h1 η, invT_norm_le h2 η⟩

/-- `JcF` is an antiderivative of the profile. -/
theorem ViscPair.JcG_hasDerivAt (η : ℝ) : HasDerivAt (JcG k b kp c σ F P) (UcG k b kp c σ F P η) η := by
  obtain ⟨h1, -, h3⟩ := G.lineBdd_Phi
  have hcongr : ∀ x : ℝ, PhiG k b kp c F P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = (fun ξ => -(I * ξ) * (PhiG k b kp c F P ξ / (-(I * ξ)))) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
    intro x
    have hne : -(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero I_ne_zero (G.line_ne_zero x))
    beta_reduce
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hne]
  have h4 : LineBdd (fun ξ => -(I * ξ) * (PhiG k b kp c F P ξ / (-(I * ξ)))) (-(σ / 4)) (phiC kp σ ch Nf Cp) :=
    LineBdd.congr (G₂ := fun ξ => -(I * ξ) * (PhiG k b kp c F P ξ / (-(I * ξ)))) h1 hcongr
  have := invT_hasDerivAt h3 h4 η
  unfold JcG UcG
  rw [invT_congr (G₁ := PhiG k b kp c F P)
    (G₂ := fun ξ => -(I * ξ) * (PhiG k b kp c F P ξ / (-(I * ξ)))) hcongr η]
  exact this


/-- `V(η) = V₀ - invT (U⁺/(iξ))(η)`. -/
theorem ViscPair.VcG_eq (η : ℝ) :
    VcG σ P η = V0G σ P - invT (fun ξ => P ξ / (I * ξ)) (-(σ / 4)) η := by
  have hb := G.lineBdd_Up
  unfold VcG V0G invT lineInt
  rw [← mul_sub, ← integral_sub hb.integrable_self (hb.integrable η)]
  refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [KerE_eq η (G.line_ne_zero x)]
  have hne : I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero I_ne_zero (G.line_ne_zero x)
  field_simp

set_option maxHeartbeats 1000000 in
/-- **The balance identity** between the line integrals, viscous chain. -/
theorem ViscPair.balance (η : ℝ) :
    (b : ℂ) * U1cG k b kp c σ F P η
      = k * (JcG k b kp c σ F P (η + 1) - 2 * JcG k b kp c σ F P η + JcG k b kp c σ F P (η + -1))
        - c * (UcG k b kp c σ F P (η + 1) - 2 * UcG k b kp c σ F P η + UcG k b kp c σ F P (η + -1))
        - kp * VcG σ P η + kp * V0G σ P - LamG σ F η := by
  obtain ⟨h1, h2, h3⟩ := G.lineBdd_Phi
  have h5 := G.lineBdd_Up
  have hF := G.lineBdd_F
  have hp := h3.mul_cexp 1
  have hm := h3.mul_cexp (-1)
  have gp := h1.mul_cexp 1
  have gm := h1.mul_cexp (-1)
  have hcomb := invT_comb5 h2 hp h3 hm h5 (b : ℂ) (-(k : ℂ)) (2 * (k : ℂ)) (-(k : ℂ))
    (-(kp : ℂ)) η
  have hcomb3 := invT_comb3 gp h1 gm (c : ℂ) (-(2 * (c : ℂ))) (c : ℂ) η
  have l5 := ((((h2.const_mul (b : ℂ)).add (hp.const_mul (-(k : ℂ)))).add
    (h3.const_mul (2 * (k : ℂ)))).add (hm.const_mul (-(k : ℂ)))).add (h5.const_mul (-(kp : ℂ)))
  have l3 := ((gp.const_mul (c : ℂ)).add (h1.const_mul (-(2 * (c : ℂ))))).add
    (gm.const_mul (c : ℂ))
  have hsum := invT_add l5 l3 η
  have hsum2 := invT_add (l5.add l3) hF η
  have hzero : invT (fun ξ => ((b : ℂ) * (-(I * ξ) * PhiG k b kp c F P ξ)
      + -(k : ℂ) * (PhiG k b kp c F P ξ / (-(I * ξ)) * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
      + 2 * (k : ℂ) * (PhiG k b kp c F P ξ / (-(I * ξ)))
      + -(k : ℂ) * (PhiG k b kp c F P ξ / (-(I * ξ)) * cexp (-(I * ξ * ((-1 : ℝ) : ℂ))))
      + -(kp : ℂ) * (P ξ / (I * ξ)))
      + ((c : ℂ) * (PhiG k b kp c F P ξ * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
        + -(2 * (c : ℂ)) * PhiG k b kp c F P ξ
        + (c : ℂ) * (PhiG k b kp c F P ξ * cexp (-(I * ξ * ((-1 : ℝ) : ℂ))))) + F ξ / (I * ξ)) (-(σ / 4)) η = 0 := by
    refine invT_eq_zero (fun x => ?_) η
    obtain ⟨hm1, hm2, -⟩ := G.line_mem x
    have hC0 := G.hC_ne_zero hm1 hm2
    have hne : I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) ≠ 0 :=
      mul_ne_zero I_ne_zero (G.line_ne_zero x)
    set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
    set Pv : ℂ := PhiG k b kp c F P ξ with hPv
    set u : ℂ := (I * ξ)⁻¹ with hu
    have hu1 : I * ξ * u = 1 := mul_inv_cancel₀ hne
    have hPhi : Pv * hV k b c ξ = F ξ - kp * P ξ := by
      rw [hPv]; unfold PhiG; rw [div_mul_cancel₀ _ hC0]
    have e1 : -(I * ξ * ((1 : ℝ) : ℂ)) = -ξ * I := by push_cast; ring
    have e2 : -(I * ξ * ((-1 : ℝ) : ℂ)) = ξ * I := by push_cast; ring
    have key : (b : ℂ) * ξ ^ 2 * Pv + ((k : ℂ) + I * c * ξ) * (cexp (-ξ * I) + cexp (ξ * I)) * Pv
        - 2 * ((k : ℂ) + I * c * ξ) * Pv - kp * P ξ + F ξ = 0 := by
      unfold hV at hPhi
      rw [Complex.cos] at hPhi
      linear_combination -hPhi
    have hd1 : Pv / (-(I * ξ)) = -(Pv * u) := by rw [div_neg, div_eq_mul_inv]
    have hd2 : P ξ / (I * ξ) = P ξ * u := by rw [div_eq_mul_inv]
    have hd3 : F ξ / (I * ξ) = F ξ * u := by rw [div_eq_mul_inv]
    beta_reduce
    rw [e1, e2, hd1, hd2, hd3]
    linear_combination u * key + (I * b * ξ * Pv
        - c * Pv * (cexp (-ξ * I) + cexp (ξ * I) - 2)) * hu1 + (-(b * ξ ^ 2 * Pv * u)) * I_sq
  rw [hsum2, hsum, hcomb, hcomb3] at hzero
  have hJp : JcG k b kp c σ F P (η + 1)
      = invT (fun ξ => PhiG k b kp c F P ξ / (-(I * ξ)) * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
        (-(σ / 4)) η := invT_shift _ _ η 1
  have hJm : JcG k b kp c σ F P (η + -1)
      = invT (fun ξ => PhiG k b kp c F P ξ / (-(I * ξ)) * cexp (-(I * ξ * ((-1 : ℝ) : ℂ))))
        (-(σ / 4)) η := invT_shift _ _ η (-1)
  have hUp : UcG k b kp c σ F P (η + 1)
      = invT (fun ξ => PhiG k b kp c F P ξ * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
        (-(σ / 4)) η := invT_shift _ _ η 1
  have hUm : UcG k b kp c σ F P (η + -1)
      = invT (fun ξ => PhiG k b kp c F P ξ * cexp (-(I * ξ * ((-1 : ℝ) : ℂ))))
        (-(σ / 4)) η := invT_shift _ _ η (-1)
  have hV := G.VcG_eq η
  rw [hJp, hJm, hUp, hUm, hV]
  unfold U1cG JcG UcG LamG
  linear_combination hzero

set_option maxHeartbeats 1000000 in
/-- `V(η) = 0` for `η ≤ 0`: the integrand is analytic in the upper half plane. -/
theorem ViscPair.VcG_nonpos {η : ℝ} (hη : η ≤ 0) : VcG σ P η = 0 := by
  have hσ := G.hσ
  have hσh := G.hσh
  set Cu : ℝ := Cp with hCu
  have hCu0 : 0 ≤ Cu := G.hCp
  set F : ℂ → ℂ := fun ξ => P ξ * KerE η ξ with hF
  have hdiff : ∀ ξ : ℂ, -(σ / 4) ≤ ξ.im → DifferentiableAt ℂ F ξ := fun ξ h =>
    (G.Up_differentiableAt (by linarith)).mul (KerE_differentiable η ξ)
  have hUp : ∀ ξ : ℂ, -(σ / 4) ≤ ξ.im → ‖P ξ‖ ≤ Cu / ‖ξ + I‖ := fun ξ h =>
    G.Up_bdd (by linarith)
  set K : ℝ := 4 * Cu * (|η| * Real.exp (|η| * 2)) + 2 * Cu * (1 + Real.exp |η|) with hK
  have step1 : lineInt F (-(σ / 4)) = lineInt F 1 := by
    refine lineInt_eq (K := K) (by linarith) (fun ξ h1 _ => hdiff ξ h1) (fun ξ h1 h2 => ?_)
    have hhalf : 1 / 2 ≤ ‖ξ + I‖ := half_le_norm_add_I (by linarith)
    have hu := hUp ξ h1
    have hT1 : 0 ≤ 4 * Cu * (|η| * Real.exp (|η| * 2)) := by positivity
    have hT2 : 0 ≤ 2 * Cu * (1 + Real.exp |η|) := by positivity
    have him : |ξ.im| ≤ 1 := abs_le.mpr ⟨by linarith, h2⟩
    rw [hF, norm_mul]
    rcases le_or_gt |ξ.re| 1 with hx | hx
    · have hn : ‖ξ‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im ξ).trans (by linarith)
      have hk1 : ‖KerE η ξ‖ ≤ |η| * Real.exp (|η| * 2) := by
        refine (KerE_norm_le' η ξ).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      have hu2 : ‖P ξ‖ ≤ 2 * Cu := by
        refine hu.trans ?_
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hx2 : ξ.re ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ξ.re]
      calc ‖P ξ‖ * ‖KerE η ξ‖ ≤ 2 * Cu * (|η| * Real.exp (|η| * 2)) :=
            mul_le_mul hu2 hk1 (norm_nonneg _) (by positivity)
        _ ≤ 4 * Cu * (|η| * Real.exp (|η| * 2)) / (1 + ξ.re ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have : 0 ≤ Cu * (|η| * Real.exp (|η| * 2)) := by positivity
            nlinarith
        _ ≤ K / (1 + ξ.re ^ 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    · have hx0 : 0 < |ξ.re| := by linarith
      have hξ0 : ξ ≠ 0 := by
        rintro rfl
        simp at hx0
      have hxn : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
      have hxI : |ξ.re| ≤ ‖ξ + I‖ := abs_re_le_norm_add_I ξ
      have hexp : Real.exp (ξ.im * η) ≤ Real.exp |η| := by
        apply Real.exp_le_exp.mpr
        calc ξ.im * η ≤ |ξ.im * η| := le_abs_self _
          _ = |ξ.im| * |η| := abs_mul _ _
          _ ≤ 1 * |η| := mul_le_mul_of_nonneg_right him (abs_nonneg _)
          _ = |η| := one_mul _
      have hk1 : ‖KerE η ξ‖ ≤ (1 + Real.exp |η|) / |ξ.re| := by
        refine (KerE_norm_le η hξ0).trans ?_
        exact div_le_div₀ (by positivity) (by linarith) hx0 hxn
      have hu2 : ‖P ξ‖ ≤ Cu / |ξ.re| :=
        hu.trans (div_le_div_of_nonneg_left hCu0 hx0 hxI)
      have hx2 : 1 ≤ ξ.re ^ 2 := by rw [← sq_abs]; nlinarith
      calc ‖P ξ‖ * ‖KerE η ξ‖ ≤ Cu / |ξ.re| * ((1 + Real.exp |η|) / |ξ.re|) :=
            mul_le_mul hu2 hk1 (norm_nonneg _) (by positivity)
        _ = Cu * (1 + Real.exp |η|) / ξ.re ^ 2 := by
            rw [← sq_abs ξ.re]; field_simp
        _ ≤ 2 * Cu * (1 + Real.exp |η|) / (1 + ξ.re ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : 0 ≤ Cu * (1 + Real.exp |η|) := by positivity
            nlinarith
        _ ≤ K / (1 + ξ.re ^ 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have step2 : lineInt F 1 = 0 := by
    refine lineInt_eq_zero_upper (K := 2 * Cu) one_pos (fun ξ h => hdiff ξ (by linarith))
      (fun ξ h => ?_)
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      simp at h
      linarith
    have hn0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hnI : ‖ξ‖ ≤ ‖ξ + I‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
      simp only [add_re, I_re, add_zero, add_im, I_im]
      nlinarith
    have hu := (hUp ξ (by linarith)).trans (div_le_div_of_nonneg_left hCu0 hn0 hnI)
    have hexp : Real.exp (ξ.im * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hη)
    have hk1 : ‖KerE η ξ‖ ≤ 2 / ‖ξ‖ :=
      (KerE_norm_le η hξ0).trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
    rw [hF, norm_mul, ← norm_sq_eq]
    calc ‖P ξ‖ * ‖KerE η ξ‖ ≤ Cu / ‖ξ‖ * (2 / ‖ξ‖) :=
          mul_le_mul hu hk1 (norm_nonneg _) (by positivity)
      _ = 2 * Cu / ‖ξ‖ ^ 2 := by field_simp
  unfold VcG
  rw [show (fun ξ => P ξ * KerE η ξ) = F from rfl, step1, step2, mul_zero]

theorem ViscPair.QG_differentiableAt {ξ : ℂ} (h : ξ.im ≤ -(σ / 4)) :
    DifferentiableAt ℂ (QG Nw) ξ := by
  have hσ := G.hσ
  have him : ξ.im ≠ 0 := by linarith
  have hden : ξ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_zero_of_im him)
  have hd : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2) ξ := by fun_prop
  exact (G.N_diff ξ (by linarith)).div hd hden

/-- `‖Nw(ξ)/ξ²‖ ≤ D / ‖ξ‖` below the line. -/
theorem ViscPair.QG_bdd : ∀ ξ : ℂ, ξ.im ≤ -(σ / 4) →
    ‖QG Nw ξ‖ ≤ Cn * (1 + 4 / σ) / ‖ξ‖ := by
  have hσ := G.hσ
  set τ : ℝ := σ / 4 with hτ
  have hτ0 : 0 < τ := by positivity
  have hCu0 : 0 ≤ Cn := G.hCn
  intro ξ h
  set n : ℝ := ‖ξ‖ with hn
  have hnτ : τ ≤ n := by
    have := Complex.abs_im_le_norm ξ
    rw [abs_of_nonpos (by linarith)] at this
    linarith
  have hn0 : 0 < n := by linarith
  have hnum : ‖Nw ξ‖ ≤ Cn * (n + 1) := G.N_bdd ξ (by linarith)
  have e4 : (4 : ℝ) / σ = 1 / τ := by rw [hτ]; field_simp
  unfold QG
  rw [norm_div, norm_pow, e4]
  calc ‖Nw ξ‖ / n ^ 2
      ≤ Cn * (n + 1) / n ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ Cn * (1 + 1 / τ) / n := by
        rw [div_le_div_iff₀ (by positivity) hn0]
        have h1 : 1 ≤ n / τ := by rw [le_div_iff₀ hτ0]; linarith
        have h2 : (1 + 1 / τ) * n = n + n / τ := by field_simp
        have h3 : Cn * (n + 1) * n ≤ Cn * ((1 + 1 / τ) * n) * n := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCu0) hn0.le
          rw [h2]; linarith
        nlinarith

set_option maxHeartbeats 1000000 in
/-- `V(η) = J(η) - J(0)` for `η ≥ 0`: `Φ - U⁺` is analytic in the lower half plane. -/
theorem ViscPair.VcG_nonneg {η : ℝ} (hη : 0 ≤ η) :
    VcG σ P η = JcG k b kp c σ F P η - JcG k b kp c σ F P 0 := by
  have hσ := G.hσ
  obtain ⟨h1, h2, h3⟩ := G.lineBdd_Phi
  have h5 := G.lineBdd_Up
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = Cn * (1 + 4 / σ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; have := G.hCn; positivity
  have hD := G.QG_bdd
  rw [← hDdef] at hD
  -- the lower half plane integral vanishes
  have hzero : lineInt (fun ξ => QG Nw ξ * KerE η ξ) (-(σ / 4)) = 0 := by
    refine lineInt_eq_zero_lower (K := 2 * D) (by positivity)
      (fun ξ h => (G.QG_differentiableAt h).mul (KerE_differentiable η ξ)) (fun ξ h => ?_)
    have him : ξ.im ≠ 0 := by linarith
    have hξ0 := ne_zero_of_im him
    have hn0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hexp : Real.exp (ξ.im * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hη)
    have hk1 : ‖KerE η ξ‖ ≤ 2 / ‖ξ‖ :=
      (KerE_norm_le η hξ0).trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
    rw [norm_mul, ← norm_sq_eq]
    calc ‖QG Nw ξ‖ * ‖KerE η ξ‖ ≤ D / ‖ξ‖ * (2 / ‖ξ‖) :=
          mul_le_mul (hD ξ h) hk1 (norm_nonneg _) (by positivity)
      _ = 2 * D / ‖ξ‖ ^ 2 := by field_simp
  -- pointwise identities on the line
  have hpt : ∀ x : ℝ, QG Nw ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
        * KerE η ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = (PhiG k b kp c F P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * η))
        - PhiG k b kp c F P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * ((0 : ℝ) : ℂ))))
        - (P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))
          - P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))
            * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * η))) := by
    intro x
    obtain ⟨hm1, hm2, -⟩ := G.line_mem x
    have hne : I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) ≠ 0 :=
      mul_ne_zero I_ne_zero (G.line_ne_zero x)
    rw [← G.Phi_sub_Up hm1 hm2, KerE_eq η (G.line_ne_zero x)]
    simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
    field_simp
    ring
  have hint : (∫ x : ℝ, QG Nw ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
        * KerE η ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))
      = ((∫ x : ℝ, PhiG k b kp c F P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * η)))
        - ∫ x : ℝ, PhiG k b kp c F P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * ((0 : ℝ) : ℂ))))
        - ((∫ x : ℝ, P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)))
          - ∫ x : ℝ, P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            / (I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))
            * cexp (-(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * η))) := by
    have e12 := integral_sub (h3.integrable η) (h3.integrable 0)
    have e34 := integral_sub h5.integrable_self (h5.integrable η)
    have e := integral_sub ((h3.integrable η).sub (h3.integrable 0))
      (h5.integrable_self.sub (h5.integrable η))
    rw [← e12, ← e34]
    exact (integral_congr_ae (Eventually.of_forall hpt)).trans e
  have hV := G.VcG_eq η
  unfold lineInt at hzero
  rw [hint] at hzero
  rw [hV]
  unfold JcG V0G invT
  linear_combination (-(1 / (2 * (Real.pi : ℂ)))) * hzero

set_option maxHeartbeats 2000000 in
/-- **The equation of motion of the viscous chain.**  Off the tip,
`b U'' = k Δ₂U - c Δ₂U' - k_p U(η) [η > 0]`. -/
theorem ViscPair.U1cG_hasDerivAt {η : ℝ} (hη : η ≠ 0) {φ : ℂ}
    (hφ : HasDerivAt (LamG σ F) φ η) :
    HasDerivAt (U1cG k b kp c σ F P)
      ((k * (UcG k b kp c σ F P (η + 1) - 2 * UcG k b kp c σ F P η + UcG k b kp c σ F P (η + -1))
        - c * (U1cG k b kp c σ F P (η + 1) - 2 * U1cG k b kp c σ F P η
          + U1cG k b kp c σ F P (η + -1))
        - kp * (if 0 < η then UcG k b kp c σ F P η else 0) - φ) / b) η := by
  have hb : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr G.hb.ne'
  have hfun : U1cG k b kp c σ F P = fun η : ℝ =>
      (k * (JcG k b kp c σ F P (η + 1) - 2 * JcG k b kp c σ F P η + JcG k b kp c σ F P (η + -1))
        - c * (UcG k b kp c σ F P (η + 1) - 2 * UcG k b kp c σ F P η
          + UcG k b kp c σ F P (η + -1))
        - kp * VcG σ P η + kp * V0G σ P - LamG σ F η) / b := by
    funext x
    rw [eq_div_iff hb, mul_comm]
    exact G.balance x
  have hJ0 := G.JcG_hasDerivAt (k := k) (b := b) (kp := kp) (c := c) η
  have hJ1 : HasDerivAt (fun x : ℝ => JcG k b kp c σ F P (x + 1)) (UcG k b kp c σ F P (η + 1)) η :=
    (G.JcG_hasDerivAt (η + 1)).comp_add_const η 1
  have hJm : HasDerivAt (fun x : ℝ => JcG k b kp c σ F P (x + -1))
      (UcG k b kp c σ F P (η + -1)) η :=
    (G.JcG_hasDerivAt (η + -1)).comp_add_const η (-1)
  have hU0 := G.UcG_hasDerivAt (k := k) (b := b) (kp := kp) (c := c) η
  have hU1 : HasDerivAt (fun x : ℝ => UcG k b kp c σ F P (x + 1)) (U1cG k b kp c σ F P (η + 1)) η :=
    (G.UcG_hasDerivAt (η + 1)).comp_add_const η 1
  have hUm : HasDerivAt (fun x : ℝ => UcG k b kp c σ F P (x + -1))
      (U1cG k b kp c σ F P (η + -1)) η :=
    (G.UcG_hasDerivAt (η + -1)).comp_add_const η (-1)
  have hV : HasDerivAt (VcG σ P) (if 0 < η then UcG k b kp c σ F P η else 0) η := by
    by_cases h0 : 0 < η
    · rw [if_pos h0]
      have hev : VcG σ P =ᶠ[𝓝 η] fun x => JcG k b kp c σ F P x - JcG k b kp c σ F P 0 := by
        filter_upwards [lt_mem_nhds h0] with x hx
        exact G.VcG_nonneg hx.le
      exact (hJ0.sub_const _).congr_of_eventuallyEq hev
    · rw [if_neg h0]
      have h0' : η < 0 := lt_of_le_of_ne (not_lt.mp h0) hη
      have hev : VcG σ P =ᶠ[𝓝 η] fun _ => (0 : ℂ) := by
        filter_upwards [gt_mem_nhds h0'] with x hx
        exact G.VcG_nonpos hx.le
      exact (hasDerivAt_const η (0 : ℂ)).congr_of_eventuallyEq hev
  have hall := (((((hJ1.fun_sub (hJ0.const_mul (2 : ℂ))).fun_add hJm).const_mul (k : ℂ)).fun_sub
    (((hU1.fun_sub (hU0.const_mul (2 : ℂ))).fun_add hUm).const_mul (c : ℂ))).fun_sub
    (hV.const_mul (kp : ℂ))).add_const ((kp : ℂ) * V0G σ P) |>.fun_sub hφ |>.div_const (b : ℂ)
  exact hall.congr_of_eventuallyEq (Eventually.of_forall fun x => congrFun hfun x)

end

end LatticeFracture

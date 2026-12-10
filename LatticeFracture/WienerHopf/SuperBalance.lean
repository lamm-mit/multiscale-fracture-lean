/-
# The two balances of the linear supersonic problem, for every crossing bond

For the unique solution of the linear problem with crossing bond `ηs` and onset `d`
(`supersonic_crack_of_signs`), whether or not its strain at `ηs` equals `d`
(`SupWH.balances`):

  `(b - k₁) ε² + (k - k₁) (e(ηs) - d)² + k_p U(0)² = (k - k₁) d²`,
  `(b - k₁) ε = (k - k₁) d + k_p ∫₀^∞ U`.
-/
import LatticeFracture.WienerHopf.SuperUnique
import LatticeFracture.Fracture.EnergyAffine
import Mathlib.MeasureTheory.Integral.ExpDecay

namespace LatticeFracture

open Complex Filter Topology Set

set_option maxHeartbeats 1600000 in
/-- **The two balances of the linear problem, for every crossing bond.**  `U` is the unique
solution of the linear problem with crossing bond `ηs` and onset `d`, `ε` its wake strain. -/
theorem SupWH.balances {k k₁ b kp ζ₁ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ}
    (W : SupWH k k₁ b kp ζ₁ s Bt q0 Lp Lm) (hK : k₁ ≤ k) (ηs d : ℝ)
    {f : ℝ → ℂ} {ℓ Mf : ℝ} (h : CForce f ℓ Mf)
    (hc : ∀ η : ℝ, η ∉ ({ηs, ηs + 1, -1, 0, 1} : Set ℝ) → ContinuousAt f η)
    (hself : ∀ η : ℝ, f η = ((linF (k - k₁) d ηs (fun x =>
      (GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f x).re) η : ℝ) : ℂ)) :
    ∃ ε : ℝ,
      AffSol k k₁ kp b ηs d ε ({ηs, ηs + 1, -1, 0, 1} : Set ℝ)
        (fun η => (GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f η).re)
        (fun η => (GY1c k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f η).re) ∧
      (b - k₁) * ε ^ 2 + (k - k₁) *
          ((GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f (ηs + 1)).re
            - (GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f ηs).re - d) ^ 2
          + kp * (GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f 0).re ^ 2
        = (k - k₁) * d ^ 2 ∧
      (b - k₁) * ε = (k - k₁) * d
        + kp * ∫ t in Set.Ioi (0 : ℝ), (GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f t).re := by
  have hS := linF_finite ηs
  have M := W.tipSolver hK
  have hs := W.hs
  have hs4 : 0 < s / 4 := by linarith
  have hb0 : b ≠ 0 := W.hb.ne'
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ η : ℝ,
      ‖GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f η‖ ≤ C * Real.exp (-(s / 4) * η) ∧
      ‖GY1c k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f η‖ ≤ C * Real.exp (-(s / 4) * η) :=
    ⟨_, fun η => M.Yc_decay h hS hc (W.zpairS hK h hS hc) W.hV_upper η⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ η : ℝ, η ≤ 0 →
      ‖GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f η
          - (GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζ₁ Lm) f 0 * η
            + deriv (GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζ₁ Lm) f) 0 * I)‖
        ≤ C' * Real.exp (s / 4 * η) ∧
      ‖GY1c k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f η
          - GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζ₁ Lm) f 0‖ ≤ C' * Real.exp (s / 4 * η) :=
    ⟨_, fun η hη => M.Yc_wake h hS hc (W.zpairS hK h hS hc) W.hV_upper η hη⟩
  have hd1 := fun η => M.Yc_hasDerivAt h hS hc η
  have hc1 := M.Y1c_continuous h hS hc
  have hd2 := fun (η : ℝ) (hη : η ∉ ({ηs, ηs + 1, -1, 0, 1} : Set ℝ)) (h0 : η ≠ 0)
    (h1 : η + 1 ≠ 0) (h2 : η + -1 ≠ 0) => M.Y1c_hasDerivAt h hS hc hη h0 h1 h2
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℂ,
      Y = GYc k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ Y1 : ℝ → ℂ,
      Y1 = GY1c k₁ b kp 0 (k - k₁) s (supP k₁ b ζ₁ Lp Lm) f := ⟨_, rfl⟩
  obtain ⟨Z0, hZ0⟩ : ∃ Z0 : ℂ,
      Z0 = GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζ₁ Lm) f 0 := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℂ,
      D0 = deriv (GZN k₁ b kp 0 (k - k₁) (supN k₁ b ζ₁ Lm) f) 0 := ⟨_, rfl⟩
  rw [← hY, ← hY1] at hC hC' hd1 hd2
  rw [← hY1] at hc1
  rw [← hZ0, ← hD0] at hC'
  rw [← hY] at hself
  have hexp0 : Tendsto (fun η : ℝ => C * Real.exp (-(s / 4) * η)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => s / 4 * η) atTop atTop := tendsto_id.const_mul_atTop hs4
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    rw [mul_zero] at h2
    refine h2.congr fun η => ?_
    simp only [Function.comp_apply, neg_mul]
  have hexp1 : Tendsto (fun η : ℝ => C' * Real.exp (s / 4 * η)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => s / 4 * η) atBot atBot := tendsto_id.const_mul_atBot hs4
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul C'
    rw [mul_zero] at h2
    exact h2
  have hU0 : Tendsto (fun η => (Y η).re) atTop (𝓝 0) :=
    squeeze_zero_norm (fun η => by
      rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hC η).1) hexp0
  have hU1 : Tendsto (fun η => (Y1 η).re) atTop (𝓝 0) :=
    squeeze_zero_norm (fun η => by
      rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hC η).2) hexp0
  have hw0 : Tendsto (fun x => (Y x).re - (Z0.re * x + (D0 * I).re)) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp1
    filter_upwards [eventually_le_atBot (0 : ℝ)] with η hη
    have e : (Y η).re - (Z0.re * η + (D0 * I).re) = (Y η - (Z0 * η + D0 * I)).re := by
      simp
    rw [e, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hC' η hη).1
  have hw1 : Tendsto (fun x => (Y1 x).re - Z0.re) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp1
    filter_upwards [eventually_le_atBot (0 : ℝ)] with η hη
    have e : (Y1 η).re - Z0.re = (Y1 η - Z0).re := by simp
    rw [e, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hC' η hη).2
  have hst : Tendsto (fun x => (Y (x + 1)).re - (Y x).re) atBot (𝓝 Z0.re) := by
    have hsh := tendsto_shift_atBot (g := fun x => (Y x).re - (Z0.re * x + (D0 * I).re)) 1 hw0
    have h2 := (hsh.sub hw0).add_const Z0.re
    rw [sub_zero, zero_add] at h2
    refine h2.congr fun x => ?_
    ring
  have hb1 : Tendsto (fun x => (Y1 x).re) atBot (𝓝 Z0.re) := by
    have := hw1.add_const Z0.re
    rw [zero_add] at this
    refine this.congr fun x => ?_
    ring
  -- the solution class
  have hsol : AffSol k k₁ kp b ηs d Z0.re ({ηs, ηs + 1, -1, 0, 1} : Set ℝ)
      (fun η => (Y η).re) (fun η => (Y1 η).re) := by
    refine ⟨fun η => hasDerivAt_re (hd1 η), Complex.continuous_re.comp hc1, hS.countable, ?_,
      ?_, hU0, hU1, hb1, hst⟩
    · intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
      tauto
    · intro η hη
      have h0 : η ≠ 0 := fun e => hη (by simp [e])
      have h1 : η + 1 ≠ 0 := fun e => hη (by
        have : η = -1 := by linarith
        simp [this])
      have h2 : η + -1 ≠ 0 := fun e => hη (by
        have : η = 1 := by linarith
        simp [this])
      refine (hasDerivAt_re (hd2 η hη h0 h1 h2)).congr_deriv ?_
      rw [hself η]
      have e1 : η + -1 = η - 1 := by ring
      simp only [e1, linF, rhsA, rhsS, kapS]
      rw [Complex.div_ofReal_re]
      congr 1
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, apply_ite Complex.re, Complex.zero_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_zero]
      split_ifs <;> ring
  have hint : MeasureTheory.IntegrableOn (fun η => (Y η).re) (Set.Ioi 0) := by
    have hcont : Continuous (fun η => (Y η).re) := hsol.cont
    have hg : MeasureTheory.IntegrableOn (fun η : ℝ => |C| * Real.exp (-(s / 4) * η))
        (Set.Ioi 0) := (exp_neg_integrableOn_Ioi 0 hs4).const_mul |C|
    refine MeasureTheory.Integrable.mono' hg hcont.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
      fun η _ => ?_)
    rw [Real.norm_eq_abs]
    exact ((Complex.abs_re_le_norm _).trans (hC η).1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have hm := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have e1 := hsol.energy_eq hb0
  have e2 := hsol.momentum_eq hb0 hm
  rw [hY, hY1] at hsol
  rw [hY] at e1 e2
  exact ⟨Z0.re, hsol, e1, e2⟩

end LatticeFracture

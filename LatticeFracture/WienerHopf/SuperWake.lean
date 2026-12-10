/-
# Supersonic crack at saturation: decay ahead, flat wake and the wake strain

Under the hypotheses of `supersonic_crack_of_linear_force` the crack profile decays ahead of
the tip, its wake is flat (uniform strain `ε`, no waves), `ε ≥ d_on`, and the energy balance
fixes the wake strain: `k_p r² = (k - k₁) d_on² - (m w² - k₁) ε²` with `r = -U 0`.
-/
import LatticeFracture.WienerHopf.SuperFredholm
import LatticeFracture.Fracture.UniformWake

namespace LatticeFracture

open Complex Filter Topology

/-- **Supersonic crack: flat wake and wake strain.**  With a linear self-consistent force and
the sign pattern of the bond strains, the steady crack of the bilinear lattice
(`k₁ < m w² < k`) decays ahead of the tip, has a wave-free wake of strain `ε ≥ d_on`, and
`k_p (U 0)² / 2 = (k₁ - m w²) ε² / 2 + (k - k₁) d_on² / 2`. -/
theorem supersonic_crack_wake {m kp w k k₁ ζ₁ s Bt q0 don ηs : ℝ}
    {Lp Lm : ℂ → ℂ} (W : SupWH k k₁ (m * w ^ 2) kp ζ₁ s Bt q0 Lp Lm) (hK : k₁ ≤ k)
    (hdon : 0 ≤ don) {f : ℝ → ℂ} {ℓ Mf : ℝ} (h : CForce f ℓ Mf) {S : Set ℝ} (hS : S.Finite)
    (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η)
    (hself : ∀ η : ℝ, f η = ((linF (k - k₁) don ηs (fun x =>
      (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re) η : ℝ) : ℂ))
    (hahead : ∀ x, ηs ≤ x →
      (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f (x + 1)).re
        - (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re ≤ don)
    (hbehind : ∀ x, x < ηs → don ≤
      (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f (x + 1)).re
        - (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re) :
    ∃ (U U1 U2 : ℝ → ℝ) (ε c₀ : ℝ),
      SteadyNonlinearCrack (biharmonic k k₁ don hdon) m kp w U U1 U2 ∧
      Tendsto U atTop (𝓝 0) ∧ Tendsto U1 atTop (𝓝 0) ∧
      Tendsto (fun x => U x - (ε * x + c₀)) atBot (𝓝 0) ∧
      Tendsto (fun x => U1 x - ε) atBot (𝓝 0) ∧
      don ≤ ε ∧
      kp / 2 * (U 0) ^ 2 = (k₁ - m * w ^ 2) / 2 * ε ^ 2 + (k - k₁) / 2 * don ^ 2 := by
  obtain ⟨U2, hcr⟩ := supersonic_crack_of_linear_force W hK hdon h hS hc hself hahead hbehind
  have hs := W.hs
  have hs4 : 0 < s / 4 := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℂ,
      Y = GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ Y1 : ℝ → ℂ,
      Y1 = GY1c k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f := ⟨_, rfl⟩
  obtain ⟨Z0, hZ0⟩ : ∃ Z0 : ℂ,
      Z0 = GZN k₁ (m * w ^ 2) kp 0 (k - k₁) (supN k₁ (m * w ^ 2) ζ₁ Lm) f 0 := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℂ,
      D0 = deriv (GZN k₁ (m * w ^ 2) kp 0 (k - k₁) (supN k₁ (m * w ^ 2) ζ₁ Lm) f) 0 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ η : ℝ, ‖Y η‖ ≤ C * Real.exp (-(s / 4) * η) ∧
      ‖Y1 η‖ ≤ C * Real.exp (-(s / 4) * η) := by
    rw [hY, hY1]
    exact ⟨_, fun η => (W.tipSolver hK).Yc_decay h hS hc (W.zpairS hK h hS hc) W.hV_upper η⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ η : ℝ, η ≤ 0 →
      ‖Y η - (Z0 * η + D0 * I)‖ ≤ C' * Real.exp (s / 4 * η) ∧
      ‖Y1 η - Z0‖ ≤ C' * Real.exp (s / 4 * η) := by
    rw [hY, hY1, hZ0, hD0]
    exact ⟨_, fun η hη =>
      (W.tipSolver hK).Yc_wake h hS hc (W.zpairS hK h hS hc) W.hV_upper η hη⟩
  rw [← hY, ← hY1] at hcr
  rw [← hY] at hbehind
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
  have hε : don ≤ Z0.re := by
    refine ge_of_tendsto hst ?_
    filter_upwards [eventually_lt_atBot ηs] with x hx
    exact hbehind x hx
  have hbal := biharmonic_uniform_wake_upper (r := -(Y 0).re) hdon hcr hU0 hU1 (by ring)
    hw0 hw1 hε
  refine ⟨_, _, U2, Z0.re, (D0 * I).re, hcr, hU0, hU1, hw0, hw1, hε, ?_⟩
  rw [← hbal]; ring

end LatticeFracture

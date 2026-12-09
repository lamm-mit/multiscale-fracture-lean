/-
# The wake of a forced pair, with a constant linear in the data

For a `ViscPair` (forced viscous chain, plus/minus pair `P`, `Nw`) the profile behind the
tip differs from the straight line `Nw 0 · η + Nw'(0) · i` by at most
`(wakeC/2) e^{(σ/4) η}`, where `wakeC` is an explicit linear expression in the bounds
`Nf`, `Cp`, `Cn` of the pair.  The contour identity uses a compactness bound, but the
final estimate is taken on the upper line `Im ξ = σ/4`, where everything is explicit.
-/
import LatticeFracture.WienerHopf.ViscPair
import LatticeFracture.WienerHopf.ViscWake

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Splitting off a double pole at the origin, with the coefficients named. -/
theorem pole_split0' {N : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hN : DifferentiableOn ℂ N S)
    (h0 : (0 : ℂ) ∈ S) :
    ∃ Ω : ℂ → ℂ, DifferentiableOn ℂ Ω S ∧ ∀ ξ : ℂ, ξ ≠ 0 →
      N ξ / ξ ^ 2 = Ω ξ + N 0 / ξ ^ 2 + deriv N 0 / ξ := by
  have hS0 : S ∈ 𝓝 (0 : ℂ) := hS.mem_nhds h0
  have h1 : DifferentiableOn ℂ (dslope N 0) S := (Complex.differentiableOn_dslope hS0).mpr hN
  have h2 : DifferentiableOn ℂ (dslope (dslope N 0) 0) S :=
    (Complex.differentiableOn_dslope hS0).mpr h1
  refine ⟨dslope (dslope N 0) 0, h2, fun ξ hξ => ?_⟩
  have e1 := mul_dslope N 0 ξ
  have e2 := mul_dslope (dslope N 0) 0 ξ
  rw [sub_zero] at e1 e2
  rw [dslope_same] at e2
  have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
  field_simp
  linear_combination -e1 - ξ * e2

theorem T0_closed {ξ : ℂ} (h0 : ξ ≠ 0) (hI : ξ + I ≠ 0) :
    T0 ξ = (2 * I * ξ - 1) / (ξ ^ 2 * (ξ + I) ^ 2) := by
  unfold T0
  field_simp
  linear_combination (1 : ℂ) * I_mul_I

theorem Tc0_closed {ξ : ℂ} (h0 : ξ ≠ 0) (hI : ξ + I ≠ 0) :
    Tc 0 ξ = -1 / (ξ * (ξ + I) ^ 2) := by
  unfold Tc
  simp only [ofReal_zero, sub_zero, zero_add]
  field_simp
  linear_combination (1 : ℂ) * I_mul_I

/-- The pole terms on an upper line, explicit bound. -/
theorem RhatF_upper (a α₁ : ℂ) {τ : ℝ} (hτ : 0 < τ) {ξ : ℂ} (him : ξ.im = τ) :
    ‖RhatF 1 a α₁ 0 0 ξ‖ * (1 + ‖ξ‖)
      ≤ ((‖a‖ * (2 + 1 / τ) + ‖α₁‖) * (1 + 1 / τ)) / (1 + ξ.re ^ 2) := by
  have hn : τ ≤ ‖ξ‖ := by
    have := Complex.abs_im_le_norm ξ
    rw [him, abs_of_pos hτ] at this; exact this
  have hn0 : 0 < ‖ξ‖ := by linarith
  have h0 : ξ ≠ 0 := norm_pos_iff.mp hn0
  have hsq : ‖ξ + I‖ ^ 2 = ξ.re ^ 2 + (ξ.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq0 : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hx : 1 + ξ.re ^ 2 ≤ ‖ξ + I‖ ^ 2 := by rw [hsq, him]; nlinarith
  have hx0 : 0 < 1 + ξ.re ^ 2 := by positivity
  have hI0 : 0 < ‖ξ + I‖ := by
    have : 0 < ‖ξ + I‖ ^ 2 := lt_of_lt_of_le hx0 hx
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at this; simp at this)
  have hI : ξ + I ≠ 0 := norm_pos_iff.mp hI0
  have hinv : 1 / ‖ξ‖ ≤ 1 / τ := one_div_le_one_div_of_le hτ hn
  have hinv0 : 0 < 1 / ‖ξ‖ := by positivity
  have e : RhatF 1 a α₁ 0 0 ξ = a * T0 ξ + α₁ * Tc 0 ξ := by unfold RhatF; ring
  have n0 : ‖T0 ξ‖ * (1 + ‖ξ‖) * (1 + ξ.re ^ 2) ≤ (2 + 1 / τ) * (1 + 1 / τ) := by
    rw [T0_closed h0 hI, norm_div, norm_mul, norm_pow, norm_pow]
    have hnum : ‖2 * I * ξ - 1‖ ≤ 2 * ‖ξ‖ + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I]; simp
    calc ‖2 * I * ξ - 1‖ / (‖ξ‖ ^ 2 * ‖ξ + I‖ ^ 2) * (1 + ‖ξ‖) * (1 + ξ.re ^ 2)
        ≤ (2 * ‖ξ‖ + 1) / (‖ξ‖ ^ 2 * ‖ξ + I‖ ^ 2) * (1 + ‖ξ‖) * ‖ξ + I‖ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hnum (by positivity)) (by positivity)) hx
            (by positivity) (by positivity)
      _ = (2 + 1 / ‖ξ‖) * (1 + 1 / ‖ξ‖) := by field_simp; ring
      _ ≤ (2 + 1 / τ) * (1 + 1 / τ) := by gcongr
  have n1 : ‖Tc 0 ξ‖ * (1 + ‖ξ‖) * (1 + ξ.re ^ 2) ≤ 1 + 1 / τ := by
    rw [Tc0_closed h0 hI, norm_div, norm_mul, norm_pow, norm_neg, norm_one]
    calc 1 / (‖ξ‖ * ‖ξ + I‖ ^ 2) * (1 + ‖ξ‖) * (1 + ξ.re ^ 2)
        ≤ 1 / (‖ξ‖ * ‖ξ + I‖ ^ 2) * (1 + ‖ξ‖) * ‖ξ + I‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 + 1 / ‖ξ‖ := by field_simp; ring
      _ ≤ 1 + 1 / τ := by gcongr
  rw [le_div_iff₀ hx0, e]
  have hle : ‖a * T0 ξ + α₁ * Tc 0 ξ‖ ≤ ‖a‖ * ‖T0 ξ‖ + ‖α₁‖ * ‖Tc 0 ξ‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
  have hfac : 0 ≤ (1 + ‖ξ‖) * (1 + ξ.re ^ 2) := by positivity
  calc ‖a * T0 ξ + α₁ * Tc 0 ξ‖ * (1 + ‖ξ‖) * (1 + ξ.re ^ 2)
      ≤ (‖a‖ * ‖T0 ξ‖ + ‖α₁‖ * ‖Tc 0 ξ‖) * ((1 + ‖ξ‖) * (1 + ξ.re ^ 2)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hle hfac
    _ = ‖a‖ * (‖T0 ξ‖ * (1 + ‖ξ‖) * (1 + ξ.re ^ 2))
          + ‖α₁‖ * (‖Tc 0 ξ‖ * (1 + ‖ξ‖) * (1 + ξ.re ^ 2)) := by ring
    _ ≤ ‖a‖ * ((2 + 1 / τ) * (1 + 1 / τ)) + ‖α₁‖ * (1 + 1 / τ) := by gcongr
    _ = (‖a‖ * (2 + 1 / τ) + ‖α₁‖) * (1 + 1 / τ) := by ring

/-- The constant of the wake estimate. -/
noncomputable def wakeC (kp σ ch Nf Cp Cn : ℝ) : ℝ :=
  2 * (Nf + kp * Cp) / ch + (Cn * (2 + 4 / σ) + Cn * (1 + 2 / σ)) * (1 + 4 / σ)

section

variable {k b kp c σ ch Nf Cp Cn : ℝ} {F P Nw : ℂ → ℂ}
  (G : ViscPair k b kp c σ ch F P Nw Nf Cp Cn)
include G

theorem ViscPair.Phi_eq {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ ≠ 0) :
    PhiG k b kp c F P ξ = P ξ + Nw ξ / ξ ^ 2 := by
  have h1 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have hC0 := G.hV_ne ξ h h0
  have he := G.eq ξ h
  unfold PhiG
  rw [div_eq_iff hC0, ← he]
  unfold gV
  rw [hV_eq]
  field_simp
  ring

theorem ViscPair.Nw_zero_le : ‖Nw 0‖ ≤ Cn := by
  have := G.N_bdd 0 (by simpa using G.hσ)
  simpa using this

theorem ViscPair.Nw_deriv_le : ‖deriv Nw 0‖ ≤ Cn * (1 + 2 / σ) := by
  have hσ := G.hσ
  have hR : (0 : ℝ) < σ / 2 := by linarith
  have hC := G.hCn
  have hmem : ∀ z : ℂ, ‖z‖ ≤ σ / 2 → z.im < σ := fun z hz => by
    have := (Complex.abs_im_le_norm z).trans hz
    linarith [(abs_le.mp this).2]
  have hd : DiffContOnCl ℂ Nw (Metric.ball (0 : ℂ) (σ / 2)) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball _ hR.ne'] at hz
    exact (G.N_diff z (hmem z (by simpa using hz))).differentiableWithinAt
  have hb : ∀ z ∈ Metric.sphere (0 : ℂ) (σ / 2), ‖Nw z‖ ≤ Cn * (σ / 2 + 1) := by
    intro z hz
    have hz' : ‖z‖ = σ / 2 := by simpa using hz
    have := G.N_bdd z (hmem z hz'.le)
    rwa [hz'] at this
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd hb
  refine this.trans (le_of_eq ?_)
  field_simp

theorem ViscPair.Phi_far {ξ : ℂ} (him : |ξ.im| ≤ σ / 2)
    (hre : 1 + 32 * k / b + 32 * c / b ≤ |ξ.re|) :
    ‖PhiG k b kp c F P ξ‖ ≤ (2 * (Nf + kp * Cp) / b) / |ξ.re| ^ 3 := by
  have hk := G.hk
  have hb := G.hb
  have hkp := G.hkp
  have hc := G.hc
  have hσ := G.hσ
  have hσh := G.hσh
  have h16 : 0 ≤ 32 * k / b := by positivity
  have h17 : 0 ≤ 32 * c / b := by positivity
  have hx1 : 1 ≤ |ξ.re| := by linarith
  have hx0 : 0 < |ξ.re| := by linarith
  have h1 : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
  have h2 : |ξ.re| ≤ ‖ξ + I‖ := abs_re_le_norm_add_I ξ
  have hfar : 32 * k ≤ b * ‖ξ‖ ^ 2 := by
    have h3 : 32 * k / b ≤ |ξ.re| := by linarith
    have h4 : 32 * k ≤ b * |ξ.re| := by
      rw [div_le_iff₀ hb] at h3; linarith
    have h5 : |ξ.re| ≤ ‖ξ‖ ^ 2 := by nlinarith
    nlinarith
  have hfar2 : 32 * c ≤ b * ‖ξ‖ := by
    have h3 : 32 * c / b ≤ |ξ.re| := by linarith
    have h4 : 32 * c ≤ b * |ξ.re| := by
      rw [div_le_iff₀ hb] at h3; linarith
    nlinarith
  have hlow := hV_lower hk hb hc.le (ξ := ξ) (by linarith) hfar hfar2
  have hin : |ξ.im| < σ := lt_of_le_of_lt him (by linarith)
  have hN : 0 ≤ Nf + kp * Cp := add_nonneg G.hNf (mul_nonneg hkp.le G.hCp)
  have hnum : ‖F ξ - kp * P ξ‖ ≤ (Nf + kp * Cp) / |ξ.re| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg hkp.le, add_div, mul_div_assoc]
    have hF := (G.F_bdd ξ hin).trans (div_le_div_of_nonneg_left G.hNf hx0 h2)
    have hP := (G.P_bdd ξ (abs_lt.mp hin).1).trans (div_le_div_of_nonneg_left G.hCp hx0 h2)
    exact add_le_add hF (mul_le_mul_of_nonneg_left hP hkp.le)
  have hlow' : b / 2 * |ξ.re| ^ 2 ≤ ‖hV k b c ξ‖ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le h1 2) (by positivity)) hlow
  unfold PhiG
  rw [norm_div]
  calc ‖F ξ - kp * P ξ‖ / ‖hV k b c ξ‖ ≤ ((Nf + kp * Cp) / |ξ.re|) / (b / 2 * |ξ.re| ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hlow'
    _ = (2 * (Nf + kp * Cp) / b) / |ξ.re| ^ 3 := by field_simp

/-- `Φ` on the upper line. -/
theorem ViscPair.Phi_upper
    (hup : ∀ x : ℝ, ch * (1 + x ^ 2) ≤ ‖hV k b c ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I)‖) (x : ℝ) :
    ‖PhiG k b kp c F P ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I)‖
      * (1 + ‖(x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I‖) ≤ (2 * (Nf + kp * Cp) / ch) / (1 + x ^ 2) := by
  have hσ := G.hσ
  have hch := G.hch
  have hlow := hup x
  set ξ : ℂ := (x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I with hξ
  have him : ξ.im = σ / 4 := line_im x (σ / 4)
  have hm1 : |ξ.im| < σ := by rw [him, abs_of_pos (by linarith)]; linarith
  have hsq : ‖ξ + I‖ ^ 2 = ξ.re ^ 2 + (ξ.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq0 : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : 1 ≤ ‖ξ + I‖ := by
    have : (1 : ℝ) ^ 2 ≤ ‖ξ + I‖ ^ 2 := by rw [hsq, him]; nlinarith
    exact (abs_le_of_sq_le_sq' this (norm_nonneg _)).2 |> fun h => by simpa using h
  have h2 : ‖ξ‖ ≤ ‖ξ + I‖ := by
    have : ‖ξ‖ ^ 2 ≤ ‖ξ + I‖ ^ 2 := by rw [hsq, hsq0, him]; nlinarith
    exact (abs_le_of_sq_le_sq' this (norm_nonneg _)).2
  have hnum : ‖F ξ - kp * P ξ‖ ≤ (Nf + kp * Cp) / ‖ξ + I‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg G.hkp.le, add_div, mul_div_assoc]
    exact add_le_add (G.F_bdd ξ hm1)
      (mul_le_mul_of_nonneg_left (G.P_bdd ξ (abs_lt.mp hm1).1) G.hkp.le)
  have hN : 0 ≤ Nf + kp * Cp := add_nonneg G.hNf (mul_nonneg G.hkp.le G.hCp)
  have hx : 0 < 1 + x ^ 2 := by positivity
  unfold PhiG
  rw [norm_div, div_mul_eq_mul_div, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hlow) hx]
  calc ‖F ξ - kp * P ξ‖ * (1 + ‖ξ‖) * (1 + x ^ 2)
      ≤ (Nf + kp * Cp) / ‖ξ + I‖ * (2 * ‖ξ + I‖) * (1 + x ^ 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hnum (by linarith) (by positivity)
          (by positivity)) hx.le
    _ = 2 * (Nf + kp * Cp) / ch * (ch * (1 + x ^ 2)) := by field_simp
    _ ≤ 2 * (Nf + kp * Cp) / ch * ‖hV k b c ξ‖ :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

set_option maxHeartbeats 2000000 in
/-- **The wake of a forced pair is flat**, with a constant linear in the data. -/
theorem ViscPair.wake
    (hup : ∀ x : ℝ, ch * (1 + x ^ 2) ≤ ‖hV k b c ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I)‖) :
    ∀ η : ℝ, η ≤ 0 →
    ‖UcG k b kp c σ F P η - (Nw 0 * η + deriv Nw 0 * I)‖
      ≤ wakeC kp σ ch Nf Cp Cn / 2 * Real.exp (σ / 4 * η) ∧
    ‖U1cG k b kp c σ F P η - Nw 0‖ ≤ wakeC kp σ ch Nf Cp Cn / 2 * Real.exp (σ / 4 * η) := by
  have hσ := G.hσ
  have hσh := G.hσh
  have hk := G.hk
  have hb := G.hb
  have hc := G.hc
  have hSo : IsOpen {ξ : ℂ | ξ.im < σ} := isOpen_lt continuous_im continuous_const
  have hmem0 : (0 : ℂ) ∈ {ξ : ℂ | ξ.im < σ} := by
    show (0 : ℂ).im < σ
    simpa using hσ
  have hNd : DifferentiableOn ℂ Nw {ξ : ℂ | ξ.im < σ} := fun ξ hξ =>
    (G.N_diff ξ hξ).differentiableWithinAt
  obtain ⟨Ω, hΩ, hsplit⟩ := pole_split0' hSo hNd hmem0
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = Nw 0 := ⟨_, rfl⟩
  obtain ⟨α₁, hα⟩ : ∃ α₁ : ℂ, α₁ = deriv Nw 0 := ⟨_, rfl⟩
  have han : ‖a‖ ≤ Cn := by rw [ha]; exact G.Nw_zero_le
  have hαn : ‖α₁‖ ≤ Cn * (1 + 2 / σ) := by rw [hα]; exact G.Nw_deriv_le
  rw [← ha, ← hα] at hsplit ⊢
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℂ → ℂ, Ψ = fun ξ => P ξ + Ω ξ + SregF 1 a α₁ 0 0 ξ := ⟨_, rfl⟩
  have hlt4 : ∀ ξ : ℂ, |ξ.im| ≤ σ / 4 → |ξ.im| < σ := fun ξ h => lt_of_le_of_lt h (by linarith)
  have hΨd : ∀ ξ : ℂ, |ξ.im| < σ → DifferentiableAt ℂ Ψ ξ := by
    intro ξ h
    have h1 := abs_lt.mp h
    have hI : ξ + I ≠ 0 := by
      have := half_le_norm_add_I (ξ := ξ) (by linarith)
      exact norm_pos_iff.mp (by linarith)
    rw [hΨ]
    exact ((G.Up_differentiableAt h1.1).add (hΩ.differentiableAt (hSo.mem_nhds h1.2))).add
      (SregF_differentiableAt 1 a α₁ 0 0 hI)
  have hPhi : ∀ ξ : ℂ, |ξ.im| < σ → ξ ≠ 0 →
      PhiG k b kp c F P ξ = Ψ ξ + RhatF 1 a α₁ 0 0 ξ := by
    intro ξ h h0
    rw [G.Phi_eq h h0, hsplit ξ h0, hΨ]
    have := poles_eq 1 a α₁ 0 0 ξ
    beta_reduce
    linear_combination this
  have hne1 : ∀ ξ : ℂ, ξ.im ≠ 0 → ξ ≠ 0 := fun ξ him h => by rw [h] at him; simp at him
  have hne2 : ∀ ξ : ℂ, 1 ≤ |ξ.re| → ξ ≠ 0 := fun ξ hlt h => by
    rw [h] at hlt; simp at hlt; linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = max (1 + 32 * k / b + 32 * c / b) 3 := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]; exact le_trans (by norm_num) (le_max_right _ _)
  have hfar : ∀ ξ : ℂ, |ξ.im| ≤ σ / 4 → X ≤ |ξ.re| → ‖Ψ ξ‖
      ≤ (2 * (Nf + kp * Cp) / b
        + (4 * ‖a‖ + 2 * ‖α₁‖ + 2 * (|(1 : ℝ)| + 1) ^ 2 * (‖(0 : ℂ)‖ + ‖(0 : ℂ)‖))) / |ξ.re| ^ 3 := by
    intro ξ him hre
    have hre1 : 1 + 32 * k / b + 32 * c / b ≤ |ξ.re| := by
      rw [hX] at hre; exact (le_max_left _ _).trans hre
    have hre2 : 2 * |(1 : ℝ)| + 1 ≤ |ξ.re| := by
      rw [hX] at hre
      have := (le_max_right (1 + 32 * k / b + 32 * c / b) 3).trans hre
      rw [abs_one]; linarith
    have n0 := hne2 ξ (by rw [abs_one] at hre2; linarith)
    have hP := hPhi ξ (hlt4 ξ him) n0
    have e : Ψ ξ = PhiG k b kp c F P ξ - RhatF 1 a α₁ 0 0 ξ := by rw [hP]; ring
    rw [e]
    have t1 := G.Phi_far (ξ := ξ) (by linarith) hre1
    have t2 := RhatF_far 1 a α₁ 0 0 (ξ := ξ) (by linarith) hre2
    have := norm_sub_le (PhiG k b kp c F P ξ) (RhatF 1 a α₁ 0 0 ξ)
    rw [add_div]; linarith
  obtain ⟨K', hK'⟩ := strip_bound_of_far (τ := σ / 4) (by linarith) (by linarith) hX1
    (fun ξ h => (hΨd ξ (hlt4 ξ h)).continuousAt) hfar
  have hb1 : ∀ ξ : ℂ, |ξ.im| ≤ σ / 4 → ‖Ψ ξ‖ ≤ K' / (1 + ξ.re ^ 2) := fun ξ h =>
    le_trans (le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg ξ])) (hK' ξ h)
  have hb2 : ∀ ξ : ℂ, |ξ.im| ≤ σ / 4 → ‖-(I * ξ) * Ψ ξ‖ ≤ K' / (1 + ξ.re ^ 2) := by
    intro ξ h
    have e : ‖-(I * ξ) * Ψ ξ‖ = ‖Ψ ξ‖ * ‖ξ‖ := by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, mul_comm]
    rw [e]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)) (hK' ξ h)
  have hτ : (0 : ℝ) < σ / 4 := by linarith
  obtain ⟨L1, S1⟩ := strip_shift hτ (fun ξ h => hΨd ξ (hlt4 ξ h)) hb1
  obtain ⟨L2, S2⟩ := strip_shift (Ψ := fun ξ => -(I * ξ) * Ψ ξ) hτ
    (fun ξ h => (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => -(I * ξ)) ξ).mul
      (hΨd ξ (hlt4 ξ h))) hb2
  -- the explicit bound on the upper line
  obtain ⟨Kw, hKw⟩ : ∃ Kw : ℝ, Kw = wakeC kp σ ch Nf Cp Cn := ⟨_, rfl⟩
  have hupper : ∀ x : ℝ, ‖Ψ ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I)‖
      * (1 + ‖(x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I‖) ≤ Kw / (1 + x ^ 2) := by
    intro x
    have hx : 0 < 1 + x ^ 2 := by positivity
    have him : ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I).im = σ / 4 := line_im x (σ / 4)
    have hre : ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I).re = x := line_re x (σ / 4)
    have hin : |((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I).im| < σ := by
      rw [him, abs_of_pos hτ]; linarith
    have hne : (x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I ≠ 0 := hne1 _ (by rw [him]; exact hτ.ne')
    have t1 := G.Phi_upper hup x
    have t2 := RhatF_upper a α₁ hτ him
    rw [hre] at t2
    have e := hPhi _ hin hne
    set ξ : ℂ := (x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I with hξ
    have e' : Ψ ξ = PhiG k b kp c F P ξ - RhatF 1 a α₁ 0 0 ξ := by rw [e]; ring
    have h4 : (1 : ℝ) / (σ / 4) = 4 / σ := by field_simp
    rw [h4] at t2
    have hσ4 : 0 < 4 / σ := by positivity
    have hσ2 : 0 < 2 / σ := by positivity
    have t3 : (‖a‖ * (2 + 4 / σ) + ‖α₁‖) * (1 + 4 / σ)
        ≤ (Cn * (2 + 4 / σ) + Cn * (1 + 2 / σ)) * (1 + 4 / σ) := by gcongr
    have hsum : ‖Ψ ξ‖ * (1 + ‖ξ‖)
        ≤ ‖PhiG k b kp c F P ξ‖ * (1 + ‖ξ‖) + ‖RhatF 1 a α₁ 0 0 ξ‖ * (1 + ‖ξ‖) := by
      rw [e', ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
    refine hsum.trans ?_
    rw [hKw]; unfold wakeC
    rw [add_div]
    exact add_le_add t1 (t2.trans (div_le_div_of_nonneg_right t3 hx.le))
  have hΨc : Continuous fun x : ℝ => Ψ ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I) :=
    line_continuous fun ξ hξ => hΨd ξ (by rw [hξ, abs_of_pos hτ]; linarith)
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I := by fun_prop
  have U1 : LineBdd Ψ (σ / 4) Kw := ⟨hΨc, fun x => by
    refine le_trans ?_ (hupper x)
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I)])⟩
  have U2 : LineBdd (fun ξ => -(I * ξ) * Ψ ξ) (σ / 4) Kw :=
    ⟨(continuous_const.mul hl).neg.mul hΨc, fun x => by
      refine le_trans ?_ (hupper x)
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)⟩
  have hline : ∀ x : ℝ, PhiG k b kp c F P ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = Ψ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
        + RhatF 1 a α₁ 0 0 ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
    intro x
    obtain ⟨h1, h2, -⟩ := G.line_mem x
    exact hPhi _ h1 (hne1 _ h2)
  obtain ⟨hP, hP1, -⟩ := G.lineBdd_Phi
  have LR : LineBdd (RhatF 1 a α₁ 0 0) (-(σ / 4)) (phiC kp σ ch Nf Cp + ‖(-1 : ℂ)‖ * K') :=
    (hP.add (L1.const_mul (-1))).congr fun x => by
      beta_reduce; rw [hline x]; ring
  have LR1 : LineBdd (fun ξ => -(I * ξ) * RhatF 1 a α₁ 0 0 ξ) (-(σ / 4))
      (phiC kp σ ch Nf Cp + ‖(-1 : ℂ)‖ * K') :=
    (hP1.add (L2.const_mul (-1))).congr fun x => by
      beta_reduce; rw [hline x]; ring
  have hy : (-1 : ℝ) < -(σ / 4) := by linarith
  have hy0 : -(σ / 4) < 0 := by linarith
  have hF : ∀ η : ℝ, FwF 1 a α₁ 0 0 η = invT (RhatF 1 a α₁ 0 0) (-(σ / 4)) η :=
    line_inversion (FwF_continuous 1 a α₁ 0 0) (FwF_integrable 1 a α₁ 0 0 hy hy0)
      (FwF_transform 1 a α₁ 0 0 hy hy0) LR
  have hU : ∀ η : ℝ, UcG k b kp c σ F P η = invT Ψ (σ / 4) η + FwF 1 a α₁ 0 0 η := by
    intro η
    rw [hF η, ← (S1 η).1, ← invT_add L1 LR]
    unfold UcG
    exact invT_congr hline η
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ,
      D = invT (fun ξ => -(I * ξ) * RhatF 1 a α₁ 0 0 ξ) (-(σ / 4)) := ⟨_, rfl⟩
  have hU1 : ∀ η : ℝ, U1cG k b kp c σ F P η
      = invT (fun ξ => -(I * ξ) * Ψ ξ) (σ / 4) η + D η := by
    intro η
    rw [hD, ← (S2 η).1, ← invT_add L2 LR1]
    unfold U1cG
    exact invT_congr (fun x => by beta_reduce; rw [hline x]; ring) η
  have hFd : ∀ η : ℝ, HasDerivAt (FwF 1 a α₁ 0 0) (D η) η := by
    intro η
    have h := invT_hasDerivAt LR LR1 η
    have e : FwF 1 a α₁ 0 0 = invT (RhatF 1 a α₁ 0 0) (-(σ / 4)) := funext hF
    rw [e, hD]; exact h
  obtain ⟨Wc, hWc⟩ : ∃ Wc : ℝ → ℂ, Wc = fun η : ℝ => a * (η : ℂ) + α₁ * I := ⟨_, rfl⟩
  have hWd : ∀ η : ℝ, HasDerivAt Wc a η := by
    intro η
    have ha1 : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a η := by
      have := ((hasDerivAt_id (η : ℂ)).const_mul a).comp_ofReal
      simpa using this
    rw [hWc]
    exact ha1.add_const (α₁ * I)
  have hFnp : ∀ s : ℝ, s ≤ 0 → FwF 1 a α₁ 0 0 s = a * (s : ℂ) + α₁ * I := by
    intro s hs
    rw [FwF_nonpos 1 a α₁ 0 0 hs]; ring
  have hD_eq : ∀ η : ℝ, η < 0 → D η = a := by
    intro η hη
    have hev : Wc =ᶠ[𝓝 η] FwF 1 a α₁ 0 0 := by
      filter_upwards [Iio_mem_nhds hη] with s hs
      rw [hWc]
      exact (hFnp s (le_of_lt hs)).symm
    exact ((hFd η).congr_of_eventuallyEq hev).unique (hWd η)
  have hDc : Continuous D := by rw [hD]; exact invT_continuous LR1
  have hD0 : ∀ η : ℝ, η ≤ 0 → D η = a := by
    have hcl : EqOn D (fun _ => a) (closure (Iio 0)) :=
      EqOn.closure (fun η hη => hD_eq η hη) hDc continuous_const
    rw [closure_Iio] at hcl
    exact fun η hη => hcl hη
  intro η hη
  rw [← hKw]
  refine ⟨?_, ?_⟩
  · have e : UcG k b kp c σ F P η - (a * (η : ℂ) + α₁ * I) = invT Ψ (σ / 4) η := by
      rw [hU η, hFnp η hη]; ring
    rw [e]; exact invT_norm_le U1 η
  · have e : U1cG k b kp c σ F P η - a = invT (fun ξ => -(I * ξ) * Ψ ξ) (σ / 4) η := by
      rw [hU1 η, hD0 η hη]; ring
    rw [e]; exact invT_norm_le U2 η

end

end LatticeFracture

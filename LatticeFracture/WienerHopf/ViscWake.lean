/-
# The wake of the viscous chain is flat

Behind the tip the profile of the viscous chain differs from the straight line
`a η + α₁ i`, `a = -k_p/(k - b)`, by at most `C e^{(σ/4) η}`, and its derivative from `a`:
the transform has only the double pole at the origin on the strip, so no lattice wave
survives.  (Compare `WHData.wake`, where the poles `±ξ₁` leave a wave.)
-/
import LatticeFracture.WienerHopf.ViscSolutionEq
import LatticeFracture.WienerHopf.WakeEstimate

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Splitting off a double pole at the origin. -/
theorem pole_split0 {N : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hN : DifferentiableOn ℂ N S)
    (h0 : (0 : ℂ) ∈ S) :
    ∃ (Ω : ℂ → ℂ) (α₁ : ℂ), DifferentiableOn ℂ Ω S ∧ ∀ ξ : ℂ, ξ ≠ 0 →
      N ξ / ξ ^ 2 = Ω ξ + N 0 / ξ ^ 2 + α₁ / ξ := by
  have hS0 : S ∈ 𝓝 (0 : ℂ) := hS.mem_nhds h0
  have h1 : DifferentiableOn ℂ (dslope N 0) S := (Complex.differentiableOn_dslope hS0).mpr hN
  have h2 : DifferentiableOn ℂ (dslope (dslope N 0) 0) S :=
    (Complex.differentiableOn_dslope hS0).mpr h1
  refine ⟨dslope (dslope N 0) 0, dslope N 0 0, h2, fun ξ hξ => ?_⟩
  have e1 := mul_dslope N 0 ξ
  have e2 := mul_dslope (dslope N 0) 0 ξ
  rw [sub_zero] at e1 e2
  have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
  field_simp
  linear_combination -e1 - ξ * e2

/-- Numerator of the transform behind the tip, viscous chain. -/
noncomputable def NwV (Lp Lm : ℂ → ℂ) (ξ : ℂ) : ℂ := -(cN Lp * (ξ - I) * cexp (Lm ξ))

section

variable {k b kp c σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : ViscWH k b kp c σ B Lp Lm)
include W

theorem ViscWH.Phi_eq {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ ≠ 0) :
    PhiV k b kp c Lp ξ = Up Lp ξ + NwV Lp Lm ξ / ξ ^ 2 := by
  have hhalf : -(1 / 2) ≤ ξ.im := by linarith [W.hσh, (abs_lt.mp h).1]
  have hI := W.add_I_ne_zero hhalf
  have hC0 := W.hV_ne_zero h h0
  have hep := Complex.exp_ne_zero (Lp ξ)
  have e1 : PhiV k b kp c Lp ξ - Up Lp ξ = -(Up Lp ξ * gV k b kp c ξ) / hV k b c ξ := by
    unfold PhiV gV; field_simp; ring
  have hsp := W.split_eq h h0 (cN Lp)
  rw [← sub_eq_iff_eq_add', e1]
  unfold Up NwV
  rw [neg_div, neg_div, neg_inj, div_eq_iff hC0, mul_comm (cN Lp / ((ξ + I) * cexp (Lp ξ))),
    hsp]
  ring

theorem ViscWH.NwV_differentiableOn : DifferentiableOn ℂ (NwV Lp Lm) {ξ : ℂ | ξ.im < σ} := by
  intro ξ hξ
  have hLm : DifferentiableAt ℂ (fun ξ => cexp (Lm ξ)) ξ := (W.Lm_diff ξ hξ).cexp
  have hp : DifferentiableAt ℂ (fun ξ : ℂ => cN Lp * (ξ - I)) ξ := by fun_prop
  unfold NwV
  exact ((hp.mul hLm).fun_neg).differentiableWithinAt

theorem ViscWH.NwV_zero : NwV Lp Lm 0 = -((kp : ℂ) / ((k : ℂ) - b)) := by
  have hkb : (k : ℂ) - b ≠ 0 := by
    rw [← ofReal_sub, ofReal_ne_zero]; linarith [W.vd.hbk]
  obtain ⟨-, hfac⟩ := W.fac 0 (by simpa using W.hσ)
  unfold gV at hfac
  rw [hV_eq, qV_zero] at hfac
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    zero_add, mul_one] at hfac
  unfold NwV cN
  rw [zero_sub, neg_eq_iff_eq_neg, neg_neg, eq_div_iff hkb]
  linear_combination (-(cexp (Lp 0) * cexp (Lm 0) * ((k : ℂ) - b))) * I_mul_I - hfac

theorem ViscWH.Phi_far {ξ : ℂ} (him : |ξ.im| ≤ σ / 2)
    (hre : 1 + 32 * k / b + 32 * c / b ≤ |ξ.re|) :
    ‖PhiV k b kp c Lp ξ‖ ≤ (2 * kp * (Real.exp B * Real.exp B) / b) / |ξ.re| ^ 3 := by
  have hk := W.vd.hk
  have hb := W.vd.hb
  have hkp := W.vd.hkp
  have hc := W.vd.hc
  have hσ := W.hσ
  have hσh := W.hσh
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
  have hup := W.Up_bdd (ξ := ξ) (by linarith [(abs_le.mp him).1])
  set E : ℝ := Real.exp B * Real.exp B with hE
  have hE0 : 0 < E := by positivity
  have hup' : ‖Up Lp ξ‖ ≤ E / |ξ.re| := hup.trans (div_le_div_of_nonneg_left hE0.le hx0 h2)
  have hlow' : b / 2 * |ξ.re| ^ 2 ≤ ‖hV k b c ξ‖ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le h1 2) (by positivity)) hlow
  unfold PhiV
  rw [norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg hkp.le]
  calc kp * ‖Up Lp ξ‖ / ‖hV k b c ξ‖ ≤ kp * (E / |ξ.re|) / (b / 2 * |ξ.re| ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hup' hkp.le) (by positivity) hlow'
    _ = (2 * kp * E / b) / |ξ.re| ^ 3 := by field_simp

set_option maxHeartbeats 2000000 in
/-- **The wake behind the tip is flat** (complex form). -/
theorem ViscWH.wake : ∃ (α₁ : ℂ) (C : ℝ), ∀ η : ℝ, η ≤ 0 →
    ‖UcV k b kp c σ Lp η - (((-(kp / (k - b)) : ℝ) : ℂ) * η + α₁ * I)‖
      ≤ C * Real.exp (σ / 4 * η) ∧
    ‖U1cV k b kp c σ Lp η - ((-(kp / (k - b)) : ℝ) : ℂ)‖ ≤ C * Real.exp (σ / 4 * η) := by
  have hσ := W.hσ
  have hσh := W.hσh
  have hSo : IsOpen {ξ : ℂ | ξ.im < σ} := isOpen_lt continuous_im continuous_const
  have hmem0 : (0 : ℂ) ∈ {ξ : ℂ | ξ.im < σ} := by
    show (0 : ℂ).im < σ
    simpa using hσ
  obtain ⟨Ω, α₁, hΩ, hsplit⟩ := pole_split0 hSo W.NwV_differentiableOn hmem0
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = NwV Lp Lm 0 := ⟨_, rfl⟩
  rw [← ha] at hsplit
  have ha' : ((-(kp / (k - b)) : ℝ) : ℂ) = a := by
    rw [ha, W.NwV_zero]; push_cast; ring
  rw [ha']
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℂ → ℂ, Ψ = fun ξ => Up Lp ξ + Ω ξ + SregF 1 a α₁ 0 0 ξ := ⟨_, rfl⟩
  have hlt4 : ∀ ξ : ℂ, |ξ.im| ≤ σ / 4 → |ξ.im| < σ := fun ξ h => lt_of_le_of_lt h (by linarith)
  have hΨd : ∀ ξ : ℂ, |ξ.im| < σ → DifferentiableAt ℂ Ψ ξ := by
    intro ξ h
    have h1 := abs_lt.mp h
    have hI : ξ + I ≠ 0 := W.add_I_ne_zero (by linarith)
    rw [hΨ]
    exact ((W.Up_differentiableAt h1.1).add (hΩ.differentiableAt (hSo.mem_nhds h1.2))).add
      (SregF_differentiableAt 1 a α₁ 0 0 hI)
  have hPhi : ∀ ξ : ℂ, |ξ.im| < σ → ξ ≠ 0 →
      PhiV k b kp c Lp ξ = Ψ ξ + RhatF 1 a α₁ 0 0 ξ := by
    intro ξ h h0
    rw [W.Phi_eq h h0, hsplit ξ h0, hΨ]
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
      ≤ (2 * kp * (Real.exp B * Real.exp B) / b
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
    have e : Ψ ξ = PhiV k b kp c Lp ξ - RhatF 1 a α₁ 0 0 ξ := by rw [hP]; ring
    rw [e]
    have t1 := W.Phi_far (ξ := ξ) (by linarith) hre1
    have t2 := RhatF_far 1 a α₁ 0 0 (ξ := ξ) (by linarith) hre2
    have := norm_sub_le (PhiV k b kp c Lp ξ) (RhatF 1 a α₁ 0 0 ξ)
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
  have hline : ∀ x : ℝ, PhiV k b kp c Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = Ψ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
        + RhatF 1 a α₁ 0 0 ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
    intro x
    obtain ⟨h1, h2, -⟩ := W.line_mem x
    exact hPhi _ h1 (hne1 _ h2)
  obtain ⟨CΦ, hP, hP1, -⟩ := W.lineBdd_Phi
  have LR : LineBdd (RhatF 1 a α₁ 0 0) (-(σ / 4)) (CΦ + ‖(-1 : ℂ)‖ * K') :=
    (hP.add (L1.const_mul (-1))).congr fun x => by
      beta_reduce; rw [hline x]; ring
  have LR1 : LineBdd (fun ξ => -(I * ξ) * RhatF 1 a α₁ 0 0 ξ) (-(σ / 4))
      (CΦ + ‖(-1 : ℂ)‖ * K') :=
    (hP1.add (L2.const_mul (-1))).congr fun x => by
      beta_reduce; rw [hline x]; ring
  have hy : (-1 : ℝ) < -(σ / 4) := by linarith
  have hy0 : -(σ / 4) < 0 := by linarith
  have hF : ∀ η : ℝ, FwF 1 a α₁ 0 0 η = invT (RhatF 1 a α₁ 0 0) (-(σ / 4)) η :=
    line_inversion (FwF_continuous 1 a α₁ 0 0) (FwF_integrable 1 a α₁ 0 0 hy hy0)
      (FwF_transform 1 a α₁ 0 0 hy hy0) LR
  have hU : ∀ η : ℝ, UcV k b kp c σ Lp η = invT Ψ (σ / 4) η + FwF 1 a α₁ 0 0 η := by
    intro η
    rw [hF η, ← (S1 η).1, ← invT_add L1 LR]
    unfold UcV
    exact invT_congr hline η
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ,
      D = invT (fun ξ => -(I * ξ) * RhatF 1 a α₁ 0 0 ξ) (-(σ / 4)) := ⟨_, rfl⟩
  have hU1 : ∀ η : ℝ, U1cV k b kp c σ Lp η
      = invT (fun ξ => -(I * ξ) * Ψ ξ) (σ / 4) η + D η := by
    intro η
    rw [hD, ← (S2 η).1, ← invT_add L2 LR1]
    unfold U1cV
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
  refine ⟨α₁, K' / 2, fun η hη => ⟨?_, ?_⟩⟩
  · have e : UcV k b kp c σ Lp η - (a * (η : ℂ) + α₁ * I) = invT Ψ (σ / 4) η := by
      rw [hU η, hFnp η hη]; ring
    rw [e]; exact (S1 η).2
  · have e : U1cV k b kp c σ Lp η - a = invT (fun ξ => -(I * ξ) * Ψ ξ) (σ / 4) η := by
      rw [hU1 η, hD0 η hη]; ring
    rw [e]; exact (S2 η).2

end

end LatticeFracture

/-
# The wake estimate for the constructed profile

`WHData.wake`: behind the tip the complex profile `UcF` and its derivative differ from
`a η + α₁ i + β₁ i e^{-iξ₁η} + β₂ i e^{iξ₁η}` and its derivative by at most
`C e^{(σ/4) η}`, with `a = -k_p/(k - b)`.
-/
import LatticeFracture.WienerHopf.WakeBehind

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Numerator of the transform behind the tip. -/
noncomputable def NwF (ζ₁ : ℝ) (Lp Lm : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  -(cN Lp * (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * (ξ - I) * cexp (Lm ξ))

theorem hasDerivAt_cexp_line (c : ℂ) (η : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (-(I * c * s))) (-(I * c) * cexp (-(I * c * η))) η := by
  have h1 : HasDerivAt (fun z : ℂ => -(I * c * z)) (-(I * c)) (η : ℂ) := by
    have := (hasDerivAt_id (η : ℂ)).const_mul (-(I * c))
    simp only [mul_one] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp
  have h2 := h1.cexp
  have h3 := h2.comp_ofReal
  exact h3.congr_deriv (mul_comm _ _)

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

theorem WHData.Phi_eq {ξ : ℂ} (h : |ξ.im| < σ) (h0 : ξ ≠ 0) (h1 : ξ ≠ ξ₁) (h2 : ξ ≠ -(ξ₁ : ℂ)) :
    Phi k b kp Lp ξ = Up Lp ξ + NwF ζ₁ Lp Lm ξ / (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) := by
  have hhalf : -(1 / 2) ≤ ξ.im := by linarith [W.hσh, (abs_lt.mp h).1]
  have hI := W.add_I_ne_zero hhalf
  have n1 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have n2 : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 ≠ 0 := by
    have : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 = (ξ - ξ₁) * (ξ + ξ₁) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (fun h' => h2 (eq_neg_of_add_eq_zero_left h'))
  obtain ⟨hH, hfac⟩ := W.fac ξ h
  have hCf := W.kd.hC_factor ξ
  have hGf := W.kd.gC_factor ξ
  have hC0 : hC k b ξ ≠ 0 := by rw [hCf]; exact mul_ne_zero (mul_ne_zero n1 n2) hH
  have hep := Complex.exp_ne_zero (Lp ξ)
  unfold gC at hGf
  have e1 : Phi k b kp Lp ξ - Up Lp ξ = -(Up Lp ξ * ((kp : ℂ) + hC k b ξ)) / hC k b ξ := by
    unfold Phi; field_simp; ring
  rw [← sub_eq_iff_eq_add', e1, hGf, hfac, hCf]
  unfold Up NwF
  have e2 : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by
    have : (ξ + I) * (ξ - I) = ξ ^ 2 - I ^ 2 := by ring
    rw [this, I_sq]; ring
  rw [e2]
  field_simp

theorem WHData.NwF_differentiableOn :
    DifferentiableOn ℂ (NwF ζ₁ Lp Lm) {ξ : ℂ | ξ.im < σ} := by
  intro ξ hξ
  have hLm : DifferentiableAt ℂ (fun ξ => cexp (Lm ξ)) ξ := (W.Lm_diff ξ hξ).cexp
  have hp : DifferentiableAt ℂ (fun ξ : ℂ => cN Lp * (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * (ξ - I)) ξ := by
    fun_prop
  unfold NwF
  exact ((hp.mul hLm).fun_neg).differentiableWithinAt

theorem WHData.NwF_zero : NwF ζ₁ Lp Lm 0 = (kp : ℂ) * (ξ₁ : ℂ) ^ 2 / ((k : ℂ) - b) := by
  have hkb : (k : ℂ) - b ≠ 0 := by
    rw [← ofReal_sub, ofReal_ne_zero]; linarith [W.kd.hbk]
  obtain ⟨-, hfac⟩ := W.fac 0 (by simpa using W.hσ)
  have hG := W.kd.gC_factor 0
  have hq := W.kd.qF_factor 0
  rw [qF_zero] at hq
  unfold gC hC at hG
  simp only [Complex.cos_zero, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, zero_sub] at hG hq hfac
  rw [eq_div_iff hkb]
  unfold NwF cN
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
  linear_combination (-((ζ₁ : ℂ) ^ 2 * cexp (Lp 0) * cexp (Lm 0) * ((k : ℂ) - b))) * I_mul_I
    + ((ζ₁ : ℂ) ^ 2 * cexp (Lp 0) * cexp (Lm 0)) * hq - (ξ₁ : ℂ) ^ 2 * hG
    + ((ξ₁ : ℂ) ^ 2 * (ζ₁ : ℂ) ^ 2) * hfac

theorem WHData.Phi_far {ξ : ℂ} (him : |ξ.im| ≤ σ / 2) (hre : 1 + 16 * k / b ≤ |ξ.re|) :
    ‖Phi k b kp Lp ξ‖ ≤ (2 * kp * (Real.exp B * Real.exp B) / b) / |ξ.re| ^ 3 := by
  have hk := W.kd.hk
  have hb := W.kd.hb
  have hkp := W.kd.hkp
  have hσ := W.hσ
  have hσh := W.hσh
  have h16 : 0 ≤ 16 * k / b := by positivity
  have hx1 : 1 ≤ |ξ.re| := by linarith
  have hx0 : 0 < |ξ.re| := by linarith
  have h1 : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
  have h2 : |ξ.re| ≤ ‖ξ + I‖ := abs_re_le_norm_add_I ξ
  have hfar : 16 * k ≤ b * ‖ξ‖ ^ 2 := by
    have h3 : 16 * k / b ≤ |ξ.re| := by linarith
    have h4 : 16 * k ≤ b * |ξ.re| := by
      rw [div_le_iff₀ hb] at h3; linarith
    have h5 : |ξ.re| ≤ ‖ξ‖ ^ 2 := by nlinarith
    nlinarith
  have hlow := hC_lower hk hb (ξ := ξ) (by linarith) hfar
  have hup := W.Up_bdd (ξ := ξ) (by linarith [(abs_le.mp him).1])
  set E : ℝ := Real.exp B * Real.exp B with hE
  have hE0 : 0 < E := by positivity
  have hup' : ‖Up Lp ξ‖ ≤ E / |ξ.re| := hup.trans (div_le_div_of_nonneg_left hE0.le hx0 h2)
  have hlow' : b / 2 * |ξ.re| ^ 2 ≤ ‖hC k b ξ‖ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le h1 2) (by positivity)) hlow
  unfold Phi
  rw [norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg hkp.le]
  calc kp * ‖Up Lp ξ‖ / ‖hC k b ξ‖ ≤ kp * (E / |ξ.re|) / (b / 2 * |ξ.re| ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hup' hkp.le) (by positivity) hlow'
    _ = (2 * kp * E / b) / |ξ.re| ^ 3 := by field_simp

set_option maxHeartbeats 2000000 in
/-- **The wake behind the tip** (complex form). -/
theorem WHData.wake : ∃ (α₁ β₁ β₂ : ℂ) (C : ℝ), ∀ η : ℝ, η ≤ 0 →
    ‖UcF k b kp σ Lp η - ((((-(kp / (k - b)) : ℝ) : ℂ) * η + α₁ * I
        + β₁ * (I * cexp (-(I * ξ₁ * η))) + β₂ * (I * cexp (-(I * (-ξ₁ : ℝ) * η)))))‖
      ≤ C * Real.exp (σ / 4 * η) ∧
    ‖U1cF k b kp σ Lp η - ((((-(kp / (k - b)) : ℝ) : ℂ) + β₁ * (ξ₁ * cexp (-(I * ξ₁ * η)))
        - β₂ * (ξ₁ * cexp (-(I * (-ξ₁ : ℝ) * η)))))‖ ≤ C * Real.exp (σ / 4 * η) := by
  have hσ := W.hσ
  have hσh := W.hσh
  have hξ₁ := W.kd.hξ
  have hSo : IsOpen {ξ : ℂ | ξ.im < σ} := isOpen_lt continuous_im continuous_const
  have hmem : ∀ x : ℝ, (x : ℂ) ∈ {ξ : ℂ | ξ.im < σ} := fun x => by
    show (x : ℂ).im < σ
    simpa using hσ
  have hc : (ξ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hξ₁.ne'
  obtain ⟨Ω, α₁, hΩ, hsplit⟩ := pole_split hSo W.NwF_differentiableOn hc
    (by simpa using hmem 0) (hmem ξ₁) (by simpa using hmem (-ξ₁))
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = -(NwF ζ₁ Lp Lm 0) / (ξ₁ : ℂ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨β₁, hβ₁⟩ : ∃ β : ℂ, β = NwF ζ₁ Lp Lm ξ₁ / (2 * (ξ₁ : ℂ) ^ 3) := ⟨_, rfl⟩
  obtain ⟨β₂, hβ₂⟩ : ∃ β : ℂ, β = -(NwF ζ₁ Lp Lm (-(ξ₁ : ℂ))) / (2 * (ξ₁ : ℂ) ^ 3) := ⟨_, rfl⟩
  rw [← ha, ← hβ₁, ← hβ₂] at hsplit
  have ha' : ((-(kp / (k - b)) : ℝ) : ℂ) = a := by
    have hkb : (k : ℂ) - b ≠ 0 := by
      rw [← ofReal_sub, ofReal_ne_zero]; linarith [W.kd.hbk]
    rw [ha, W.NwF_zero]; push_cast; field_simp
  rw [ha']
  -- the regular part
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℂ → ℂ, Ψ = fun ξ => Up Lp ξ + Ω ξ + SregF ξ₁ a α₁ β₁ β₂ ξ := ⟨_, rfl⟩
  have hlt4 : ∀ ξ : ℂ, |ξ.im| ≤ σ / 4 → |ξ.im| < σ := fun ξ h => lt_of_le_of_lt h (by linarith)
  have hΨd : ∀ ξ : ℂ, |ξ.im| < σ → DifferentiableAt ℂ Ψ ξ := by
    intro ξ h
    have h1 := abs_lt.mp h
    have hI : ξ + I ≠ 0 := W.add_I_ne_zero (by linarith)
    rw [hΨ]
    exact ((W.Up_differentiableAt h1.1).add (hΩ.differentiableAt (hSo.mem_nhds h1.2))).add
      (SregF_differentiableAt ξ₁ a α₁ β₁ β₂ hI)
  have hPhi : ∀ ξ : ℂ, |ξ.im| < σ → ξ ≠ 0 → ξ ≠ ξ₁ → ξ ≠ -(ξ₁ : ℂ) →
      Phi k b kp Lp ξ = Ψ ξ + RhatF ξ₁ a α₁ β₁ β₂ ξ := by
    intro ξ h h0 h1 h2
    rw [W.Phi_eq h h0 h1 h2, hsplit ξ h0 h1 h2, hΨ]
    have := poles_eq ξ₁ a α₁ β₁ β₂ ξ
    beta_reduce
    linear_combination this
  have hne1 : ∀ ξ : ℂ, ξ.im ≠ 0 → ξ ≠ 0 ∧ ξ ≠ ξ₁ ∧ ξ ≠ -(ξ₁ : ℂ) := by
    intro ξ him
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at him <;> simp at him
  have hne2 : ∀ ξ : ℂ, ξ₁ < |ξ.re| → ξ ≠ 0 ∧ ξ ≠ ξ₁ ∧ ξ ≠ -(ξ₁ : ℂ) := by
    intro ξ hlt
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h] at hlt; simp at hlt; linarith
    · rw [h, ofReal_re, abs_of_pos hξ₁] at hlt; exact lt_irrefl _ hlt
    · rw [h, neg_re, ofReal_re, abs_neg, abs_of_pos hξ₁] at hlt; exact lt_irrefl _ hlt
  -- far field
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = max (1 + 16 * k / b) (2 * |ξ₁| + 1) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]; exact le_trans (by linarith [abs_nonneg ξ₁]) (le_max_right _ _)
  have hfar : ∀ ξ : ℂ, |ξ.im| ≤ σ / 4 → X ≤ |ξ.re| → ‖Ψ ξ‖
      ≤ (2 * kp * (Real.exp B * Real.exp B) / b
        + (4 * ‖a‖ + 2 * ‖α₁‖ + 2 * (|ξ₁| + 1) ^ 2 * (‖β₁‖ + ‖β₂‖))) / |ξ.re| ^ 3 := by
    intro ξ him hre
    have hre1 : 1 + 16 * k / b ≤ |ξ.re| := by rw [hX] at hre; exact (le_max_left _ _).trans hre
    have hre2 : 2 * |ξ₁| + 1 ≤ |ξ.re| := by rw [hX] at hre; exact (le_max_right _ _).trans hre
    have hlt : ξ₁ < |ξ.re| := by rw [abs_of_pos hξ₁] at hre2; linarith
    obtain ⟨n0, n1, n2⟩ := hne2 ξ hlt
    have hP := hPhi ξ (hlt4 ξ him) n0 n1 n2
    have e : Ψ ξ = Phi k b kp Lp ξ - RhatF ξ₁ a α₁ β₁ β₂ ξ := by rw [hP]; ring
    rw [e]
    have t1 := W.Phi_far (ξ := ξ) (by linarith) hre1
    have t2 := RhatF_far ξ₁ a α₁ β₁ β₂ (ξ := ξ) (by linarith) hre2
    have := norm_sub_le (Phi k b kp Lp ξ) (RhatF ξ₁ a α₁ β₁ β₂ ξ)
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
  -- on the line
  have hline : ∀ x : ℝ, Phi k b kp Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = Ψ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
        + RhatF ξ₁ a α₁ β₁ β₂ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
    intro x
    obtain ⟨h1, h2, -⟩ := W.line_mem x
    obtain ⟨n0, n1, n2⟩ := hne1 _ h2
    exact hPhi _ h1 n0 n1 n2
  obtain ⟨CΦ, hP, hP1, -⟩ := W.lineBdd_Phi
  have LR : LineBdd (RhatF ξ₁ a α₁ β₁ β₂) (-(σ / 4)) (CΦ + ‖(-1 : ℂ)‖ * K') :=
    (hP.add (L1.const_mul (-1))).congr fun x => by
      beta_reduce; rw [hline x]; ring
  have LR1 : LineBdd (fun ξ => -(I * ξ) * RhatF ξ₁ a α₁ β₁ β₂ ξ) (-(σ / 4))
      (CΦ + ‖(-1 : ℂ)‖ * K') :=
    (hP1.add (L2.const_mul (-1))).congr fun x => by
      beta_reduce; rw [hline x]; ring
  have hy : (-1 : ℝ) < -(σ / 4) := by linarith
  have hy0 : -(σ / 4) < 0 := by linarith
  have hF : ∀ η : ℝ, FwF ξ₁ a α₁ β₁ β₂ η = invT (RhatF ξ₁ a α₁ β₁ β₂) (-(σ / 4)) η :=
    line_inversion (FwF_continuous ξ₁ a α₁ β₁ β₂) (FwF_integrable ξ₁ a α₁ β₁ β₂ hy hy0)
      (FwF_transform ξ₁ a α₁ β₁ β₂ hy hy0) LR
  have hU : ∀ η : ℝ, UcF k b kp σ Lp η = invT Ψ (σ / 4) η + FwF ξ₁ a α₁ β₁ β₂ η := by
    intro η
    rw [hF η, ← (S1 η).1, ← invT_add L1 LR]
    unfold UcF
    exact invT_congr hline η
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ,
      D = invT (fun ξ => -(I * ξ) * RhatF ξ₁ a α₁ β₁ β₂ ξ) (-(σ / 4)) := ⟨_, rfl⟩
  have hU1 : ∀ η : ℝ, U1cF k b kp σ Lp η
      = invT (fun ξ => -(I * ξ) * Ψ ξ) (σ / 4) η + D η := by
    intro η
    rw [hD, ← (S2 η).1, ← invT_add L2 LR1]
    unfold U1cF
    exact invT_congr (fun x => by beta_reduce; rw [hline x]; ring) η
  have hFd : ∀ η : ℝ, HasDerivAt (FwF ξ₁ a α₁ β₁ β₂) (D η) η := by
    intro η
    have h := invT_hasDerivAt LR LR1 η
    have e : FwF ξ₁ a α₁ β₁ β₂ = invT (RhatF ξ₁ a α₁ β₁ β₂) (-(σ / 4)) := funext hF
    rw [e, hD]; exact h
  -- the wake functions
  obtain ⟨Wc, hWc⟩ : ∃ Wc : ℝ → ℂ, Wc = fun η : ℝ => a * (η : ℂ) + α₁ * I
      + β₁ * (I * cexp (-(I * ξ₁ * η))) + β₂ * (I * cexp (-(I * (-ξ₁ : ℝ) * η))) := ⟨_, rfl⟩
  obtain ⟨Wc1, hWc1⟩ : ∃ Wc1 : ℝ → ℂ, Wc1 = fun η : ℝ => a + β₁ * (ξ₁ * cexp (-(I * ξ₁ * η)))
      - β₂ * (ξ₁ * cexp (-(I * (-ξ₁ : ℝ) * η))) := ⟨_, rfl⟩
  have hWd : ∀ η : ℝ, HasDerivAt Wc (Wc1 η) η := by
    intro η
    have ha1 : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a η := by
      have := ((hasDerivAt_id (η : ℂ)).const_mul a).comp_ofReal
      simpa using this
    have hb1' := ((hasDerivAt_cexp_line ξ₁ η).const_mul I).const_mul β₁
    have hb2' := ((hasDerivAt_cexp_line ((-ξ₁ : ℝ) : ℂ) η).const_mul I).const_mul β₂
    have h := ((ha1.add_const (α₁ * I)).fun_add hb1').fun_add hb2'
    rw [hWc, hWc1]
    refine h.congr_deriv ?_
    simp only [ofReal_neg]
    linear_combination (-β₁ * ξ₁ * cexp (-(I * ξ₁ * η))
      + β₂ * ξ₁ * cexp (-(I * -(ξ₁ : ℂ) * η))) * I_mul_I
  have hW1c : Continuous Wc1 := by rw [hWc1]; fun_prop
  have hD_eq : ∀ η : ℝ, η < 0 → D η = Wc1 η := by
    intro η hη
    have hev : Wc =ᶠ[𝓝 η] FwF ξ₁ a α₁ β₁ β₂ := by
      filter_upwards [Iio_mem_nhds hη] with s hs
      rw [hWc]
      exact (FwF_nonpos ξ₁ a α₁ β₁ β₂ (le_of_lt hs)).symm
    exact ((hFd η).congr_of_eventuallyEq hev).unique (hWd η)
  have hDc : Continuous D := by rw [hD]; exact invT_continuous LR1
  have hD0 : ∀ η : ℝ, η ≤ 0 → D η = Wc1 η := by
    have hcl : EqOn D Wc1 (closure (Iio 0)) :=
      EqOn.closure (fun η hη => hD_eq η hη) hDc hW1c
    rw [closure_Iio] at hcl
    exact fun η hη => hcl hη
  refine ⟨α₁, β₁, β₂, K' / 2, fun η hη => ⟨?_, ?_⟩⟩
  · have e : UcF k b kp σ Lp η - (a * (η : ℂ) + α₁ * I + β₁ * (I * cexp (-(I * ξ₁ * η)))
        + β₂ * (I * cexp (-(I * (-ξ₁ : ℝ) * η)))) = invT Ψ (σ / 4) η := by
      rw [hU η, FwF_nonpos ξ₁ a α₁ β₁ β₂ hη]; ring
    rw [e]; exact (S1 η).2
  · have e : U1cF k b kp σ Lp η - (a + β₁ * (ξ₁ * cexp (-(I * ξ₁ * η)))
        - β₂ * (ξ₁ * cexp (-(I * (-ξ₁ : ℝ) * η)))) = invT (fun ξ => -(I * ξ) * Ψ ξ) (σ / 4) η := by
      rw [hU1 η, hD0 η hη, hWc1]; ring
    rw [e]; exact (S2 η).2

end

end LatticeFracture

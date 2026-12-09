/-
# Wiener–Hopf factorization of the kernel

`additive_split`: a function `ℓ` analytic on a strip `|Im ξ| ≤ σ` and bounded there by
`K / (1 + (Re ξ)²)` is a sum `ℓ = L₊ + L₋` with `L₊` analytic and bounded in an upper half
plane and `L₋` in a lower one.  (`λ` is the inverse Fourier transform of `ℓ`; it decays
exponentially by a shift of the line of integration; `L₊`, `L₋` are the transforms of its
two halves; the sum is `ℓ` by Fourier inversion.)

`KernelData.factorization`: applied to the logarithm of the kernel.
-/
import LatticeFracture.WienerHopf.Kernel
import LatticeFracture.WienerHopf.Inversion
import LatticeFracture.WienerHopf.Entire

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Inverse Fourier transform of the restriction of `ℓ` to the real axis. -/
noncomputable def lamF (ℓ : ℂ → ℂ) (s : ℝ) : ℂ :=
  1 / (2 * Real.pi) * ∫ x : ℝ, ℓ x * cexp (-(I * x * s))

section split

variable {ℓ : ℂ → ℂ} {σ K : ℝ}

theorem norm_cexp_neg_I_mul (ξ : ℂ) (s : ℝ) : ‖cexp (-(I * ξ * s))‖ = Real.exp (ξ.im * s) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem lamF_shift (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ ℓ ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2)) (s : ℝ) {y : ℝ} (hy : |y| ≤ σ) :
    (∫ x : ℝ, ℓ x * cexp (-(I * x * s))) = lineInt (fun ξ => ℓ ξ * cexp (-(I * ξ * s))) y := by
  have hσ : 0 ≤ σ := (abs_nonneg y).trans hy
  have h0 : (∫ x : ℝ, ℓ x * cexp (-(I * x * s)))
      = lineInt (fun ξ => ℓ ξ * cexp (-(I * ξ * s))) 0 := by
    unfold lineInt
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb 0 (by simpa using hσ))
    simpa using this
  have hd' : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ (fun ξ => ℓ ξ * cexp (-(I * ξ * s))) ξ :=
    fun ξ hξ => (hd ξ hξ).mul (by fun_prop)
  have hb' : ∀ ξ : ℂ, |ξ.im| ≤ σ →
      ‖ℓ ξ * cexp (-(I * ξ * s))‖ ≤ (K * Real.exp (σ * |s|)) / (1 + ξ.re ^ 2) := by
    intro ξ hξ
    rw [norm_mul, norm_cexp_neg_I_mul, mul_div_right_comm]
    have h1 : Real.exp (ξ.im * s) ≤ Real.exp (σ * |s|) := by
      apply Real.exp_le_exp.mpr
      calc ξ.im * s ≤ |ξ.im * s| := le_abs_self _
        _ = |ξ.im| * |s| := abs_mul _ _
        _ ≤ σ * |s| := mul_le_mul_of_nonneg_right hξ (abs_nonneg _)
    exact mul_le_mul (hb ξ hξ) h1 (Real.exp_nonneg _) (by positivity)
  rw [h0]
  rcases le_total 0 y with h | h
  · exact lineInt_eq h
      (fun ξ h1 h2 => hd' ξ (abs_le.mpr ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩))
      (fun ξ h1 h2 => hb' ξ (abs_le.mpr ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩))
  · exact (lineInt_eq h
      (fun ξ h1 h2 => hd' ξ (abs_le.mpr ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩))
      (fun ξ h1 h2 => hb' ξ (abs_le.mpr ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩))).symm

theorem lamF_bound (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ ℓ ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2)) (s : ℝ) {y : ℝ} (hy : |y| ≤ σ) :
    ‖lamF ℓ s‖ ≤ K / 2 * Real.exp (y * s) := by
  have hπ := Real.pi_pos
  unfold lamF
  rw [lamF_shift hd hb s hy, norm_mul]
  have h1 : ‖lineInt (fun ξ => ℓ ξ * cexp (-(I * ξ * s))) y‖
      ≤ ∫ x : ℝ, K * Real.exp (y * s) * (1 + x ^ 2)⁻¹ := by
    unfold lineInt
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_cexp_neg_I_mul]
    have := hb ((x : ℂ) + y * I) (by simpa using hy)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at this ⊢
    calc ‖ℓ (↑x + ↑y * I)‖ * Real.exp (y * s) ≤ K / (1 + x ^ 2) * Real.exp (y * s) :=
          mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)
      _ = K * Real.exp (y * s) * (1 + x ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at h1
  have h2 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ.le]
    simp
  rw [h2]
  calc 1 / (2 * Real.pi) * ‖lineInt (fun ξ => ℓ ξ * cexp (-(I * ξ * s))) y‖
      ≤ 1 / (2 * Real.pi) * (K * Real.exp (y * s) * Real.pi) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K / 2 * Real.exp (y * s) := by field_simp

theorem real_line_continuous (hσ : 0 ≤ σ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ ℓ ξ) :
    Continuous fun x : ℝ => ℓ x := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h1 : ContinuousAt ℓ (x : ℂ) := (hd _ (by simpa using hσ)).continuousAt
  exact ContinuousAt.comp (g := ℓ) h1 continuous_ofReal.continuousAt

theorem real_line_integrable (hσ : 0 ≤ σ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ ℓ ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2)) :
    Integrable fun x : ℝ => ℓ x := by
  refine (integrable_bound_inv K).mono' (real_line_continuous hσ hd).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have := hb (x : ℂ) (by simpa using hσ)
  simpa using this

theorem lamF_continuous (hσ : 0 ≤ σ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ ℓ ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2)) : Continuous (lamF ℓ) := by
  unfold lamF
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun x : ℝ => K / (1 + x ^ 2)) ?_ ?_
    (integrable_bound_inv K) ?_
  · intro s
    exact ((real_line_continuous hσ hd).mul (by fun_prop)).aestronglyMeasurable
  · intro s
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_cexp_neg_I_mul]
    have := hb (x : ℂ) (by simpa using hσ)
    simpa using this
  · exact Eventually.of_forall fun x => by fun_prop

theorem lamF_integrable (hσ : 0 < σ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ ℓ ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2)) : Integrable (lamF ℓ) := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb 0 (by simpa using hσ.le))
    simpa using this
  have hint : Integrable fun s : ℝ => K * (1 + (σ * s) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' hσ.ne').const_mul K
  refine hint.mono' (lamF_continuous hσ.le hd hb).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  -- choose the sign of the shift
  have key : ‖lamF ℓ s‖ ≤ K / 2 * Real.exp (-(σ * |s|)) := by
    rcases le_total 0 s with h | h
    · have := lamF_bound hd hb s (y := -σ) (by rw [abs_neg, abs_of_pos hσ])
      rwa [abs_of_nonneg h, ← neg_mul]
    · have := lamF_bound hd hb s (y := σ) (by rw [abs_of_pos hσ])
      rwa [abs_of_nonpos h, mul_neg, neg_neg]
  refine key.trans ?_
  set t : ℝ := σ * |s| with ht
  have ht0 : 0 ≤ t := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg ht0
  have ht2 : (σ * s) ^ 2 = t ^ 2 := by rw [ht, mul_pow, mul_pow, sq_abs]
  rw [ht2, Real.exp_neg]
  have h1 : (Real.exp t)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos t) (by positivity)]
    nlinarith
  calc K / 2 * (Real.exp t)⁻¹ ≤ K / 2 * (2 * (1 + t ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * (1 + t ^ 2)⁻¹ := by ring

/-- **Additive Wiener–Hopf decomposition.** -/
theorem additive_split (hσ : 0 < σ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ ℓ ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2)) :
    ∃ Lp Lm : ℂ → ℂ, (∀ ξ : ℂ, -σ < ξ.im → DifferentiableAt ℂ Lp ξ) ∧
      (∀ ξ : ℂ, ξ.im < σ → DifferentiableAt ℂ Lm ξ) ∧
      (∀ ξ : ℂ, -(σ / 2) ≤ ξ.im → ‖Lp ξ‖ ≤ K / σ) ∧
      (∀ ξ : ℂ, ξ.im ≤ σ / 2 → ‖Lm ξ‖ ≤ K / σ) ∧
      (∀ ξ : ℂ, Lp ξ = lap (lamF ℓ) ξ) ∧
      ∀ ξ : ℂ, |ξ.im| < σ → ℓ ξ = Lp ξ + Lm ξ := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb 0 (by simpa using hσ.le))
    simpa using this
  have hcont := lamF_continuous hσ.le hd hb
  have hint := lamF_integrable hσ hd hb
  set lamN : ℝ → ℂ := fun s => lamF ℓ (-s) with hlamN
  have hcontN : Continuous lamN := hcont.comp continuous_neg
  have eb : ExpBdd (lamF ℓ) (K / 2) (-σ) := fun s _ =>
    lamF_bound hd hb s (y := -σ) (by rw [abs_neg, abs_of_pos hσ])
  have ebN : ExpBdd lamN (K / 2) (-σ) := fun s _ => by
    have := lamF_bound hd hb (-s) (y := σ) (by rw [abs_of_pos hσ])
    rw [mul_neg, ← neg_mul] at this
    exact this
  have hbd : ∀ {f : ℝ → ℂ}, ExpBdd f (K / 2) (-σ) → ∀ ξ : ℂ, -(σ / 2) ≤ ξ.im →
      ‖lap f ξ‖ ≤ K / σ := by
    intro f hf ξ hξ
    refine (lap_norm_le hf (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) hσ]
    nlinarith
  refine ⟨lap (lamF ℓ), fun ξ => lap lamN (-ξ), fun ξ hξ => lap_differentiableAt hcont eb hξ,
    fun ξ hξ => ?_, fun ξ hξ => hbd eb ξ hξ, fun ξ hξ => hbd ebN (-ξ) (by simpa using hξ),
    fun ξ => rfl, ?_⟩
  · have h1 : DifferentiableAt ℂ (lap lamN) (-ξ) :=
      lap_differentiableAt hcontN ebN (by simpa using hξ)
    exact DifferentiableAt.comp (g := lap lamN) (f := fun ξ : ℂ => -ξ) ξ h1 (by fun_prop)
  -- the identity on the real axis
  have hreal : ∀ x : ℝ, ℓ x = lap (lamF ℓ) x + lap lamN (-(x : ℂ)) := by
    intro x
    have hinv := fourier_inversion (f := fun x : ℝ => ℓ x) (g := lamF ℓ)
      (real_line_continuous hσ.le hd) (real_line_integrable hσ.le hd hb) (fun s => rfl) hint x
    have hG : Integrable fun s : ℝ => lamF ℓ s * cexp (I * x * s) := by
      refine hint.norm.mono' (hcont.mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun s => ?_)
      rw [norm_mul]
      have : ‖cexp (I * x * s)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [this, mul_one]
    have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := 0) hG.integrableOn hG.integrableOn
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ => lamF ℓ s * cexp (I * x * s))
    rw [neg_zero] at hneg
    have e1 : lap lamN (-(x : ℂ))
        = ∫ s in Ioi (0 : ℝ), (fun s : ℝ => lamF ℓ s * cexp (I * x * s)) (-s) := by
      unfold lap
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      beta_reduce
      rw [hlamN]
      beta_reduce
      congr 2; push_cast; ring
    rw [hinv, ← hsplit, ← hneg, e1, add_comm]
    rfl
  -- extend to the strip
  have h0mem : (0 : ℂ) ∈ strip σ := ⟨by simpa using hσ, by simpa using hσ⟩
  have hf : DifferentiableOn ℂ ℓ (strip σ) := fun z hz =>
    (hd z (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun ξ => lap (lamF ℓ) ξ + lap lamN (-ξ)) (strip σ) := by
    intro z hz
    have h1 : DifferentiableAt ℂ (lap lamN) (-z) :=
      lap_differentiableAt hcontN ebN (by simpa using hz.2)
    exact ((lap_differentiableAt hcont eb hz.1).add
      (DifferentiableAt.comp (g := lap lamN) (f := fun ξ : ℂ => -ξ) z h1
        (by fun_prop))).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ℓ z = lap (lamF ℓ) z + lap lamN (-z) := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rw [ofReal_zero] at this
        exact this
      · have : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
        exact ofReal_ne_zero.mpr this
    exact ht.frequently (Frequently.of_forall fun n => hreal _)
  have heq := (hf.analyticOnNhd (isOpen_strip σ)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (isOpen_strip σ)) (isPreconnected_strip σ) h0mem hfreq
  intro ξ hξ
  exact heq ⟨(abs_lt.mp hξ).1, (abs_lt.mp hξ).2⟩

end split

theorem sq_add_one_ne_zero {ξ : ℂ} (h : |ξ.im| ≤ 1 / 2) : ξ ^ 2 + 1 ≠ 0 := by
  intro h0
  have hfac : (ξ - I) * (ξ + I) = 0 := by
    have : (ξ - I) * (ξ + I) = ξ ^ 2 - I ^ 2 := by ring
    rw [this, I_sq]; linear_combination h0
  rcases mul_eq_zero.mp hfac with h1 | h1
  · have : ξ = I := sub_eq_zero.mp h1
    rw [this] at h
    norm_num at h
  · have : ξ = -I := eq_neg_of_add_eq_zero_left h1
    rw [this] at h
    norm_num at h

variable {k b kp ξ₁ ζ₁ : ℝ}

/-- **Wiener–Hopf factorization of the kernel.** -/
theorem KernelData.factorization (h : KernelData k b kp ξ₁ ζ₁) :
    ∃ (σ B : ℝ) (Lp Lm : ℂ → ℂ), 0 < σ ∧ σ ≤ 1 / 2 ∧
      (∀ ξ : ℂ, -σ < ξ.im → DifferentiableAt ℂ Lp ξ) ∧
      (∀ ξ : ℂ, ξ.im < σ → DifferentiableAt ℂ Lm ξ) ∧
      (∀ ξ : ℂ, -(σ / 2) ≤ ξ.im → ‖Lp ξ‖ ≤ B) ∧
      (∀ ξ : ℂ, ξ.im ≤ σ / 2 → ‖Lm ξ‖ ≤ B) ∧
      ∀ ξ : ℂ, |ξ.im| < σ → H4 k b ξ₁ ξ ≠ 0 ∧
        G2 k b kp ζ₁ ξ = H4 k b ξ₁ ξ * (ξ ^ 2 + 1) * cexp (Lp ξ) * cexp (Lm ξ) := by
  obtain ⟨σ, K, hσ, hσh, hstrip⟩ := h.kernel_strip
  have hd : ∀ ξ : ℂ, |ξ.im| ≤ σ →
      DifferentiableAt ℂ (fun ξ => Complex.log (Mfun k b kp ξ₁ ζ₁ ξ)) ξ := by
    intro ξ hξ
    obtain ⟨hH, hslit, -⟩ := hstrip ξ hξ
    have hE := sq_add_one_ne_zero (hξ.trans hσh)
    have hM : DifferentiableAt ℂ (Mfun k b kp ξ₁ ζ₁) ξ := by
      unfold Mfun
      exact (h.G2_differentiable ξ).div ((h.H4_differentiable ξ).mul (by fun_prop))
        (mul_ne_zero hH hE)
    exact hM.clog hslit
  obtain ⟨Lp, Lm, hLp, hLm, hbp, hbm, -, hsum⟩ :=
    additive_split hσ hd (fun ξ hξ => (hstrip ξ hξ).2.2)
  refine ⟨σ, K / σ, Lp, Lm, hσ, hσh, hLp, hLm, hbp, hbm, fun ξ hξ => ?_⟩
  obtain ⟨hH, hslit, -⟩ := hstrip ξ hξ.le
  have hE := sq_add_one_ne_zero (hξ.le.trans hσh)
  refine ⟨hH, ?_⟩
  have h1 : cexp (Lp ξ) * cexp (Lm ξ) = Mfun k b kp ξ₁ ζ₁ ξ := by
    rw [← Complex.exp_add, ← hsum ξ hξ, Complex.exp_log (slitPlane_ne_zero hslit)]
  rw [mul_assoc, h1]
  unfold Mfun
  field_simp

end LatticeFracture

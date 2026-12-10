/-
# The tip profile behind the tip, with an explicit remainder

`WHData.wake_rep` exposes the regular part `Ψ` of the transform behind the tip.  If the
free-chain symbol has no zeros with `0 < Im ξ ≤ 3`, the contour can be moved to the line
`Im ξ = 3` (`WHData.wake_line3`): for `η ≤ 0`

  `U(η) - (a η + α₁ i + β₁ i e^{-iξ₁η} + β₂ i e^{iξ₁η}) = (1/2π) ∫_{Im ξ = 3} Φ(ξ) e^{-iξη} dξ`,

and the same for the derivative.  `invT_norm_le_scaled` bounds such a line integral by
`A / (2 s) e^{yη}` when `|G| ≤ A / (1 + (s x)²)` on the line.
-/
import LatticeFracture.WienerHopf.WakeEstimate
import LatticeFracture.WienerHopf.SymbolStrip

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-! ### A line integral bound with a scale -/

theorem invT_norm_le_scaled {G : ℂ → ℂ} {y A s : ℝ} (hs : 0 < s)
    (hb : ∀ x : ℝ, ‖G (x + y * I)‖ ≤ A / (1 + (s * x) ^ 2)) (η : ℝ) :
    ‖invT G y η‖ ≤ A / (2 * s) * Real.exp (y * η) := by
  have hπ := Real.pi_pos
  have hint : Integrable fun x : ℝ => (1 + (s * x) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' hs.ne'
  have hval : ∫ x : ℝ, (1 + (s * x) ^ 2)⁻¹ = Real.pi / s := by
    have := Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) s
    rw [this, integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.mpr hs), smul_eq_mul]
    field_simp
  unfold invT
  rw [norm_mul, norm_inv_two_pi]
  have h1 : ‖∫ x : ℝ, G (x + y * I) * cexp (-(I * (x + y * I) * η))‖
      ≤ ∫ x : ℝ, A * Real.exp (y * η) * (1 + (s * x) ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_line_kernel]
    calc ‖G (x + y * I)‖ * Real.exp (y * η) ≤ A / (1 + (s * x) ^ 2) * Real.exp (y * η) :=
          mul_le_mul_of_nonneg_right (hb x) (Real.exp_nonneg _)
      _ = A * Real.exp (y * η) * (1 + (s * x) ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  rw [integral_const_mul, hval] at h1
  calc 1 / (2 * Real.pi) * ‖∫ x : ℝ, G (x + y * I) * cexp (-(I * (x + y * I) * η))‖
      ≤ 1 / (2 * Real.pi) * (A * Real.exp (y * η) * (Real.pi / s)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = A / (2 * s) * Real.exp (y * η) := by field_simp

/-! ### A bound on a horizontal band from continuity and the far field -/

theorem band_bound_of_far {Ψ : ℂ → ℂ} {y₁ y₂ X K : ℝ} (hX : 1 ≤ X)
    (hc : ∀ ξ : ℂ, y₁ ≤ ξ.im → ξ.im ≤ y₂ → ContinuousAt Ψ ξ)
    (hfar : ∀ ξ : ℂ, y₁ ≤ ξ.im → ξ.im ≤ y₂ → X ≤ |ξ.re| → ‖Ψ ξ‖ ≤ K / |ξ.re| ^ 2) :
    ∃ K' : ℝ, ∀ ξ : ℂ, y₁ ≤ ξ.im → ξ.im ≤ y₂ → ‖Ψ ξ‖ ≤ K' / (1 + ξ.re ^ 2) := by
  set R : Set ℂ := Icc (-X) X ×ℂ Icc y₁ y₂ with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hQc : ContinuousOn (fun ξ : ℂ => ‖Ψ ξ‖ * (1 + ξ.re ^ 2)) R := by
    intro ξ hξ
    have h1 : ContinuousAt (fun ξ : ℂ => ‖Ψ ξ‖) ξ := (hc ξ hξ.2.1 hξ.2.2).norm
    have h2 : ContinuousAt (fun ξ : ℂ => (1 + ξ.re ^ 2)) ξ := by fun_prop
    exact (h1.mul h2).continuousWithinAt
  obtain ⟨M, hM⟩ := hRc.exists_bound_of_continuousOn hQc
  refine ⟨|M| + 2 * |K|, fun ξ h1 h2 => ?_⟩
  have hpos : (0 : ℝ) < 1 + ξ.re ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  rcases le_or_gt X |ξ.re| with hfarx | hnear
  · have hx1 : 1 ≤ |ξ.re| := hX.trans hfarx
    have hx0 : 0 < |ξ.re| := by linarith
    have h3 := hfar ξ h1 h2 hfarx
    have h4 : ‖Ψ ξ‖ ≤ |K| / |ξ.re| ^ 2 :=
      h3.trans (div_le_div_of_nonneg_right (le_abs_self K) (by positivity))
    have h5 : 1 + ξ.re ^ 2 ≤ 2 * |ξ.re| ^ 2 := by
      rw [sq_abs]; nlinarith [sq_abs ξ.re]
    have h6 : ‖Ψ ξ‖ * (1 + ξ.re ^ 2) ≤ |K| / |ξ.re| ^ 2 * (2 * |ξ.re| ^ 2) :=
      mul_le_mul h4 h5 hpos.le (by positivity)
    have h7 : |K| / |ξ.re| ^ 2 * (2 * |ξ.re| ^ 2) = 2 * |K| := by field_simp
    linarith [abs_nonneg M]
  · have hmem : ξ ∈ R := by
      have := abs_lt.mp hnear
      exact ⟨⟨this.1.le, this.2.le⟩, ⟨h1, h2⟩⟩
    have := hM ξ hmem
    rw [Real.norm_of_nonneg (by positivity)] at this
    linarith [le_abs_self M, abs_nonneg K]

/-! ### The pole terms in the upper half plane -/

theorem norm_sq_ge_of_im {ξ : ℂ} {y : ℝ} (hy : 0 ≤ y) (h : y ≤ ξ.im) :
    ξ.re ^ 2 + y ^ 2 ≤ ‖ξ‖ ^ 2 := by
  rw [norm_sq_eq]; nlinarith

theorem norm_add_I_sq_geW {ξ : ℂ} (h : 0 ≤ ξ.im) : 1 + ξ.re ^ 2 ≤ ‖ξ + I‖ ^ 2 := by
  rw [norm_sq_eq]; simp; nlinarith

theorem T0_upper {ξ : ℂ} {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (h : y ≤ ξ.im) :
    ‖T0 ξ‖ ≤ (1 / y ^ 2 + 1) / (1 + ξ.re ^ 2) := by
  have h1 := norm_sq_ge_of_im hy.le h
  have h2 := norm_add_I_sq_geW (ξ := ξ) (by linarith)
  have hp : (0 : ℝ) < 1 + ξ.re ^ 2 := by positivity
  have hy2 : 0 < y ^ 2 := by positivity
  have hy21 : y ^ 2 ≤ 1 := by nlinarith
  have h1' : y ^ 2 * (1 + ξ.re ^ 2) ≤ ‖ξ‖ ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg ξ.re) (sub_nonneg.mpr hy21)]
  unfold T0
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_one, norm_pow, norm_pow, add_div]
  refine add_le_add ?_ ?_
  · rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) h1'
  · exact one_div_le_one_div_of_le hp h2

theorem Tc_eq (c : ℝ) {ξ : ℂ} (hc : ξ - c ≠ 0) (hI : ξ + I ≠ 0) :
    Tc c ξ = ((c : ℂ) + I) ^ 2 / ((ξ - c) * (ξ + I) ^ 2) := by
  unfold Tc
  field_simp
  ring

theorem Tc_upper (c : ℝ) {ξ : ℂ} {y : ℝ} (hy : 0 < y) (h : y ≤ ξ.im) :
    ‖Tc c ξ‖ ≤ ((c ^ 2 + 1) / y) / (1 + ξ.re ^ 2) := by
  have him : (ξ - c).im = ξ.im := by simp
  have h1 : y ≤ ‖ξ - c‖ := by
    have := Complex.abs_im_le_norm (ξ - c)
    rw [him] at this
    exact h.trans ((le_abs_self _).trans this)
  have hc : ξ - c ≠ 0 := by
    rw [← norm_pos_iff]; linarith
  have h2 := norm_add_I_sq_geW (ξ := ξ) (by linarith)
  have hI : ξ + I ≠ 0 := by
    intro h0; rw [h0] at h2; simp at h2; nlinarith [sq_nonneg ξ.re]
  have hp : (0 : ℝ) < 1 + ξ.re ^ 2 := by positivity
  have hn : ‖(c : ℂ) + I‖ ^ 2 = c ^ 2 + 1 := by
    rw [norm_sq_eq]; simp
  rw [Tc_eq c hc hI, norm_div, norm_pow, norm_mul, norm_pow, hn, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul h1 h2 hp.le (by linarith [norm_nonneg (ξ - c)]))

/-- Bound of the pole terms on `Im ξ ≥ y`, `0 < y ≤ 1`. -/
theorem RhatF_upper_band (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) {ξ : ℂ} {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1)
    (h : y ≤ ξ.im) :
    ‖RhatF ξ₁ a α₁ β₁ β₂ ξ‖
      ≤ (‖a‖ * (1 / y ^ 2 + 1) + (‖α₁‖ + (ξ₁ ^ 2 + 1) * (‖β₁‖ + ‖β₂‖)) / y) / (1 + ξ.re ^ 2) := by
  have hp : (0 : ℝ) < 1 + ξ.re ^ 2 := by positivity
  have t0 := T0_upper hy hy1 h
  have t1 := Tc_upper 0 hy h
  have t2 := Tc_upper ξ₁ hy h
  have t3 := Tc_upper (-ξ₁) hy h
  have e3 : ((-ξ₁) ^ 2 + 1) / y = (ξ₁ ^ 2 + 1) / y := by ring
  rw [e3] at t3
  have e1 : (((0 : ℝ)) ^ 2 + 1) / y = 1 / y := by ring
  rw [e1] at t1
  unfold RhatF
  have n1 : ‖a * T0 ξ‖ ≤ ‖a‖ * ((1 / y ^ 2 + 1) / (1 + ξ.re ^ 2)) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left t0 (norm_nonneg _)
  have n2 : ‖α₁ * Tc 0 ξ‖ ≤ ‖α₁‖ * ((1 / y) / (1 + ξ.re ^ 2)) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left t1 (norm_nonneg _)
  have n3 : ‖β₁ * Tc ξ₁ ξ‖ ≤ ‖β₁‖ * (((ξ₁ ^ 2 + 1) / y) / (1 + ξ.re ^ 2)) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left t2 (norm_nonneg _)
  have n4 : ‖β₂ * Tc (-ξ₁) ξ‖ ≤ ‖β₂‖ * (((ξ₁ ^ 2 + 1) / y) / (1 + ξ.re ^ 2)) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left t3 (norm_nonneg _)
  have tri : ‖a * T0 ξ + α₁ * Tc 0 ξ + β₁ * Tc ξ₁ ξ + β₂ * Tc (-ξ₁) ξ‖
      ≤ ‖a * T0 ξ‖ + ‖α₁ * Tc 0 ξ‖ + ‖β₁ * Tc ξ₁ ξ‖ + ‖β₂ * Tc (-ξ₁) ξ‖ := by
    have s1 := norm_add_le (a * T0 ξ + α₁ * Tc 0 ξ + β₁ * Tc ξ₁ ξ) (β₂ * Tc (-ξ₁) ξ)
    have s2 := norm_add_le (a * T0 ξ + α₁ * Tc 0 ξ) (β₁ * Tc ξ₁ ξ)
    have s3 := norm_add_le (a * T0 ξ) (α₁ * Tc 0 ξ)
    linarith
  refine tri.trans (le_of_le_of_eq (add_le_add (add_le_add (add_le_add n1 n2) n3) n4) ?_)
  field_simp
  ring

theorem RhatF_differentiableAt (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) {ξ : ℂ} (h : 0 < ξ.im) :
    DifferentiableAt ℂ (RhatF ξ₁ a α₁ β₁ β₂) ξ := by
  have hre : ∀ c : ℝ, ξ - c ≠ 0 := by
    intro c h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have h0 : ξ ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have hI : ξ + I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have h02 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have hI2 : (ξ + I) ^ 2 ≠ 0 := pow_ne_zero 2 hI
  have d0 : DifferentiableAt ℂ (fun ξ : ℂ => (ξ ^ 2)⁻¹) ξ :=
    (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2) ξ).inv h02
  have dI : DifferentiableAt ℂ (fun ξ : ℂ => (ξ + I)⁻¹) ξ :=
    (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => ξ + I) ξ).inv hI
  have dI2 : DifferentiableAt ℂ (fun ξ : ℂ => ((ξ + I) ^ 2)⁻¹) ξ :=
    (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => (ξ + I) ^ 2) ξ).inv hI2
  have dc : ∀ c : ℝ, DifferentiableAt ℂ (fun ξ : ℂ => (ξ - c)⁻¹) ξ := fun c =>
    (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => ξ - c) ξ).inv (hre c)
  have e : RhatF ξ₁ a α₁ β₁ β₂ = fun ξ : ℂ =>
      a * ((ξ ^ 2)⁻¹ - ((ξ + I) ^ 2)⁻¹)
      + α₁ * ((ξ - (0 : ℝ))⁻¹ - (ξ + I)⁻¹ - (((0 : ℝ) : ℂ) + I) * ((ξ + I) ^ 2)⁻¹)
      + β₁ * ((ξ - ξ₁)⁻¹ - (ξ + I)⁻¹ - ((ξ₁ : ℂ) + I) * ((ξ + I) ^ 2)⁻¹)
      + β₂ * ((ξ - (-ξ₁ : ℝ))⁻¹ - (ξ + I)⁻¹ - (((-ξ₁ : ℝ) : ℂ) + I) * ((ξ + I) ^ 2)⁻¹) := by
    funext z
    unfold RhatF T0 Tc
    simp only [div_eq_mul_inv, one_mul]
  rw [e]
  exact ((((d0.sub dI2).const_mul a).add ((((dc 0).sub dI).sub (dI2.const_mul _)).const_mul α₁)).add
    ((((dc ξ₁).sub dI).sub (dI2.const_mul _)).const_mul β₁)).add
    ((((dc (-ξ₁)).sub dI).sub (dI2.const_mul _)).const_mul β₂)

/-- The pole terms have no inverse transform behind the tip on a line above the real axis. -/
theorem RhatF_invT_zero (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) {y η : ℝ} (hy : 1 ≤ y) (hη : η < 0) :
    invT (RhatF ξ₁ a α₁ β₁ β₂) y η = 0 := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ‖a‖ * (1 / (1 : ℝ) ^ 2 + 1)
      + (‖α₁‖ + (ξ₁ ^ 2 + 1) * (‖β₁‖ + ‖β₂‖)) / 1 := ⟨_, rfl⟩
  have hup : ∀ ξ : ℂ, 1 ≤ ξ.im → ‖RhatF ξ₁ a α₁ β₁ β₂ ξ‖ ≤ C / (1 + ξ.re ^ 2) := by
    intro ξ h; rw [hC]; exact RhatF_upper_band ξ₁ a α₁ β₁ β₂ one_pos le_rfl h
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hl : ∀ Y : ℝ, 1 ≤ Y → LineBdd (RhatF ξ₁ a α₁ β₁ β₂) Y C := by
    intro Y hY
    refine ⟨line_continuous fun ξ hξ => RhatF_differentiableAt ξ₁ a α₁ β₁ β₂ (by linarith),
      fun x => ?_⟩
    have := hup ((x : ℂ) + (Y : ℂ) * I) (by rw [line_im]; exact hY)
    rwa [line_re] at this
  have hbound : ∀ Y : ℝ, y ≤ Y →
      ‖invT (RhatF ξ₁ a α₁ β₁ β₂) y η‖ ≤ C / 2 * Real.exp (Y * η) := by
    intro Y hY
    have heq : invT (RhatF ξ₁ a α₁ β₁ β₂) y η = invT (RhatF ξ₁ a α₁ β₁ β₂) Y η := by
      rw [invT_eq_lineInt, invT_eq_lineInt]
      refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
      refine lineInt_eq (K := C * Real.exp (Y * |η|)) hY (fun ξ h1 h2 => ?_) (fun ξ h1 h2 => ?_)
      · exact (RhatF_differentiableAt ξ₁ a α₁ β₁ β₂ (by linarith)).mul (by fun_prop)
      · rw [norm_mul, norm_cexp_neg_I_mul, mul_div_right_comm]
        have he : Real.exp (ξ.im * η) ≤ Real.exp (Y * |η|) := by
          apply Real.exp_le_exp.mpr
          calc ξ.im * η ≤ |ξ.im * η| := le_abs_self _
            _ = |ξ.im| * |η| := abs_mul _ _
            _ ≤ Y * |η| := mul_le_mul_of_nonneg_right
                (by rw [abs_of_nonneg (by linarith)]; exact h2) (abs_nonneg _)
        exact mul_le_mul (hup ξ (by linarith)) he (Real.exp_nonneg _) (by positivity)
    rw [heq]
    exact invT_norm_le (hl Y (hy.trans hY)) η
  have hlim : Tendsto (fun Y : ℝ => C / 2 * Real.exp (Y * η)) atTop (𝓝 (C / 2 * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_id.atTop_mul_const_of_neg hη
  rw [mul_zero] at hlim
  have h0 : ‖invT (RhatF ξ₁ a α₁ β₁ β₂) y η‖ ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨y, fun Y hY => hbound Y hY⟩)
  exact norm_le_zero_iff.mp h0

/-! ### The wake with the regular part exposed -/

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

set_option maxHeartbeats 2000000 in
/-- The wake behind the tip with the regular part `Ψ` of the transform exposed. -/
theorem WHData.wake_rep : ∃ (α₁ β₁ β₂ : ℂ) (Ψ : ℂ → ℂ),
    β₁ = NwF ζ₁ Lp Lm ξ₁ / (2 * (ξ₁ : ℂ) ^ 3) ∧
    β₂ = -(NwF ζ₁ Lp Lm (-(ξ₁ : ℂ))) / (2 * (ξ₁ : ℂ) ^ 3) ∧
    (∀ ξ : ℂ, |ξ.im| < σ → ξ ≠ 0 → ξ ≠ ξ₁ → ξ ≠ -(ξ₁ : ℂ) →
      Phi k b kp Lp ξ = Ψ ξ + RhatF ξ₁ ((-(kp / (k - b)) : ℝ) : ℂ) α₁ β₁ β₂ ξ) ∧
    ∀ η : ℝ, η ≤ 0 →
      UcF k b kp σ Lp η - ((((-(kp / (k - b)) : ℝ) : ℂ) * η + α₁ * I
        + β₁ * (I * cexp (-(I * ξ₁ * η))) + β₂ * (I * cexp (-(I * (-ξ₁ : ℝ) * η)))))
        = invT Ψ (σ / 4) η := by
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
  refine ⟨α₁, β₁, β₂, Ψ, hβ₁, hβ₂, hPhi, fun η hη => ?_⟩
  rw [hU η, FwF_nonpos ξ₁ a α₁ β₁ β₂ hη]; ring

/-- Far field of the transform in the band `0 ≤ Im ξ ≤ 3`. -/
theorem WHData.Phi_far_band {ξ : ℂ} (h0 : 0 ≤ ξ.im) (h3 : ξ.im ≤ 3)
    (hre : 1 + 50 * k / b ≤ |ξ.re|) :
    ‖Phi k b kp Lp ξ‖ * ‖ξ‖ ≤ (2 * kp * (Real.exp B * Real.exp B) / b) / |ξ.re| ^ 2 := by
  have hk := W.kd.hk
  have hb := W.kd.hb
  have hkp := W.kd.hkp
  have hσ := W.hσ
  have h50 : 0 ≤ 50 * k / b := by positivity
  have hx1 : 1 ≤ |ξ.re| := by linarith
  have hx0 : 0 < |ξ.re| := by linarith
  have h1 : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
  have hξ0 : 0 < ‖ξ‖ := by linarith
  have h2 : ‖ξ‖ ≤ ‖ξ + I‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
    simp; nlinarith
  have hup := W.Up_bdd (ξ := ξ) (by linarith)
  have hE : 0 < Real.exp B * Real.exp B := by positivity
  have hup' : ‖Up Lp ξ‖ * ‖ξ‖ ≤ Real.exp B * Real.exp B := by
    have hpI : 0 < ‖ξ + I‖ := by linarith
    calc ‖Up Lp ξ‖ * ‖ξ‖ ≤ Real.exp B * Real.exp B / ‖ξ + I‖ * ‖ξ + I‖ :=
          mul_le_mul hup h2 hξ0.le (by positivity)
      _ = Real.exp B * Real.exp B := by field_simp
  -- lower bound of the symbol
  have hcos : ‖Complex.cos ξ‖ ≤ 10.068 := by
    have e : ξ = (ξ.re : ℂ) + (ξ.im : ℂ) * I := (Complex.re_add_im ξ).symm
    rw [e]
    refine (norm_cos_le_cosh _ _).trans (le_trans ?_ sinh_cosh_three.2)
    rw [Real.cosh_le_cosh, abs_of_nonneg h0, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact h3
  have hlow : b / 2 * |ξ.re| ^ 2 ≤ ‖hC k b ξ‖ := by
    have e : hC k b ξ = -((b : ℂ) * ξ ^ 2 - 2 * k * (1 - Complex.cos ξ)) := by
      unfold hC; ring
    have t1 : ‖(b : ℂ) * ξ ^ 2‖ = b * ‖ξ‖ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg hb.le]
    have t2 : ‖(2 : ℂ) * k * (1 - Complex.cos ξ)‖ ≤ 2 * k * 11.068 := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hk.le]
      have : ‖(1 : ℂ) - Complex.cos ξ‖ ≤ 1 + ‖Complex.cos ξ‖ := by
        calc ‖(1 : ℂ) - Complex.cos ξ‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.cos ξ‖ := norm_sub_le _ _
          _ = 1 + ‖Complex.cos ξ‖ := by rw [norm_one]
      have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2']
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have t3 := norm_sub_norm_le ((b : ℂ) * ξ ^ 2) (2 * k * (1 - Complex.cos ξ))
    rw [e, norm_neg]
    rw [t1] at t3
    have hsq : |ξ.re| ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hx0.le h1 2
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 50 * k / b := ⟨_, rfl⟩
    have e100 : 100 * k / b = 2 * t := by rw [ht]; ring
    rw [← ht] at hre h50
    have hpw := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + t) hre 2
    have hbig : 1 + 100 * k / b ≤ |ξ.re| ^ 2 := by rw [e100]; nlinarith
    have hbb : b * (100 * k / b) = 100 * k := by field_simp
    nlinarith
  have hH0 : 0 < ‖hC k b ξ‖ := lt_of_lt_of_le (by positivity) hlow
  unfold Phi
  rw [norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg hkp.le, div_mul_eq_mul_div,
    div_le_div_iff₀ hH0 (by positivity)]
  calc kp * ‖Up Lp ξ‖ * ‖ξ‖ * |ξ.re| ^ 2
      = kp * (‖Up Lp ξ‖ * ‖ξ‖) * |ξ.re| ^ 2 := by ring
    _ ≤ kp * (Real.exp B * Real.exp B) * |ξ.re| ^ 2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup' hkp.le) (by positivity)
    _ = 2 * kp * (Real.exp B * Real.exp B) / b * (b / 2 * |ξ.re| ^ 2) := by field_simp
    _ ≤ 2 * kp * (Real.exp B * Real.exp B) / b * ‖hC k b ξ‖ :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

theorem WHData.Phi_differentiableAt_upper {ξ : ℂ} (h : 0 < ξ.im) (hz : hC k b ξ ≠ 0) :
    DifferentiableAt ℂ (Phi k b kp Lp) ξ := by
  unfold Phi
  exact (((differentiableAt_const _).mul (W.Up_differentiableAt (by linarith [W.hσ]))).neg).div
    (hC_differentiable k b ξ) hz

set_option maxHeartbeats 2000000 in
/-- **The wake on the line `Im ξ = 3`.**  If the free-chain symbol has no zeros with
`0 < Im ξ ≤ 3`, the profile behind the tip is line plus wave plus the line integral of the
transform at height `3`; the same holds for the derivative. -/
theorem WHData.wake_line3 (hz : ∀ ξ : ℂ, 0 < ξ.im → ξ.im ≤ 3 → hC k b ξ ≠ 0) :
    ∃ (α₁ : ℂ) (C : ℝ), LineBdd (Phi k b kp Lp) 3 C ∧
      LineBdd (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) 3 C ∧ ∀ η : ℝ, η ≤ 0 →
      UcF k b kp σ Lp η - ((((-(kp / (k - b)) : ℝ) : ℂ) * η + α₁ * I
        + NwF ζ₁ Lp Lm ξ₁ / (2 * (ξ₁ : ℂ) ^ 3) * (I * cexp (-(I * ξ₁ * η)))
        + -(NwF ζ₁ Lp Lm (-(ξ₁ : ℂ))) / (2 * (ξ₁ : ℂ) ^ 3)
          * (I * cexp (-(I * (-ξ₁ : ℝ) * η)))))
        = invT (Phi k b kp Lp) 3 η ∧
      U1cF k b kp σ Lp η - ((((-(kp / (k - b)) : ℝ) : ℂ)
        + NwF ζ₁ Lp Lm ξ₁ / (2 * (ξ₁ : ℂ) ^ 3) * (ξ₁ * cexp (-(I * ξ₁ * η)))
        - -(NwF ζ₁ Lp Lm (-(ξ₁ : ℂ))) / (2 * (ξ₁ : ℂ) ^ 3)
          * (ξ₁ * cexp (-(I * (-ξ₁ : ℝ) * η)))))
        = invT (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) 3 η := by
  have hσ := W.hσ
  have hσh := W.hσh
  have hk := W.kd.hk
  have hb := W.kd.hb
  obtain ⟨α₁, β₁, β₂, Ψ, hβ₁, hβ₂, hPhi, hrep⟩ := W.wake_rep
  rw [← hβ₁, ← hβ₂]
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = ((-(kp / (k - b)) : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← ha] at hPhi hrep ⊢
  have hτ : (0 : ℝ) < σ / 4 := by linarith
  have hτ1 : σ / 4 ≤ 1 := by linarith
  -- the transform in the band
  have hΦd : ∀ ξ : ℂ, σ / 4 ≤ ξ.im → ξ.im ≤ 3 → DifferentiableAt ℂ (Phi k b kp Lp) ξ :=
    fun ξ h1 h2 => W.Phi_differentiableAt_upper (by linarith) (hz ξ (by linarith) h2)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + 50 * k / b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]; have : 0 ≤ 50 * k / b := by positivity
    linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * kp * (Real.exp B * Real.exp B) / b := ⟨_, rfl⟩
  have hfar0 : ∀ ξ : ℂ, σ / 4 ≤ ξ.im → ξ.im ≤ 3 → X ≤ |ξ.re| →
      ‖Phi k b kp Lp ξ‖ ≤ E / |ξ.re| ^ 2 := by
    intro ξ h1 h2 h3
    have hx1 : 1 ≤ |ξ.re| := hX1.trans h3
    have hn : 1 ≤ ‖ξ‖ := hx1.trans (Complex.abs_re_le_norm ξ)
    have := W.Phi_far_band (ξ := ξ) (by linarith) h2 (by rw [← hX]; exact h3)
    rw [hE]
    exact le_trans (le_mul_of_one_le_right (norm_nonneg _) hn) this
  have hfar1 : ∀ ξ : ℂ, σ / 4 ≤ ξ.im → ξ.im ≤ 3 → X ≤ |ξ.re| →
      ‖-(I * ξ) * Phi k b kp Lp ξ‖ ≤ E / |ξ.re| ^ 2 := by
    intro ξ h1 h2 h3
    have := W.Phi_far_band (ξ := ξ) (by linarith) h2 (by rw [← hX]; exact h3)
    rw [hE, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, mul_comm]
    exact this
  obtain ⟨K0, hK0⟩ := band_bound_of_far hX1 (fun ξ h1 h2 => (hΦd ξ h1 h2).continuousAt) hfar0
  obtain ⟨K1, hK1⟩ := band_bound_of_far (Ψ := fun ξ => -(I * ξ) * Phi k b kp Lp ξ) hX1
    (fun ξ h1 h2 => ((by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => -(I * ξ)) ξ).mul
      (hΦd ξ h1 h2)).continuousAt) hfar1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max K0 K1 := ⟨_, rfl⟩
  have hline3 : ∀ x : ℝ, σ / 4 ≤ ((x : ℂ) + ((3 : ℝ) : ℂ) * I).im ∧
      ((x : ℂ) + ((3 : ℝ) : ℂ) * I).im ≤ 3 := by
    intro x; rw [line_im]; constructor <;> linarith
  have L0 : LineBdd (Phi k b kp Lp) 3 C := by
    refine ⟨line_continuous fun ξ hξ => hΦd ξ (by linarith) (by linarith), fun x => ?_⟩
    have := hK0 _ (hline3 x).1 (hline3 x).2
    rw [line_re] at this
    exact this.trans (div_le_div_of_nonneg_right (by rw [hC]; exact le_max_left _ _)
      (by positivity))
  have L1 : LineBdd (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) 3 C := by
    refine ⟨line_continuous fun ξ hξ =>
      (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => -(I * ξ)) ξ).mul
        (hΦd ξ (by linarith) (by linarith)), fun x => ?_⟩
    have := hK1 _ (hline3 x).1 (hline3 x).2
    rw [line_re] at this
    exact this.trans (div_le_div_of_nonneg_right (by rw [hC]; exact le_max_right _ _)
      (by positivity))
  -- the pole terms
  obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, CR = ‖a‖ * (1 / (σ / 4) ^ 2 + 1)
      + (‖α₁‖ + (ξ₁ ^ 2 + 1) * (‖β₁‖ + ‖β₂‖)) / (σ / 4) := ⟨_, rfl⟩
  have hRup : ∀ ξ : ℂ, σ / 4 ≤ ξ.im → ‖RhatF ξ₁ a α₁ β₁ β₂ ξ‖ ≤ CR / (1 + ξ.re ^ 2) := by
    intro ξ h; rw [hCR]; exact RhatF_upper_band ξ₁ a α₁ β₁ β₂ hτ hτ1 h
  have hRd : ∀ ξ : ℂ, σ / 4 ≤ ξ.im → DifferentiableAt ℂ (RhatF ξ₁ a α₁ β₁ β₂) ξ :=
    fun ξ h => RhatF_differentiableAt ξ₁ a α₁ β₁ β₂ (by linarith)
  have LR : ∀ y : ℝ, σ / 4 ≤ y → LineBdd (RhatF ξ₁ a α₁ β₁ β₂) y CR := by
    intro y hy
    refine ⟨line_continuous fun ξ hξ => hRd ξ (by linarith), fun x => ?_⟩
    have := hRup ((x : ℂ) + (y : ℂ) * I) (by rw [line_im]; exact hy)
    rwa [line_re] at this
  -- the regular part continued to the band
  obtain ⟨Ψ₂, hΨ₂⟩ : ∃ Ψ₂ : ℂ → ℂ,
      Ψ₂ = fun ξ => Phi k b kp Lp ξ + (-1 : ℂ) * RhatF ξ₁ a α₁ β₁ β₂ ξ := ⟨_, rfl⟩
  have hΨ₂d : ∀ ξ : ℂ, σ / 4 ≤ ξ.im → ξ.im ≤ 3 → DifferentiableAt ℂ Ψ₂ ξ := by
    intro ξ h1 h2
    rw [hΨ₂]
    exact (hΦd ξ h1 h2).add ((hRd ξ h1).const_mul _)
  have hΨ₂b : ∀ ξ : ℂ, σ / 4 ≤ ξ.im → ξ.im ≤ 3 → ‖Ψ₂ ξ‖ ≤ (K0 + CR) / (1 + ξ.re ^ 2) := by
    intro ξ h1 h2
    rw [hΨ₂]
    beta_reduce
    have t1 := hK0 ξ h1 h2
    have t2 := hRup ξ h1
    have t3 : ‖(-1 : ℂ) * RhatF ξ₁ a α₁ β₁ β₂ ξ‖ = ‖RhatF ξ₁ a α₁ β₁ β₂ ξ‖ := by
      rw [norm_mul, norm_neg, norm_one, one_mul]
    rw [add_div]
    exact (norm_add_le _ _).trans (add_le_add t1 (t3 ▸ t2))
  have hK0R : 0 ≤ K0 + CR := by
    have := (norm_nonneg _).trans (hΨ₂b ((0 : ℝ) + ((3 : ℝ) : ℂ) * I)
      (by rw [line_im]; linarith) (by rw [line_im]))
    rw [line_re] at this
    simpa using this
  have hline4 : ∀ x : ℝ, Ψ ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I)
      = Ψ₂ ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I) := by
    intro x
    have him : ((x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I).im = σ / 4 := line_im x (σ / 4)
    have hne : ∀ c : ℝ, (x : ℂ) + ((σ / 4 : ℝ) : ℂ) * I ≠ c := by
      intro c h0
      have := congrArg Complex.im h0
      rw [him] at this
      simp at this
      linarith
    have h0 := hne 0
    have h1 := hne ξ₁
    have h2 := hne (-ξ₁)
    simp only [ofReal_zero, ofReal_neg] at h0 h2
    have := hPhi _ (by rw [him, abs_of_pos hτ]; linarith) h0 h1 h2
    rw [hΨ₂]
    beta_reduce
    rw [this]; ring
  have hshift : ∀ η : ℝ, invT Ψ (σ / 4) η = invT Ψ₂ 3 η := by
    intro η
    rw [invT_congr hline4 η, invT_eq_lineInt, invT_eq_lineInt]
    refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
    refine lineInt_eq (K := (K0 + CR) * Real.exp (3 * |η|)) (by linarith)
      (fun ξ h1 h2 => ?_) (fun ξ h1 h2 => ?_)
    · exact (hΨ₂d ξ h1 h2).mul (by fun_prop)
    · rw [norm_mul, norm_cexp_neg_I_mul, mul_div_right_comm]
      have he : Real.exp (ξ.im * η) ≤ Real.exp (3 * |η|) := by
        apply Real.exp_le_exp.mpr
        calc ξ.im * η ≤ |ξ.im * η| := le_abs_self _
          _ = |ξ.im| * |η| := abs_mul _ _
          _ ≤ 3 * |η| := mul_le_mul_of_nonneg_right
              (by rw [abs_of_nonneg (by linarith)]; exact h2) (abs_nonneg _)
      exact mul_le_mul (hΨ₂b ξ h1 h2) he (Real.exp_nonneg _) (by positivity)
  have hsplit : ∀ η : ℝ, η < 0 → invT Ψ₂ 3 η = invT (Phi k b kp Lp) 3 η := by
    intro η hη
    have h1 := invT_add L0 ((LR 3 (by linarith)).const_mul (-1)) η
    rw [hΨ₂, h1]
    rw [invT_const_mul, RhatF_invT_zero ξ₁ a α₁ β₁ β₂ (by norm_num) hη]
    ring
  -- the identities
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
  have hWc0 : Continuous Wc := by rw [hWc]; fun_prop
  have hWc1c : Continuous Wc1 := by rw [hWc1]; fun_prop
  have hI0 : Continuous (invT (Phi k b kp Lp) 3) := invT_continuous L0
  have hI1 : Continuous (invT (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) 3) := invT_continuous L1
  have hlt : ∀ η : ℝ, η < 0 → UcF k b kp σ Lp η - Wc η = invT (Phi k b kp Lp) 3 η := by
    intro η hη
    rw [← hsplit η hη, ← hshift η, ← hrep η hη.le, hWc]
  have hle : ∀ η : ℝ, η ≤ 0 → UcF k b kp σ Lp η - Wc η = invT (Phi k b kp Lp) 3 η := by
    have hcl : EqOn (fun η => UcF k b kp σ Lp η - Wc η) (invT (Phi k b kp Lp) 3)
        (closure (Iio 0)) :=
      EqOn.closure (fun η hη => hlt η hη) (W.UcF_continuous.sub hWc0) hI0
    rw [closure_Iio] at hcl
    exact fun η hη => hcl hη
  have hlt1 : ∀ η : ℝ, η < 0 → U1cF k b kp σ Lp η - Wc1 η
      = invT (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) 3 η := by
    intro η hη
    have d1 : HasDerivAt (fun η => UcF k b kp σ Lp η - Wc η)
        (U1cF k b kp σ Lp η - Wc1 η) η := (W.UcF_hasDerivAt η).sub (hWd η)
    have d2 := invT_hasDerivAt L0 L1 η
    have hev : (fun η => UcF k b kp σ Lp η - Wc η) =ᶠ[𝓝 η] invT (Phi k b kp Lp) 3 := by
      filter_upwards [Iio_mem_nhds hη] with s hs
      exact hlt s hs
    exact (d1.congr_of_eventuallyEq hev.symm).unique d2 |>.symm ▸ rfl
  have hle1 : ∀ η : ℝ, η ≤ 0 → U1cF k b kp σ Lp η - Wc1 η
      = invT (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) 3 η := by
    have hcl : EqOn (fun η => U1cF k b kp σ Lp η - Wc1 η)
        (invT (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) 3) (closure (Iio 0)) :=
      EqOn.closure (fun η hη => hlt1 η hη) (W.U1cF_continuous.sub hWc1c) hI1
    rw [closure_Iio] at hcl
    exact fun η hη => hcl hη
  refine ⟨α₁, C, L0, L1, fun η hη => ⟨?_, ?_⟩⟩
  · have := hle η hη
    rw [hWc] at this
    exact this
  · have := hle1 η hη
    rw [hWc1] at this
    exact this

end

end LatticeFracture

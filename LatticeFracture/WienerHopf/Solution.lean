/-
# The profile and the lattice equation

`UcF = invT Φ` on the line `Im ξ = -σ/4`, its derivative `U1cF`, an antiderivative `JcF`,
and `VcF = (1/2π) ∫ U⁺(ξ) (1 - e^{-iξη})/(iξ) dξ`, which turns out to be the integral of the
profile over `[0, η]` for `η ≥ 0` and zero for `η ≤ 0`.
-/
import LatticeFracture.WienerHopf.Profile

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- `(1 - e^{-iξη}) / (iξ)` as an entire function of `ξ`. -/
noncomputable def KerE (η : ℝ) (ξ : ℂ) : ℂ := η * dslope cexp 0 (-(I * ξ * η))

theorem KerE_mul (η : ℝ) (ξ : ℂ) : KerE η ξ * (I * ξ) = 1 - cexp (-(I * ξ * η)) := by
  have := mul_dslope cexp 0 (-(I * ξ * η))
  rw [Complex.exp_zero, sub_zero] at this
  unfold KerE
  linear_combination -this

theorem KerE_eq (η : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0) : KerE η ξ = (1 - cexp (-(I * ξ * η))) / (I * ξ) := by
  rw [eq_div_iff (mul_ne_zero I_ne_zero hξ)]
  exact KerE_mul η ξ

theorem KerE_differentiable (η : ℝ) : Differentiable ℂ (KerE η) := by
  have h : Differentiable ℂ (dslope cexp 0) := dslope_differentiable Complex.differentiable_exp 0
  unfold KerE
  exact (differentiable_const _).mul (h.comp (by fun_prop))

theorem KerE_norm_le (η : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    ‖KerE η ξ‖ ≤ (1 + Real.exp (ξ.im * η)) / ‖ξ‖ := by
  rw [KerE_eq η hξ, norm_div, norm_mul, Complex.norm_I, one_mul]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_cexp_neg_I_mul]

theorem dslope_exp_norm_le (w : ℂ) : ‖dslope cexp 0 w‖ ≤ Real.exp ‖w‖ := by
  by_cases hw : w = 0
  · subst hw
    rw [dslope_same, (Complex.hasDerivAt_exp 0).deriv, Complex.exp_zero]
    simp
  · have h1 := mul_dslope cexp 0 w
    rw [Complex.exp_zero, sub_zero] at h1
    have h2 := Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one] at h2
    rw [← h1, norm_mul] at h2
    exact le_of_mul_le_mul_left h2 (norm_pos_iff.mpr hw)

theorem KerE_norm_le' (η : ℝ) (ξ : ℂ) : ‖KerE η ξ‖ ≤ |η| * Real.exp (|η| * ‖ξ‖) := by
  unfold KerE
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((dslope_exp_norm_le _).trans ?_) (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact le_of_eq (mul_comm _ _)

/-- The complex crack profile. -/
noncomputable def UcF (k b kp σ : ℝ) (Lp : ℂ → ℂ) : ℝ → ℂ :=
  invT (Phi k b kp Lp) (-(σ / 4))

/-- Its derivative. -/
noncomputable def U1cF (k b kp σ : ℝ) (Lp : ℂ → ℂ) : ℝ → ℂ :=
  invT (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) (-(σ / 4))

/-- An antiderivative of the profile. -/
noncomputable def JcF (k b kp σ : ℝ) (Lp : ℂ → ℂ) : ℝ → ℂ :=
  invT (fun ξ => Phi k b kp Lp ξ / (-(I * ξ))) (-(σ / 4))

/-- The integral of the profile over the bonded part `[0, η]`. -/
noncomputable def VcF (σ : ℝ) (Lp : ℂ → ℂ) (η : ℝ) : ℂ :=
  1 / (2 * Real.pi) * lineInt (fun ξ => Up Lp ξ * KerE η ξ) (-(σ / 4))

theorem LineBdd.congr {G₁ G₂ : ℂ → ℂ} {y C : ℝ} (h : LineBdd G₁ y C)
    (hG : ∀ x : ℝ, G₁ (x + y * I) = G₂ (x + y * I)) : LineBdd G₂ y C :=
  ⟨by
    have : (fun x : ℝ => G₂ (x + y * I)) = fun x : ℝ => G₁ (x + y * I) :=
      funext fun x => (hG x).symm
    rw [this]; exact h.cont,
   fun x => by rw [← hG x]; exact h.bdd x⟩

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

theorem WHData.line_ne_zero (x : ℝ) : (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I ≠ 0 :=
  ne_zero_of_im (W.line_mem x).2.1

theorem WHData.line_norm_ge (x : ℝ) : σ / 4 ≤ ‖(x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
  rw [line_im, abs_neg, abs_of_pos (by linarith [W.hσ])] at this
  exact this

/-- The three decay statements for `Φ` on the line. -/
theorem WHData.lineBdd_Phi : ∃ C : ℝ, LineBdd (Phi k b kp Lp) (-(σ / 4)) C ∧
    LineBdd (fun ξ => -(I * ξ) * Phi k b kp Lp ξ) (-(σ / 4)) C ∧
    LineBdd (fun ξ => Phi k b kp Lp ξ / (-(I * ξ))) (-(σ / 4)) C := by
  obtain ⟨CΦ, hCΦ⟩ := W.Phi_line_bound
  have hσ := W.hσ
  have hC0 : 0 ≤ CΦ := by
    have := hCΦ 0
    have h2 : 0 ≤ ‖Phi k b kp Lp (((0 : ℝ) : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)‖
        * (1 + ‖((0 : ℝ) : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I‖) := by positivity
    have h3 := h2.trans this
    simpa using h3
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  refine ⟨CΦ * (1 + 4 / σ), ⟨W.Phi_line_continuous, fun x => ?_⟩,
    ⟨(continuous_const.mul hl).neg.mul W.Phi_line_continuous, fun x => ?_⟩,
    ⟨W.Phi_line_continuous.div (continuous_const.mul hl).neg fun x => ?_, fun x => ?_⟩⟩
  all_goals
    have hq := hCΦ x
    have hn := W.line_norm_ge x
    set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
    have hP : 0 ≤ ‖Phi k b kp Lp ξ‖ := norm_nonneg _
    have hmono : CΦ / (1 + x ^ 2) ≤ CΦ * (1 + 4 / σ) / (1 + x ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ CΦ * (4 / σ) := by positivity
      linarith
  · refine le_trans ?_ (hq.trans hmono)
    nlinarith [norm_nonneg ξ]
  · rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
    refine le_trans ?_ (hq.trans hmono)
    nlinarith [norm_nonneg ξ]
  · exact neg_ne_zero.mpr (mul_ne_zero I_ne_zero (W.line_ne_zero x))
  · rw [norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul]
    have hn0 : 0 < ‖ξ‖ := by linarith
    rw [div_le_iff₀ hn0]
    have h1 : ‖Phi k b kp Lp ξ‖ ≤ CΦ / (1 + x ^ 2) := by
      refine le_trans ?_ hq
      nlinarith [norm_nonneg ξ]
    have h2 : 1 ≤ (1 + 4 / σ) * ‖ξ‖ := by
      have : 4 / σ * (σ / 4) = 1 := by field_simp
      have h3 : 0 < 4 / σ := by positivity
      nlinarith
    have h4 : 0 ≤ CΦ / (1 + x ^ 2) := by positivity
    calc ‖Phi k b kp Lp ξ‖ ≤ CΦ / (1 + x ^ 2) := h1
      _ ≤ CΦ / (1 + x ^ 2) * ((1 + 4 / σ) * ‖ξ‖) := le_mul_of_one_le_right h4 h2
      _ = CΦ * (1 + 4 / σ) / (1 + x ^ 2) * ‖ξ‖ := by ring

/-- Decay of `U⁺(ξ)/(iξ)` on the line. -/
theorem WHData.lineBdd_Up : LineBdd (fun ξ => Up Lp ξ / (I * ξ)) (-(σ / 4))
    (16 * (Real.exp B * Real.exp B) / σ) := by
  have hσ := W.hσ
  have hσh := W.hσh
  have hl : Continuous fun x : ℝ => (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I := by fun_prop
  refine ⟨W.Up_line_continuous.div (continuous_const.mul hl) fun x =>
    mul_ne_zero I_ne_zero (W.line_ne_zero x), fun x => ?_⟩
  have hn := W.line_norm_ge x
  obtain ⟨-, -, hm3⟩ := W.line_mem x
  have hUp := W.Up_bdd hm3
  set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
  set Cu : ℝ := Real.exp B * Real.exp B with hCu
  have hCu0 : 0 < Cu := by positivity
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
  have h1 : ‖Up Lp ξ‖ * ‖ξ + I‖ ≤ Cu := by
    rw [← le_div_iff₀ (by linarith)]; exact hUp
  have h2 : ‖Up Lp ξ‖ * (σ / 16 * (1 + x ^ 2)) ≤ ‖Up Lp ξ‖ * (‖ξ + I‖ * ‖ξ‖) :=
    mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
  have h3 : ‖Up Lp ξ‖ * (‖ξ + I‖ * ‖ξ‖) ≤ Cu * ‖ξ‖ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hn0.le
  have h4 : 16 * Cu / σ * ‖ξ‖ = 16 / σ * (Cu * ‖ξ‖) := by ring
  rw [h4]
  have h5 : ‖Up Lp ξ‖ * (1 + x ^ 2) = 16 / σ * (‖Up Lp ξ‖ * (σ / 16 * (1 + x ^ 2))) := by
    field_simp
  rw [h5]
  exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)

/-- `U1cF` is the derivative of the profile. -/
theorem WHData.UcF_hasDerivAt (η : ℝ) :
    HasDerivAt (UcF k b kp σ Lp) (U1cF k b kp σ Lp η) η := by
  obtain ⟨C, h1, h2, -⟩ := W.lineBdd_Phi
  unfold UcF U1cF
  exact invT_hasDerivAt h1 h2 η

theorem WHData.U1cF_continuous : Continuous (U1cF k b kp σ Lp) := by
  obtain ⟨C, -, h2, -⟩ := W.lineBdd_Phi
  unfold U1cF
  exact invT_continuous h2

theorem WHData.UcF_continuous : Continuous (UcF k b kp σ Lp) := by
  obtain ⟨C, h1, -, -⟩ := W.lineBdd_Phi
  unfold UcF
  exact invT_continuous h1

/-- The profile and its derivative decay exponentially ahead of the tip (and are bounded by
the same exponential everywhere). -/
theorem WHData.decay : ∃ C : ℝ, ∀ η : ℝ, ‖UcF k b kp σ Lp η‖ ≤ C * Real.exp (-(σ / 4) * η) ∧
    ‖U1cF k b kp σ Lp η‖ ≤ C * Real.exp (-(σ / 4) * η) := by
  obtain ⟨C, h1, h2, -⟩ := W.lineBdd_Phi
  unfold UcF U1cF
  exact ⟨C / 2, fun η => ⟨invT_norm_le h1 η, invT_norm_le h2 η⟩⟩

/-- `JcF` is an antiderivative of the profile. -/
theorem WHData.JcF_hasDerivAt (η : ℝ) : HasDerivAt (JcF k b kp σ Lp) (UcF k b kp σ Lp η) η := by
  obtain ⟨C, h1, -, h3⟩ := W.lineBdd_Phi
  have hcongr : ∀ x : ℝ, Phi k b kp Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = (fun ξ => -(I * ξ) * (Phi k b kp Lp ξ / (-(I * ξ)))) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
    intro x
    have hne : -(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero I_ne_zero (W.line_ne_zero x))
    beta_reduce
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hne]
  have h4 : LineBdd (fun ξ => -(I * ξ) * (Phi k b kp Lp ξ / (-(I * ξ)))) (-(σ / 4)) C :=
    LineBdd.congr (G₂ := fun ξ => -(I * ξ) * (Phi k b kp Lp ξ / (-(I * ξ)))) h1 hcongr
  have := invT_hasDerivAt h3 h4 η
  unfold JcF UcF
  rw [invT_congr (G₁ := Phi k b kp Lp)
    (G₂ := fun ξ => -(I * ξ) * (Phi k b kp Lp ξ / (-(I * ξ)))) hcongr η]
  exact this

end

end LatticeFracture

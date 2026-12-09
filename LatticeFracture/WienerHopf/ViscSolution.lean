/-
# The crack profile of the viscous chain as an inverse transform

Same construction as `WienerHopf/Solution` with the viscous symbol.
-/
import LatticeFracture.WienerHopf.ViscProfile
import LatticeFracture.WienerHopf.Solution

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The complex crack profile. -/
noncomputable def UcV (k b kp c σ : ℝ) (Lp : ℂ → ℂ) : ℝ → ℂ :=
  invT (PhiV k b kp c Lp) (-(σ / 4))

/-- Its derivative. -/
noncomputable def U1cV (k b kp c σ : ℝ) (Lp : ℂ → ℂ) : ℝ → ℂ :=
  invT (fun ξ => -(I * ξ) * PhiV k b kp c Lp ξ) (-(σ / 4))

/-- An antiderivative of the profile. -/
noncomputable def JcV (k b kp c σ : ℝ) (Lp : ℂ → ℂ) : ℝ → ℂ :=
  invT (fun ξ => PhiV k b kp c Lp ξ / (-(I * ξ))) (-(σ / 4))

section

variable {k b kp c σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : ViscWH k b kp c σ B Lp Lm)
include W

theorem ViscWH.line_ne_zero (x : ℝ) : (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I ≠ 0 :=
  ne_zero_of_im (W.line_mem x).2.1

theorem ViscWH.line_norm_ge (x : ℝ) : σ / 4 ≤ ‖(x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
  rw [line_im, abs_neg, abs_of_pos (by linarith [W.hσ])] at this
  exact this

/-- The three decay statements for `Φ` on the line. -/
theorem ViscWH.lineBdd_Phi : ∃ C : ℝ, LineBdd (PhiV k b kp c Lp) (-(σ / 4)) C ∧
    LineBdd (fun ξ => -(I * ξ) * PhiV k b kp c Lp ξ) (-(σ / 4)) C ∧
    LineBdd (fun ξ => PhiV k b kp c Lp ξ / (-(I * ξ))) (-(σ / 4)) C := by
  obtain ⟨CΦ, hCΦ⟩ := W.Phi_line_bound
  have hσ := W.hσ
  have hC0 : 0 ≤ CΦ := by
    have := hCΦ 0
    have h2 : 0 ≤ ‖PhiV k b kp c Lp (((0 : ℝ) : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)‖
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
    have hP : 0 ≤ ‖PhiV k b kp c Lp ξ‖ := norm_nonneg _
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
    have h1 : ‖PhiV k b kp c Lp ξ‖ ≤ CΦ / (1 + x ^ 2) := by
      refine le_trans ?_ hq
      nlinarith [norm_nonneg ξ]
    have h2 : 1 ≤ (1 + 4 / σ) * ‖ξ‖ := by
      have : 4 / σ * (σ / 4) = 1 := by field_simp
      have h3 : 0 < 4 / σ := by positivity
      nlinarith
    have h4 : 0 ≤ CΦ / (1 + x ^ 2) := by positivity
    calc ‖PhiV k b kp c Lp ξ‖ ≤ CΦ / (1 + x ^ 2) := h1
      _ ≤ CΦ / (1 + x ^ 2) * ((1 + 4 / σ) * ‖ξ‖) := le_mul_of_one_le_right h4 h2
      _ = CΦ * (1 + 4 / σ) / (1 + x ^ 2) * ‖ξ‖ := by ring

/-- Decay of `U⁺(ξ)/(iξ)` on the line. -/
theorem ViscWH.lineBdd_Up : LineBdd (fun ξ => Up Lp ξ / (I * ξ)) (-(σ / 4))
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
theorem ViscWH.UcV_hasDerivAt (η : ℝ) :
    HasDerivAt (UcV k b kp c σ Lp) (U1cV k b kp c σ Lp η) η := by
  obtain ⟨C, h1, h2, -⟩ := W.lineBdd_Phi
  unfold UcV U1cV
  exact invT_hasDerivAt h1 h2 η

theorem ViscWH.U1cV_continuous : Continuous (U1cV k b kp c σ Lp) := by
  obtain ⟨C, -, h2, -⟩ := W.lineBdd_Phi
  unfold U1cV
  exact invT_continuous h2

theorem ViscWH.UcV_continuous : Continuous (UcV k b kp c σ Lp) := by
  obtain ⟨C, h1, -, -⟩ := W.lineBdd_Phi
  unfold UcV
  exact invT_continuous h1

/-- The profile and its derivative decay exponentially ahead of the tip (and are bounded by
the same exponential everywhere). -/
theorem ViscWH.decay : ∃ C : ℝ, ∀ η : ℝ, ‖UcV k b kp c σ Lp η‖ ≤ C * Real.exp (-(σ / 4) * η) ∧
    ‖U1cV k b kp c σ Lp η‖ ≤ C * Real.exp (-(σ / 4) * η) := by
  obtain ⟨C, h1, h2, -⟩ := W.lineBdd_Phi
  unfold UcV U1cV
  exact ⟨C / 2, fun η => ⟨invT_norm_le h1 η, invT_norm_le h2 η⟩⟩

/-- `JcF` is an antiderivative of the profile. -/
theorem ViscWH.JcV_hasDerivAt (η : ℝ) : HasDerivAt (JcV k b kp c σ Lp) (UcV k b kp c σ Lp η) η := by
  obtain ⟨C, h1, -, h3⟩ := W.lineBdd_Phi
  have hcongr : ∀ x : ℝ, PhiV k b kp c Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = (fun ξ => -(I * ξ) * (PhiV k b kp c Lp ξ / (-(I * ξ)))) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
    intro x
    have hne : -(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero I_ne_zero (W.line_ne_zero x))
    beta_reduce
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hne]
  have h4 : LineBdd (fun ξ => -(I * ξ) * (PhiV k b kp c Lp ξ / (-(I * ξ)))) (-(σ / 4)) C :=
    LineBdd.congr (G₂ := fun ξ => -(I * ξ) * (PhiV k b kp c Lp ξ / (-(I * ξ)))) h1 hcongr
  have := invT_hasDerivAt h3 h4 η
  unfold JcV UcV
  rw [invT_congr (G₁ := PhiV k b kp c Lp)
    (G₂ := fun ξ => -(I * ξ) * (PhiV k b kp c Lp ξ / (-(I * ξ)))) hcongr η]
  exact this

end

end LatticeFracture

/-
# The forced harmonic tip problem: solver data from the factorization of the kernel

The minus symbol of the harmonic chain behind the tip, with its double zero at the origin and
the wave zeros `±ξ₁` divided out and normalised at infinity, is `qU = H4 · (ξ² + 1)`.  It is
bounded below on a strip, so the factorization `WHData` of the kernel gives the data `QWH` of
the linear solver of `QSolver`.
-/
import LatticeFracture.WienerHopf.QSolver
import LatticeFracture.WienerHopf.Profile

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Minus symbol of the harmonic chain behind the tip, zeros divided out. -/
noncomputable def qU (k b ξ₁ : ℝ) (ξ : ℂ) : ℂ := H4 k b ξ₁ ξ * (ξ ^ 2 + 1)

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

theorem WHData.qU_differentiable : Differentiable ℂ (qU k b ξ₁) := by
  unfold qU
  exact W.kd.H4_differentiable.mul (by fun_prop)

theorem WHData.qU_ne {ξ : ℂ} (h : |ξ.im| < σ) : qU k b ξ₁ ξ ≠ 0 := by
  have hσh := W.hσh
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have e : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by
    have : (ξ + I) * (ξ - I) = ξ ^ 2 - I ^ 2 := by ring
    rw [this, I_sq]; ring
  unfold qU
  rw [e]
  exact mul_ne_zero (W.fac ξ h).1 (mul_ne_zero (add_I_ne_zero' (by linarith))
    (sub_I_ne_zero' (by linarith)))

/-- The minus symbol is bounded below on the closed strip `|Im ξ| ≤ σ/2`. -/
theorem WHData.qU_low : ∃ q0 : ℝ, 0 < q0 ∧ ∀ ξ : ℂ, |ξ.im| ≤ σ / 2 → q0 ≤ ‖qU k b ξ₁ ξ‖ := by
  have hk := W.kd.hk
  have hb := W.kd.hb
  have hσ := W.hσ
  have hσh := W.hσh
  have hξ₁ := W.kd.hξ
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 16 * k / b + 2 + ξ₁ ^ 2 + 1 := ⟨_, rfl⟩
  have hkb : 0 < 16 * k / b := by positivity
  have hX1 : 1 ≤ X := by rw [hXdef]; nlinarith [sq_nonneg ξ₁]
  -- far field
  have hfar : ∀ ξ : ℂ, |ξ.im| ≤ σ / 2 → X ≤ |ξ.re| → b / 4 ≤ ‖qU k b ξ₁ ξ‖ := by
    intro ξ him hre
    have hn : X ≤ ‖ξ‖ := hre.trans (Complex.abs_re_le_norm ξ)
    have hn2 : X ≤ ‖ξ‖ ^ 2 := by nlinarith
    have h16 : 16 * k ≤ b * ‖ξ‖ ^ 2 := by
      have : 16 * k / b ≤ ‖ξ‖ ^ 2 := by rw [hXdef] at hn2; nlinarith [sq_nonneg ξ₁]
      rw [div_le_iff₀ hb] at this
      linarith
    have hCl := hC_lower hk hb (ξ := ξ) (by linarith) h16
    have hξ0 : ξ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hn; linarith
    have hd : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 ≠ 0 := by
      intro h0
      have : ‖ξ ^ 2‖ = ‖(ξ₁ : ℂ) ^ 2‖ := by rw [sub_eq_zero.mp h0]
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
      rw [hXdef] at hn2; nlinarith
    have eq : qU k b ξ₁ ξ = hC k b ξ * (ξ ^ 2 + 1) / (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) := by
      rw [W.kd.hC_factor]; unfold qU; field_simp
    have hnum : ‖ξ‖ ^ 2 - 1 ≤ ‖ξ ^ 2 + 1‖ := by
      have := norm_sub_norm_le (ξ ^ 2) (-1)
      rw [norm_pow, norm_neg, norm_one, sub_neg_eq_add] at this
      exact this
    have hden : ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ ≤ ‖ξ‖ ^ 2 + ξ₁ ^ 2 := by
      have := norm_sub_le (ξ ^ 2) ((ξ₁ : ℂ) ^ 2)
      rwa [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    have hden0 : 0 < ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ := norm_pos_iff.mpr hd
    have hn0 : 0 < ‖ξ‖ ^ 2 := by positivity
    rw [eq, norm_div, norm_mul, norm_mul, norm_pow, le_div_iff₀ (by positivity)]
    have hx2 : 2 + ξ₁ ^ 2 ≤ ‖ξ‖ ^ 2 := by rw [hXdef] at hn2; linarith
    calc b / 4 * (‖ξ‖ ^ 2 * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖)
        ≤ b / 4 * (‖ξ‖ ^ 2 * (‖ξ‖ ^ 2 + ξ₁ ^ 2)) := by gcongr
      _ ≤ b / 2 * ‖ξ‖ ^ 2 * (‖ξ‖ ^ 2 - 1) := by nlinarith
      _ ≤ ‖hC k b ξ‖ * ‖ξ ^ 2 + 1‖ :=
          mul_le_mul hCl hnum (by linarith) (norm_nonneg _)
  -- compact part
  set R : Set ℂ := Icc (-X) X ×ℂ Icc (-(σ / 2)) (σ / 2) with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRne : R.Nonempty := ⟨0, by
    rw [hR, Complex.mem_reProdIm]
    simp only [zero_re, zero_im, mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hcont : ContinuousOn (fun ξ : ℂ => ‖qU k b ξ₁ ξ‖) R :=
    W.qU_differentiable.continuous.norm.continuousOn
  obtain ⟨ξ₀, hξ₀, hmin⟩ := hRc.exists_isMinOn hRne hcont
  have hm0 : 0 < ‖qU k b ξ₁ ξ₀‖ := by
    refine norm_pos_iff.mpr (W.qU_ne ?_)
    rw [hR, Complex.mem_reProdIm] at hξ₀
    have := abs_le.mpr ⟨hξ₀.2.1, hξ₀.2.2⟩
    linarith
  refine ⟨min (b / 4) ‖qU k b ξ₁ ξ₀‖, lt_min (by positivity) hm0, fun ξ him => ?_⟩
  by_cases hre : X ≤ |ξ.re|
  · exact (min_le_left _ _).trans (hfar ξ him hre)
  · have hmem : ξ ∈ R := by
      rw [hR, Complex.mem_reProdIm]
      exact ⟨abs_le.mp (not_le.mp hre).le, abs_le.mp him⟩
    exact (min_le_right _ _).trans (hmin hmem)

/-- **Solver data of the harmonic tip problem.** -/
theorem WHData.qwh : ∃ q0 : ℝ, QWH k b kp ζ₁ (σ / 2) B q0 (qU k b ξ₁) Lp Lm := by
  have hσ := W.hσ
  have hσh := W.hσh
  obtain ⟨q0, hq0, hlow⟩ := W.qU_low
  refine ⟨q0, ⟨W.kd.hb, W.kd.hkp, W.kd.hζ, by linarith, by linarith, hq0,
    (norm_nonneg _).trans (W.Lp_bdd 0 (by simp; linarith)),
    fun ξ h => W.Lp_diff ξ (by linarith), fun ξ h => W.Lm_diff ξ (by linarith),
    fun ξ h => W.Lp_bdd ξ h.le, fun ξ h => W.Lm_bdd ξ h.le,
    fun ξ _ => W.qU_differentiable ξ, fun ξ h => hlow ξ h.le, fun ξ h => ?_⟩⟩
  rw [W.kd.gC_factor, (W.fac ξ (by linarith)).2]
  unfold qU
  ring

end

end LatticeFracture

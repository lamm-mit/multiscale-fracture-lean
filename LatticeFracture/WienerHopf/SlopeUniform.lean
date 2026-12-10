/-
# One slope constant for the harmonic crack at every position

For the supersonic harmonic crack with glue `k/10` the slope is bounded behind the tip by the
explicit wake form (`SupKData.slope_real`), the profile ahead of the tip by its tip value
(`WHData.re_UcF_ahead_le`), and the slope ahead of the tip by Taylor's formula over one spacing
(`WHData.U1cF_ahead_uniform`).  Together: one constant `h` with `‖U'(t)‖ ≤ h` for every `t`,
the input `hh` of `aff_right_close35c`.
-/
import LatticeFracture.WienerHopf.SlopeAhead
import LatticeFracture.WienerHopf.HarmSlope
import LatticeFracture.WienerHopf.UcFReal

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- The slope constant behind the tip: drift, wave amplitude and evanescent rest. -/
noncomputable def slopeBack (k b kp ξ₁ ζ₁ β : ℝ) : ℝ :=
  |kp / (k - b)| + |2 * kp * ξ₁ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁)|
      * ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖
    + kp / k * (β * Real.exp 0.158) / 2.592

theorem SupKData.slopeBack_nonneg (S : SupKData k b kp ξ₁ ζ₁ β) :
    0 ≤ slopeBack k b kp ξ₁ ζ₁ β := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hβ := S.hβ
  unfold slopeBack
  positivity

/-- **The slope behind the tip is at most `slopeBack`.** -/
theorem SupKData.slope_back_le (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hσ : σ ≤ β) {η : ℝ} (hη : η ≤ 0) :
    ‖U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η‖ ≤ slopeBack k b kp ξ₁ ζ₁ β := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hβ := S.hβ
  rw [← Complex.abs_re_eq_norm.mpr (S.U1cF_im W hσ η)]
  have h := S.slope_real W hη
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) * cexp (-(I * ξ₁ * η)) :=
    ⟨_, rfl⟩
  rw [← hw] at h
  have hwn : |w.re| ≤ ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ := by
    refine (Complex.abs_re_le_norm w).trans ?_
    rw [hw, norm_mul, Complex.norm_exp]
    simp
  have hR : kp / k * (β * Real.exp 0.158) / 2.592 * Real.exp (3 * η)
      ≤ kp / k * (β * Real.exp 0.158) / 2.592 := by
    have h1 : Real.exp (3 * η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h0 : 0 ≤ kp / k * (β * Real.exp 0.158) / 2.592 := by positivity
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * kp * ξ₁ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) := ⟨_, rfl⟩
  rw [← hc] at h
  have hcw : |c * w.re| ≤ |c| * ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hwn (abs_nonneg _)
  unfold slopeBack
  rw [← hc]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re := ⟨_, rfl⟩
  rw [← hu] at h ⊢
  have e : u = (u - (-(kp / (k - b)) + c * w.re)) + (-(kp / (k - b)) + c * w.re) := by ring
  have t1 := abs_add_le (u - (-(kp / (k - b)) + c * w.re)) (-(kp / (k - b)) + c * w.re)
  have t2 := abs_add_le (-(kp / (k - b))) (c * w.re)
  rw [abs_neg] at t2
  rw [← e] at t1
  linarith

/-- **One slope constant at every position.** -/
theorem SupKData.slope_uniform (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hσ : σ ≤ β) (t : ℝ) :
    ‖U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t‖
      ≤ max (slopeBack k b kp ξ₁ ζ₁ β)
          (2 * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re
            + (k * (3 * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re
                + ((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re + slopeBack k b kp ξ₁ ζ₁ β))
              + kp * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re) / b / 2) := by
  have hsb := S.slopeBack_nonneg
  rcases le_or_gt t 0 with ht | ht
  · exact (S.slope_back_le W hσ ht).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hM0 : ∀ s : ℝ, 0 ≤ s → ‖UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s‖
        ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re := by
      intro s hs
      rw [← Complex.abs_re_eq_norm.mpr (S.UcF_im W hσ s)]
      exact W.re_UcF_ahead_le S.hβ (fun x => (S.Up_re' x).1) (fun x => (S.Up_re' x).2) hs
    have hM1 : ∀ s : ℝ, -1 ≤ s → s ≤ 0 → ‖UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s‖
        ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re + slopeBack k b kp ξ₁ ζ₁ β := by
      intro s hs1 hs2
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc s 0)
        (f := UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β))
        (fun u _ => (W.UcF_hasDerivAt u).hasDerivWithinAt)
        (fun u hu => S.slope_back_le W hσ hu.2) (convex_Icc s 0)
        (right_mem_Icc.mpr hs2) (left_mem_Icc.mpr hs2)
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)] at hmv
      have h0 := hM0 0 le_rfl
      have e : UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s
          = (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s - UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0)
            + UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0 := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      nlinarith
    exact W.U1cF_ahead_uniform ht (by linarith) hM0 hM1

/-- The normalization constant is not small: `e^{-B} ≤ ‖c‖`. -/
theorem WHData.norm_cN_ge {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) : Real.exp (-B) ≤ ‖cN Lp‖ := by
  have h := W.Lp_bdd 0 (by simp only [zero_im]; linarith [W.hσ])
  unfold cN
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have := Complex.abs_re_le_norm (Lp 0)
  linarith [neg_abs_le (Lp 0).re]

end LatticeFracture

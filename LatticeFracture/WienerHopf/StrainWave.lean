/-
# The harmonic crack behind the tip in real form: line plus one sine wave

From `SupKData.wake_wave`: for `η ≤ 0`

  `H(η) = -k_p/(k-b) η + c₀ - A sin(χ - ξ₁ η) + O(e^{3η})`,  `A = 2 k_p |U⁺(ξ₁)| / D`,

with `χ = arg U⁺(ξ₁)`, `D = 2 b ξ₁ - 2 k sin ξ₁`.  The strain of a bond with both ends behind
the tip is therefore `-k_p/(k-b) + A (sin(χ - ξ₁ s) - sin(χ - ξ₁ (s + 1)))` up to the two
evanescent remainders: it depends on the position only through the phase `χ - ξ₁ s`.
-/
import LatticeFracture.WienerHopf.WaveAmp

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- **The harmonic crack behind the tip, real form.** -/
theorem SupKData.wake_real (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) :
    ∃ c₀ : ℝ, ∀ η : ℝ, η ≤ 0 →
      |(UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re - (-(kp / (k - b)) * η + c₀
          - 2 * kp * ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁)
            * Real.sin ((Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)).arg - ξ₁ * η))|
        ≤ kp / k * (β * Real.exp 0.158 / (3 + β)) / 2.592 * Real.exp (3 * η) := by
  obtain ⟨α₁, h⟩ := S.wake_wave W
  refine ⟨-α₁.im, fun η hη => ?_⟩
  obtain ⟨h1, -⟩ := h η hη
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) * cexp (-(I * ξ₁ * η)) :=
    ⟨_, rfl⟩
  have hc : Up (LpS k b kp ξ₁ ζ₁ β) ((-ξ₁ : ℝ) : ℂ) * cexp (-(I * (-ξ₁ : ℝ) * η))
      = (starRingEnd ℂ) w := by
    rw [hw, map_mul, S.Up_neg_conj ξ₁, ← Complex.exp_conj]
    congr 2
    simp only [map_neg, map_mul, conj_I, conj_ofReal]
    push_cast
    ring
  rw [hc, ← hw] at h1
  have ec : (kp : ℂ) / ((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ)
      = ((kp / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) : ℝ) : ℂ) := by push_cast; ring
  rw [ec] at h1
  have hwim : w.im = ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖
      * Real.sin ((Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)).arg - ξ₁ * η) := by
    have e : w = (‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ : ℂ)
        * cexp ((((Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)).arg - ξ₁ * η : ℝ) : ℂ) * I) := by
      rw [hw]
      nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I (Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ))]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h1)
  congr 1
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.conj_im,
    Complex.conj_re, Complex.ofReal_im]
  rw [hwim]
  ring

/-- **Strain of the harmonic crack behind the tip**: a constant plus the difference of one
sine wave at the two ends of the bond. -/
theorem SupKData.strain_wave (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {s : ℝ} (hs : s + 1 ≤ 0) :
    |((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
        - (-(kp / (k - b))
          + 2 * kp * ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁)
            * (Real.sin ((Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)).arg - ξ₁ * s)
              - Real.sin ((Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)).arg - ξ₁ * (s + 1))))|
      ≤ kp / k * (β * Real.exp 0.158 / (3 + β)) / 2.592
          * (Real.exp (3 * (s + 1)) + Real.exp (3 * s)) := by
  obtain ⟨c₀, h⟩ := S.wake_real W
  have h1 := h (s + 1) hs
  have h2 := h s (by linarith)
  have h3 := abs_sub _ _ |>.trans (add_le_add h1 h2)
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq (by ring)))
  congr 1
  ring

end LatticeFracture

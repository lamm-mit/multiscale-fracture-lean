/-
# Sharp versions of the profile ahead of the tip and of the wave phase for glue `k/10`

With `|ℓ₊| ≤ 0.0233` and `|x ℓ₊| ≤ 0.098` (`SupFactorSharp`): the harmonic profile ahead of the
tip is within `e^P (0.1003 + 0.02385 β)` of `β e^P e^{-β η}`, `|P| ≤ 0.0233`, and the transform
at the wave number is turned by at most `0.0233` against the elementary value.  Same proofs as
`SupKData.ahead_exp`, `ahead_P`, `Up_xi_polar`.
-/
import LatticeFracture.WienerHopf.AheadExp
import LatticeFracture.WienerHopf.WaveAmp
import LatticeFracture.WienerHopf.SupFactorSharp

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ}

/-- **Glue `k/10`: the harmonic profile ahead of the tip is within
`e^P (0.1003 + 0.02385 β)` of `β e^P e^{-β η}`**, where `P` is the value of the logarithm of the
kernel factor at zero (`|P| ≤ 0.0233`). -/
theorem SupKData.ahead_exp_sharp {β : ℝ} (S : SupKData k b kp ξ₁ ζ₁ β) {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {η : ℝ} (hη : 0 ≤ η) :
    |(UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re
        - β * Real.exp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re * Real.exp (-β * η)|
      ≤ Real.exp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re * (0.1003 + 0.02385 * β) := by
  have hβ := S.hβ
  obtain ⟨P, hP⟩ : ∃ P : ℂ, P = lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0 := ⟨_, rfl⟩
  have hPim : P.im = 0 := by rw [hP]; exact S.lap_zero_im
  rw [← hP]
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp P.re := ⟨_, rfl⟩
  rw [← hg]
  have hg0 : 0 < g := by rw [hg]; exact Real.exp_pos _
  have hPg : cexp P = (g : ℂ) := by
    rw [hg, Complex.ofReal_exp]
    congr 1
    exact Complex.ext rfl (by simp [hPim])
  have key := W.re_UcF_ahead_exp (β := β) (C := β * g) (K := β * g * (0.1003 + 0.02385 * β)) hβ
    (fun x => ?_) hη
  · refine key.trans (le_of_eq ?_)
    field_simp
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = lap (lamF (wS k b kp ξ₁ ζ₁ β)) x := ⟨_, rfl⟩
  have hQn : ‖Q‖ ≤ 0.0233 := by rw [hQ]; exact S.lap_le_sharp (ξ := (x : ℂ)) (by simp)
  have hxQ : ‖(x : ℂ) * Q‖ ≤ 0.098 := by rw [hQ]; exact S.mul_lap_le_sharp x
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = cexp (-Q) - 1 := ⟨_, rfl⟩
  have hE1 : ‖E‖ ≤ ‖Q‖ + ‖Q‖ ^ 2 := by
    have h1 := Complex.norm_exp_sub_one_sub_id_le (x := -Q) (by rw [norm_neg]; linarith)
    rw [norm_neg] at h1
    have h2 : E = (cexp (-Q) - 1 - -Q) + -Q := by rw [hE]; ring
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]; linarith
  have hEn : ‖E‖ ≤ 0.02385 := by nlinarith [norm_nonneg Q]
  have hxE : ‖(x : ℂ) * E‖ ≤ 0.1003 := by
    rw [norm_mul]
    have h1 : ‖(x : ℂ)‖ * ‖E‖ ≤ ‖(x : ℂ)‖ * (‖Q‖ + ‖Q‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hE1 (norm_nonneg _)
    rw [norm_mul] at hxQ
    nlinarith [norm_nonneg Q, norm_nonneg (x : ℂ), mul_nonneg (norm_nonneg (x : ℂ)) (norm_nonneg Q)]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = x ^ 2 + β ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hne : (x : ℂ) + β * I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    exact hβ.ne' this
  have hprod : ((x : ℂ) + β * I) * ((x : ℂ) - β * I) = (D : ℂ) := by
    rw [hD]; push_cast; linear_combination (-(β : ℂ) ^ 2) * I_sq
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  have hUp : Up (LpS k b kp ξ₁ ζ₁ β) x
      = ((g / D : ℝ) : ℂ) * (((β : ℂ) ^ 2 + I * (β * x)) * (1 + E)) := by
    rw [S.Up_real x, ← hP, ← hQ, sub_eq_add_neg, Complex.exp_add, hPg, hE]
    have hI : I * (β : ℂ) * ((x : ℂ) - β * I) = (β : ℂ) ^ 2 + I * (β * x) := by
      linear_combination (-(β : ℂ) ^ 2) * I_sq
    push_cast
    rw [div_eq_iff hne, ← hI]
    have e1 : (g : ℂ) / D * (I * β * (x - β * I) * (1 + (cexp (-Q) - 1))) * (x + β * I)
        = (g : ℂ) / D * (I * β * cexp (-Q)) * ((x + β * I) * (x - β * I)) := by ring
    rw [e1, hprod]
    field_simp
  have hre : (Up (LpS k b kp ξ₁ ζ₁ β) x).re
      = g / D * (β ^ 2 + β ^ 2 * E.re - β * ((x : ℂ) * E).im) := by
    rw [hUp, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.mul_im, Complex.add_im,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    have e2 : ((β : ℂ) ^ 2).re = β ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have e3 : ((β : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    rw [e2, e3]
    ring
  have hr := Complex.abs_re_le_norm E
  have hi := Complex.abs_im_le_norm ((x : ℂ) * E)
  rw [hre, ← hD]
  have e4 : g / D * (β ^ 2 + β ^ 2 * E.re - β * ((x : ℂ) * E).im) - β * g * β * (1 / D)
      = g / D * (β ^ 2 * E.re - β * ((x : ℂ) * E).im) := by field_simp; ring
  rw [e4, abs_mul, abs_of_pos (div_pos hg0 hD0)]
  have h5 : |β ^ 2 * E.re - β * ((x : ℂ) * E).im| ≤ β * (0.1003 + 0.02385 * β) := by
    have a1 : |β ^ 2 * E.re| ≤ β ^ 2 * 0.02385 := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < β ^ 2)]
      exact mul_le_mul_of_nonneg_left (hr.trans hEn) (by positivity)
    have a2 : |β * ((x : ℂ) * E).im| ≤ β * 0.1003 := by
      rw [abs_mul, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left (hi.trans hxE) hβ.le
    have := abs_sub (β ^ 2 * E.re) (β * ((x : ℂ) * E).im)
    nlinarith
  have := mul_le_mul_of_nonneg_left h5 (div_pos hg0 hD0).le
  refine this.trans (le_of_eq ?_)
  field_simp

/-- The exponent of `SupKData.ahead_exp_sharp` is small. -/
theorem SupKData.ahead_P_sharp {β : ℝ} (S : SupKData k b kp ξ₁ ζ₁ β) :
    |(lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re| ≤ 0.0233 :=
  (Complex.abs_re_le_norm _).trans (S.lap_le_sharp (ξ := 0) (by simp))

section sup

variable {β : ℝ} (S : SupKData k b kp ξ₁ ζ₁ β)
include S

/-- **Polar form of the transform ahead of the tip at the wave number**: the exact modulus
times the direction of the elementary value, turned by at most `0.0233`. -/
theorem SupKData.Up_xi_polar_sharp : ∃ θ : ℝ, |θ| ≤ 0.0233 ∧
    Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)
      = ((‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / ‖UpZ ξ₁ β‖ : ℝ) : ℂ) * UpZ ξ₁ β * cexp (θ * I) := by
  have hβ := S.hβ
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0
      - lap (lamF (wS k b kp ξ₁ ζ₁ β)) (ξ₁ : ℂ) := ⟨_, rfl⟩
  have hU := S.Up_xi
  rw [← hδ] at hU
  have hZ : UpZ ξ₁ β ≠ 0 := by
    unfold UpZ
    refine div_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hβ.ne')) ?_
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hβ.ne' this
  have hZn : 0 < ‖UpZ ξ₁ β‖ := norm_pos_iff.mpr hZ
  refine ⟨δ.im, ?_, ?_⟩
  · have h1 := S.lap_le_sharp (ξ := (ξ₁ : ℂ)) (by simp)
    have h0 := S.lap_zero_im
    have e : δ.im = -(lap (lamF (wS k b kp ξ₁ ζ₁ β)) (ξ₁ : ℂ)).im := by
      rw [hδ, Complex.sub_im, h0, zero_sub]
    rw [e, abs_neg]
    exact (Complex.abs_im_le_norm _).trans h1
  · have hn : ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ = ‖UpZ ξ₁ β‖ * Real.exp δ.re := by
      rw [hU, norm_mul, Complex.norm_exp]
    have hq : ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / ‖UpZ ξ₁ β‖ = Real.exp δ.re := by
      rw [hn, mul_div_cancel_left₀ _ hZn.ne']
    rw [hq, hU]
    have hd : cexp δ = ((Real.exp δ.re : ℝ) : ℂ) * cexp (δ.im * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      exact (Complex.re_add_im δ).symm
    rw [hd]
    ring

end sup

end LatticeFracture

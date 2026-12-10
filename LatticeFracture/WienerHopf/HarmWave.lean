/-
The wave behind the harmonic crack in explicit form.  The coefficients of the wave in
`SupKData.wake_explicit` are expressed by the transform of the profile ahead of the tip at
the wave number `ξ₁` and the slope of the chain symbol there:

  `U'(η) = -k_p/(k-b) + (k_p ξ₁ / D) (U⁺(ξ₁) e^{-iξ₁η} + U⁺(-ξ₁) e^{iξ₁η}) + O(e^{3η})`,

`D = 2 b ξ₁ - 2 k sin ξ₁ > 0`.
-/
import LatticeFracture.WienerHopf.SupWake

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ σ B β : ℝ} {Lp Lm : ℂ → ℂ}

/-- Value of the reduced chain symbol at a real zero `x = ±ξ₁` of the symbol. -/
theorem KernelData.H4_root_val (h : KernelData k b kp ξ₁ ζ₁) {x : ℝ} (hx : x ^ 2 = ξ₁ ^ 2) :
    H4 k b ξ₁ (x : ℂ) = (((2 * k * Real.sin x - 2 * b * x) / (2 * x ^ 3) : ℝ) : ℂ) := by
  have hξ := h.hξ
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : ξ₁ ^ 2 = 0 := by rw [← hx]; ring
    exact hξ.ne' ((pow_eq_zero_iff (two_ne_zero)).mp this)
  have hP : HasDerivAt (fun ξ : ℂ => ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2))
      (2 * (x : ℂ) * ((x : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2) + (x : ℂ) ^ 2 * (2 * (x : ℂ))) (x : ℂ) := by
    have h1 := hasDerivAt_pow 2 (x : ℂ)
    have h2 := (hasDerivAt_pow 2 (x : ℂ)).sub_const ((ξ₁ : ℂ) ^ 2)
    have := h1.mul h2
    refine this.congr_deriv ?_
    push_cast; ring
  have hprod := hP.mul (h.H4_differentiable (x : ℂ)).hasDerivAt
  have hfun : (fun ξ : ℂ => ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * H4 k b ξ₁ ξ) = hC k b :=
    funext fun ξ => (h.hC_factor ξ).symm
  have hprod' : HasDerivAt (hC k b)
      ((2 * (x : ℂ) * ((x : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2) + (x : ℂ) ^ 2 * (2 * (x : ℂ)))
        * H4 k b ξ₁ (x : ℂ)
        + (x : ℂ) ^ 2 * ((x : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2) * deriv (H4 k b ξ₁) (x : ℂ)) (x : ℂ) := by
    rw [← hfun]; exact hprod
  have huniq := hprod'.unique (hC_hasDerivAt k b (x : ℂ))
  have hxc : (x : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2 = 0 := by
    rw [← ofReal_pow, ← ofReal_pow, hx]; ring
  rw [hxc] at huniq
  have hx3 : (2 * (x : ℂ) ^ 3) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 3 (ofReal_ne_zero.mpr hx0))
  push_cast
  rw [eq_div_iff hx3]
  linear_combination huniq

/-- On the real axis the numerator of the transform behind the tip is the transform ahead
times the bonded symbol over the reduced free symbol. -/
theorem WHData.NwF_real (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) (x : ℝ) :
    NwF ζ₁ Lp Lm (x : ℂ) = -(gC k b kp (x : ℂ) * Up Lp (x : ℂ)) / H4 k b ξ₁ (x : ℂ) := by
  have hσ := W.hσ
  obtain ⟨hH, hfac⟩ := W.fac (x : ℂ) (by simp only [ofReal_im, abs_zero]; exact hσ)
  have hg := W.kd.gC_factor (x : ℂ)
  have hI : (x : ℂ) + I ≠ 0 := W.add_I_ne_zero (by simp only [ofReal_im]; norm_num)
  have hep := Complex.exp_ne_zero (Lp (x : ℂ))
  unfold NwF Up
  rw [hg, hfac]
  field_simp
  ring_nf
  rw [I_sq]
  ring

section sup

variable (S : SupKData k b kp ξ₁ ζ₁ β)
include S

/-- **Explicit wave behind the harmonic crack.**  Same statement as
`SupKData.wake_explicit` with the wave coefficients expressed by the transform of the profile
ahead of the tip at `±ξ₁`. -/
theorem SupKData.wake_wave {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) :
    ∃ α₁ : ℂ, ∀ η : ℝ, η ≤ 0 →
      ‖UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η - ((((-(kp / (k - b)) : ℝ) : ℂ) * η + α₁ * I
        + (kp : ℂ) / ((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ)
          * (I * (Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) * cexp (-(I * ξ₁ * η))
            - Up (LpS k b kp ξ₁ ζ₁ β) ((-ξ₁ : ℝ) : ℂ) * cexp (-(I * (-ξ₁ : ℝ) * η))))))‖
        ≤ kp / k * (β * Real.exp 0.158 / (3 + β)) / 2.592 * Real.exp (3 * η) ∧
      ‖U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η - ((((-(kp / (k - b)) : ℝ) : ℂ)
        + (kp : ℂ) * ξ₁ / ((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ)
          * (Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) * cexp (-(I * ξ₁ * η))
            + Up (LpS k b kp ξ₁ ζ₁ β) ((-ξ₁ : ℝ) : ℂ) * cexp (-(I * (-ξ₁ : ℝ) * η)))))‖
        ≤ kp / k * (β * Real.exp 0.158) / 2.592 * Real.exp (3 * η) := by
  obtain ⟨α₁, h⟩ := S.wake_explicit W
  have kd := W.kd
  have hξ := kd.hξ
  have hD : 2 * b * ξ₁ - 2 * k * Real.sin ξ₁ ≠ 0 := by have := kd.free_deriv; linarith
  have hDc : ((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD
  have hξc : (ξ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hξ.ne'
  have hroot : hC k b (ξ₁ : ℂ) = 0 := by
    rw [hC_ofReal, kd.free_root]; simp
  have hroot' : hC k b ((-ξ₁ : ℝ) : ℂ) = 0 := by
    rw [hC_ofReal, Real.cos_neg, neg_sq, kd.free_root]; simp
  have hH1 : H4 k b ξ₁ (ξ₁ : ℂ) * (2 * (ξ₁ : ℂ) ^ 3)
      = -((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ) := by
    rw [kd.H4_root_val (x := ξ₁) rfl]
    push_cast
    field_simp
    ring
  have hH2 : H4 k b ξ₁ ((-ξ₁ : ℝ) : ℂ) * (2 * (ξ₁ : ℂ) ^ 3)
      = -((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ) := by
    rw [kd.H4_root_val (x := -ξ₁) (by ring), Real.sin_neg]
    push_cast
    field_simp
    ring
  have hHne1 : H4 k b ξ₁ (ξ₁ : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hH1; exact hDc (neg_eq_zero.mp hH1.symm)
  have hHne2 : H4 k b ξ₁ ((-ξ₁ : ℝ) : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hH2; exact hDc (neg_eq_zero.mp hH2.symm)
  have hN1 : NwF ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm ξ₁ / (2 * (ξ₁ : ℂ) ^ 3)
      = (kp : ℂ) / ((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ)
        * Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) := by
    rw [W.NwF_real ξ₁]
    unfold gC
    rw [hroot, add_zero, div_div, hH1]
    field_simp
  have hN2 : NwF ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm (-(ξ₁ : ℂ)) / (2 * (ξ₁ : ℂ) ^ 3)
      = (kp : ℂ) / ((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ)
        * Up (LpS k b kp ξ₁ ζ₁ β) ((-ξ₁ : ℝ) : ℂ) := by
    have e : (-(ξ₁ : ℂ)) = ((-ξ₁ : ℝ) : ℂ) := by push_cast; ring
    rw [e, W.NwF_real (-ξ₁)]
    unfold gC
    rw [hroot', add_zero, div_div, hH2]
    field_simp
  refine ⟨α₁, fun η hη => ?_⟩
  obtain ⟨h1, h2⟩ := h η hη
  rw [neg_div, hN1, hN2] at h1 h2
  constructor
  · refine le_of_eq_of_le ?_ h1
    congr 1
    ring
  · refine le_of_eq_of_le ?_ h2
    congr 1
    ring

end sup

end LatticeFracture

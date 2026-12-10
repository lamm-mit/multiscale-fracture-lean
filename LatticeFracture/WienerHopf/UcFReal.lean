/-
# The harmonic crack profile is real

If the plus factor has the reflection symmetry `conj (Lp (-conj ξ)) = Lp ξ` on the line of the
inverse transform, the profile `UcF` is real-valued.  The symmetry holds for the explicit
factor `LpS` of the glue `k/10` data.
-/
import LatticeFracture.WienerHopf.SupAhead
import LatticeFracture.WienerHopf.Solution

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- An inverse transform of a reflection-symmetric function is real. -/
theorem invT_conj_of_symm {G : ℂ → ℂ} {y : ℝ}
    (hs : ∀ x : ℝ, (starRingEnd ℂ) (G (((-x : ℝ) : ℂ) + y * I)) = G ((x : ℂ) + y * I)) (η : ℝ) :
    (starRingEnd ℂ) (invT G y η) = invT G y η := by
  unfold invT
  rw [map_mul, ← integral_conj]
  have h1 : (starRingEnd ℂ) (1 / (2 * (Real.pi : ℂ))) = 1 / (2 * (Real.pi : ℂ)) := by
    have e : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    rw [e, conj_ofReal]
  rw [h1]
  congr 1
  rw [← integral_neg_eq_self (fun x : ℝ => G ((x : ℂ) + y * I)
    * cexp (-(I * ((x : ℂ) + y * I) * η))) volume]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have hx := hs (-x)
  rw [neg_neg] at hx
  rw [map_mul, hx, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_mul, map_add, conj_I, conj_ofReal]
  push_cast
  ring

theorem hC_conj_neg (k b : ℝ) (ξ : ℂ) :
    (starRingEnd ℂ) (hC k b (-(starRingEnd ℂ) ξ)) = hC k b ξ := by
  unfold hC
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, conj_ofReal, map_ofNat,
    ← Complex.cos_conj, Complex.conj_conj, Complex.cos_neg]
  ring

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

/-- **The harmonic crack profile is real** when the plus factor is reflection-symmetric. -/
theorem WHData.UcF_conj (hsym : ∀ ξ : ℂ, -(σ / 2) ≤ ξ.im → (starRingEnd ℂ) (Lp (-(starRingEnd ℂ) ξ)) = Lp ξ)
    (η : ℝ) : (starRingEnd ℂ) (UcF k b kp σ Lp η) = UcF k b kp σ Lp η := by
  unfold UcF
  refine invT_conj_of_symm (fun x => ?_) η
  have e : (((-x : ℝ) : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = -(starRingEnd ℂ) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) := by
    simp only [map_add, map_mul, conj_I, conj_ofReal]
    push_cast
    ring
  rw [e]
  set ξ : ℂ := (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I with hξ
  have h0 : (starRingEnd ℂ) (Lp 0) = Lp 0 := by
    have := hsym 0 (by simp; linarith [W.hσ])
    simpa using this
  unfold Phi Up cN
  rw [map_div₀, map_neg, map_mul, conj_ofReal, hC_conj_neg, map_div₀, map_mul, map_mul, conj_I,
    ← Complex.exp_conj, ← Complex.exp_conj, h0, hsym ξ (by rw [hξ, line_im]; linarith [W.hσ]), map_add, map_neg, Complex.conj_conj,
    conj_I]
  have : -I * cexp (Lp 0) / ((-ξ + -I) * cexp (Lp ξ)) = I * cexp (Lp 0) / ((ξ + I) * cexp (Lp ξ)) := by
    rw [show (-ξ + -I) * cexp (Lp ξ) = -((ξ + I) * cexp (Lp ξ)) by ring, neg_mul, neg_div_neg_eq]
  rw [this]

theorem WHData.UcF_im (hsym : ∀ ξ : ℂ, -(σ / 2) ≤ ξ.im → (starRingEnd ℂ) (Lp (-(starRingEnd ℂ) ξ)) = Lp ξ)
    (η : ℝ) : (UcF k b kp σ Lp η).im = 0 :=
  Complex.conj_eq_iff_im.mp (W.UcF_conj hsym η)

end

/-- Reflection symmetry of a Laplace transform of a real function. -/
theorem lap_conj_neg {f : ℝ → ℂ} (hf : ∀ s, (starRingEnd ℂ) (f s) = f s) (ξ : ℂ) :
    (starRingEnd ℂ) (lap f (-(starRingEnd ℂ) ξ)) = lap f ξ := by
  unfold lap
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  beta_reduce
  rw [map_mul, hf, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, conj_I, conj_ofReal, Complex.conj_conj]
  ring

/-- **Reflection symmetry of the plus factor of the glue `k/10` data.** -/
theorem SupKData.LpS_symm {k b kp ξ₁ ζ₁ β : ℝ} (S : SupKData k b kp ξ₁ ζ₁ β) {ξ : ℂ}
    (h : -(β / 2) ≤ ξ.im) :
    (starRingEnd ℂ) (LpS k b kp ξ₁ ζ₁ β (-(starRingEnd ℂ) ξ)) = LpS k b kp ξ₁ ζ₁ β ξ := by
  unfold LpS
  rw [map_add, lap_conj_neg (lamF_conj_real (fun x => by rw [S.wS_real, conj_ofReal])
    (fun x => by rw [← Complex.ofReal_neg, S.wS_real, S.wS_real, ellR_neg]))]
  congr 1
  unfold mobF
  have hpos := mob_re_pos S.hβ S.beta_le_one (ξ := -(starRingEnd ℂ) ξ) (by simpa using h)
  have harg : ((-(starRingEnd ℂ) ξ + β * I) / (-(starRingEnd ℂ) ξ + I)).arg ≠ Real.pi := by
    intro hh
    have := Complex.arg_eq_pi_iff.mp hh
    linarith [this.1]
  rw [← Complex.log_conj _ harg]
  congr 1
  simp only [map_div₀, map_add, map_neg, map_mul, conj_I, conj_ofReal, Complex.conj_conj]
  rw [show -ξ + (β : ℂ) * -I = -(ξ + β * I) by ring, show -ξ + -I = -(ξ + I) by ring,
    neg_div_neg_eq]

/-- **The harmonic crack profile of the glue `k/10` data is real.** -/
theorem SupKData.UcF_im {k b kp ξ₁ ζ₁ β σ B : ℝ} {Lm : ℂ → ℂ} (S : SupKData k b kp ξ₁ ζ₁ β)
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hσ : σ ≤ β) (η : ℝ) :
    (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).im = 0 :=
  W.UcF_im (fun ξ h => S.LpS_symm (by linarith)) η

/-- A real multiple structure: `z · UcF` has real part `z.re · Re UcF`. -/
theorem SupKData.mul_UcF_re {k b kp ξ₁ ζ₁ β σ B : ℝ} {Lm : ℂ → ℂ} (S : SupKData k b kp ξ₁ ζ₁ β)
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hσ : σ ≤ β) (z : ℂ) (η : ℝ) :
    (z * UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re
      = z.re * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re := by
  rw [Complex.mul_re, S.UcF_im W hσ η, mul_zero, sub_zero]

end LatticeFracture

/-
# The harmonic crack profile does not depend on the line of its inverse transform

`UcF k b kp σ' Lp = UcF k b kp σ Lp` for `0 < σ' ≤ σ` (contour shift inside the lower half of
the strip, where `Φ` is analytic), and the same for the derivative `U1cF`.
-/
import LatticeFracture.WienerHopf.WakeExplicit
import LatticeFracture.WienerHopf.ForceRight
import LatticeFracture.WienerHopf.StiffSplit

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

theorem WHData.UcF_mono {σ' : ℝ} (h0 : 0 < σ') (h1 : σ' ≤ σ) :
    UcF k b kp σ' Lp = UcF k b kp σ Lp := by
  have hk := W.kd.hk
  have hb := W.kd.hb
  have hkp := W.kd.hkp
  have hσ := W.hσ
  have hσh := W.hσh
  funext η
  unfold UcF
  have hband : ∀ ξ : ℂ, -(σ / 4) ≤ ξ.im → ξ.im ≤ -(σ' / 4) → |ξ.im| < σ ∧ ξ.im ≠ 0 := by
    intro ξ a1 a2
    refine ⟨by rw [abs_lt]; constructor <;> linarith, by linarith⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + 50 * k / b := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]; have : 0 ≤ 50 * k / b := by positivity
    linarith
  obtain ⟨K', hK'⟩ := band_bound_of_far (Ψ := Phi k b kp Lp) (y₁ := -(σ / 4)) (y₂ := -(σ' / 4))
    (K := 4 * kp * (Real.exp B * Real.exp B) / b) hX1
    (fun ξ a1 a2 => (W.Phi_differentiableAt (hband ξ a1 a2).1 (hband ξ a1 a2).2).continuousAt)
    (fun ξ a1 a2 a3 => by
      have hlow := hC_far_band hk hb (ξ := ξ) (by rw [abs_le]; constructor <;> linarith)
        (by rw [← hX]; exact a3)
      have hx0 : 0 < |ξ.re| := by linarith
      have hp : 0 < b / 2 * |ξ.re| ^ 2 := by positivity
      have hup := W.Up_bdd (ξ := ξ) (by linarith)
      have hhalf : 1 / 2 ≤ ‖ξ + I‖ := half_le_norm_add_I (by linarith)
      have hE : 0 ≤ Real.exp B * Real.exp B := by positivity
      have hup2 : ‖Up Lp ξ‖ ≤ 2 * (Real.exp B * Real.exp B) := by
        refine hup.trans ?_
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      unfold Phi
      rw [norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg hkp.le,
        div_le_div_iff₀ (lt_of_lt_of_le hp hlow) (by positivity)]
      calc kp * ‖Up Lp ξ‖ * |ξ.re| ^ 2
          ≤ kp * (2 * (Real.exp B * Real.exp B)) * |ξ.re| ^ 2 := by gcongr
        _ = 4 * kp * (Real.exp B * Real.exp B) / b * (b / 2 * |ξ.re| ^ 2) := by field_simp; ring
        _ ≤ 4 * kp * (Real.exp B * Real.exp B) / b * ‖hC k b ξ‖ :=
            mul_le_mul_of_nonneg_left hlow (by positivity))
  rw [invT_eq_lineInt, invT_eq_lineInt]
  refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
  symm
  have hK0 : 0 ≤ K' := by
    have := (norm_nonneg _).trans (hK' (((-(σ / 4) : ℝ) : ℂ) * I) (by simp) (by simp; linarith))
    simpa using this
  refine lineInt_eq (y₁ := -(σ / 4)) (y₂ := -(σ' / 4)) (K := K' * Real.exp (σ / 4 * |η|))
    (by linarith) (fun ξ a1 a2 => ?_) (fun ξ a1 a2 => ?_)
  · exact (W.Phi_differentiableAt (hband ξ a1 a2).1 (hband ξ a1 a2).2).mul (by fun_prop)
  · rw [norm_mul, norm_cexp_neg_I_mul, mul_div_right_comm]
    have hE : Real.exp (ξ.im * η) ≤ Real.exp (σ / 4 * |η|) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : ξ.im * η ≤ |ξ.im * η| := le_abs_self _
      rw [abs_mul] at h1
      have h2 : |ξ.im| ≤ σ / 4 := by rw [abs_le]; constructor <;> linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    exact mul_le_mul (hK' ξ a1 a2) hE (Real.exp_nonneg _) (by positivity)

theorem WHData.U1cF_mono {σ' : ℝ} (h0 : 0 < σ') (h1 : σ' ≤ σ) :
    U1cF k b kp σ' Lp = U1cF k b kp σ Lp := by
  funext η
  have a1 := (W.mono h0 h1).UcF_hasDerivAt η
  rw [W.UcF_mono h0 h1] at a1
  exact a1.unique (W.UcF_hasDerivAt η)

end

end LatticeFracture

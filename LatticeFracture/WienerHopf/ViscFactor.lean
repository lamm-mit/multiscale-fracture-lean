/-
# Wiener–Hopf factorization of the viscous kernel

`gV = qV (ξ² + 1) exp(L₊) exp(L₋)` on a strip, with `L₊` analytic and bounded in the upper
half plane (down to `-σ/2`) and `L₋` in the lower one.  `ViscWH` packages the data used to
build the profile of the steady crack with bond viscosity.
-/
import LatticeFracture.WienerHopf.ViscKernel
import LatticeFracture.WienerHopf.Factor

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp c : ℝ}

/-- **Wiener–Hopf factorization of the viscous kernel.** -/
theorem ViscData.factorization (h : ViscData k b kp c) :
    ∃ (σ B : ℝ) (Lp Lm : ℂ → ℂ), 0 < σ ∧ σ ≤ 1 / 2 ∧
      (∀ ξ : ℂ, -σ < ξ.im → DifferentiableAt ℂ Lp ξ) ∧
      (∀ ξ : ℂ, ξ.im < σ → DifferentiableAt ℂ Lm ξ) ∧
      (∀ ξ : ℂ, -(σ / 2) ≤ ξ.im → ‖Lp ξ‖ ≤ B) ∧
      (∀ ξ : ℂ, ξ.im ≤ σ / 2 → ‖Lm ξ‖ ≤ B) ∧
      ∀ ξ : ℂ, |ξ.im| < σ → qV k b c ξ ≠ 0 ∧
        gV k b kp c ξ = qV k b c ξ * (ξ ^ 2 + 1) * cexp (Lp ξ) * cexp (Lm ξ) := by
  obtain ⟨σ, K, hσ, hσh, hstrip⟩ := h.kernel_strip
  have hd : ∀ ξ : ℂ, |ξ.im| ≤ σ →
      DifferentiableAt ℂ (fun ξ => Complex.log (MV k b kp c ξ)) ξ := by
    intro ξ hξ
    obtain ⟨hH, hslit, -⟩ := hstrip ξ hξ
    have hE := sq_add_one_ne_zero (hξ.trans hσh)
    have hM : DifferentiableAt ℂ (MV k b kp c) ξ := by
      unfold MV
      exact (gV_differentiable k b kp c ξ).div ((qV_differentiable k b c ξ).mul (by fun_prop))
        (mul_ne_zero hH hE)
    exact hM.clog hslit
  obtain ⟨Lp, Lm, hLp, hLm, hbp, hbm, -, hsum⟩ :=
    additive_split hσ hd (fun ξ hξ => (hstrip ξ hξ).2.2)
  refine ⟨σ, K / σ, Lp, Lm, hσ, hσh, hLp, hLm, hbp, hbm, fun ξ hξ => ?_⟩
  obtain ⟨hH, hslit, -⟩ := hstrip ξ hξ.le
  have hE := sq_add_one_ne_zero (hξ.le.trans hσh)
  refine ⟨hH, ?_⟩
  have h1 : cexp (Lp ξ) * cexp (Lm ξ) = MV k b kp c ξ := by
    rw [← Complex.exp_add, ← hsum ξ hξ, Complex.exp_log (slitPlane_ne_zero hslit)]
  rw [mul_assoc, h1]
  unfold MV
  field_simp

/-- The Wiener–Hopf factorization data of the viscous chain. -/
structure ViscWH (k b kp c σ B : ℝ) (Lp Lm : ℂ → ℂ) : Prop where
  vd : ViscData k b kp c
  hσ : 0 < σ
  hσh : σ ≤ 1 / 2
  Lp_diff : ∀ ξ : ℂ, -σ < ξ.im → DifferentiableAt ℂ Lp ξ
  Lm_diff : ∀ ξ : ℂ, ξ.im < σ → DifferentiableAt ℂ Lm ξ
  Lp_bdd : ∀ ξ : ℂ, -(σ / 2) ≤ ξ.im → ‖Lp ξ‖ ≤ B
  Lm_bdd : ∀ ξ : ℂ, ξ.im ≤ σ / 2 → ‖Lm ξ‖ ≤ B
  fac : ∀ ξ : ℂ, |ξ.im| < σ → qV k b c ξ ≠ 0 ∧
    gV k b kp c ξ = qV k b c ξ * (ξ ^ 2 + 1) * cexp (Lp ξ) * cexp (Lm ξ)

theorem ViscData.exists_ViscWH (h : ViscData k b kp c) :
    ∃ (σ B : ℝ) (Lp Lm : ℂ → ℂ), ViscWH k b kp c σ B Lp Lm := by
  obtain ⟨σ, B, Lp, Lm, h1, h2, h3, h4, h5, h6, h7⟩ := h.factorization
  exact ⟨σ, B, Lp, Lm, h, h1, h2, h3, h4, h5, h6, h7⟩

/-- On the strip, away from the real axis... and on it except at the origin, the free
viscous symbol does not vanish. -/
theorem ViscWH.hV_ne_zero {σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : ViscWH k b kp c σ B Lp Lm) {ξ : ℂ}
    (h : |ξ.im| < σ) (h0 : ξ ≠ 0) : hV k b c ξ ≠ 0 := by
  rw [hV_eq]
  exact mul_ne_zero (pow_ne_zero 2 h0) (W.fac ξ h).1

/-- The Wiener–Hopf equation in multiplicative form: with `U₊ = c_N / ((ξ + i) exp L₊)`,
`gV U₊ = hV · (c_N (ξ - i) exp L₋ / ξ²)` on the strip. -/
theorem ViscWH.split_eq {σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : ViscWH k b kp c σ B Lp Lm) {ξ : ℂ}
    (h : |ξ.im| < σ) (h0 : ξ ≠ 0) (cn : ℂ) :
    gV k b kp c ξ * (cn / ((ξ + I) * cexp (Lp ξ)))
      = hV k b c ξ * (cn * (ξ - I) * cexp (Lm ξ) / ξ ^ 2) := by
  obtain ⟨hq, hfac⟩ := W.fac ξ h
  have hI : ξ + I ≠ 0 := by
    intro h1
    have : ξ = -I := eq_neg_of_add_eq_zero_left h1
    rw [this] at h
    have := W.hσh
    norm_num at h
    linarith
  have hfacI : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by
    have : (ξ + I) * (ξ - I) = ξ ^ 2 - I ^ 2 := by ring
    rw [this, I_sq]; ring
  rw [hfac, hV_eq, hfacI]
  have he := Complex.exp_ne_zero (Lp ξ)
  field_simp

end LatticeFracture

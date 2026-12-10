/-
The periodic orbit for a general period `T` and switch time `τ` (switching bond `-1`: phase A
has stiff bonds from `-1` on, phase B from `0` on).  Everything is derived from the
contraction property `Contr T τ` (a bounded inverse of `1 - L`), which the certificates provide.
-/
import LatticeFracture.Range.Contract
import LatticeFracture.Period.Orbit

namespace LatticeFracture.Range

open LatticeFracture.Cert Finset
open LatticeFracture.Period (E e₀ e₀_apply genOp shiftOp projOp proj_apply proj_eq_self
  exp_apply_zero shift_apply_zero continuous_exp_smul apost_bound isUnit_one_sub_of_pow)

/-- The period map for period `T` and switch time `τ`. -/
noncomputable def Mτ (T τ : ℝ) : E →L[ℝ] E := periodOpN (2 ^ 256) (-1) τ (T - τ)

/-- Its linear part (constant coordinate removed). -/
noncomputable def Lτ (T τ : ℝ) : E →L[ℝ] E := linOpN (2 ^ 256) (-1) τ (T - τ)

theorem Lτ_eq (T τ : ℝ) : Lτ T τ = Mτ T τ * projOp (2 ^ 256) := rfl

/-- The contraction property of the linear period map, as a bound for the inverse of
`1 - L`: this is what 32 contracting periods give, and it is stable under small changes of
the period and of the switch time. -/
structure Contr (T τ : ℝ) : Prop where
  isUnit : IsUnit (1 - Lτ T τ)
  apost : ∀ y : E, ‖y‖ ≤ 1410 * ‖y - Lτ T τ y‖

/-- Contraction of `n` periods with the partial geometric sum. -/
theorem Contr.of_pow {T τ : ℝ} (n : ℕ) (ρ κ : ℝ) (hρ : ‖Lτ T τ ^ n‖ ≤ ρ) (hρ1 : ρ < 1)
    (hκ : ‖∑ i ∈ range n, Lτ T τ ^ i‖ ≤ κ) (hC : κ ≤ 1410 * (1 - ρ)) : Contr T τ := by
  refine ⟨isUnit_one_sub_of_pow (Lτ T τ) n (lt_of_le_of_lt hρ hρ1), fun y => ?_⟩
  have h := apost_bound (Lτ T τ) n ρ κ hρ hρ1 hκ y (y - Lτ T τ y) rfl
  refine le_trans h ?_
  rw [div_le_iff₀ (by linarith)]
  have h0 := norm_nonneg (y - Lτ T τ y)
  nlinarith

/-- A bounded inverse is stable: if `1 - L₀` is invertible with `‖y‖ ≤ C₀ ‖y - L₀ y‖` and the
linear period map is within `d` of `L₀`, the contraction property holds. -/
theorem Contr.of_near {T τ : ℝ} (L₀ : E →L[ℝ] E) (C₀ d : ℝ) (hu : IsUnit (1 - L₀))
    (ha : ∀ y : E, ‖y‖ ≤ C₀ * ‖y - L₀ y‖) (hd : ‖Lτ T τ - L₀‖ ≤ d) (hC0 : 0 ≤ C₀)
    (h1 : C₀ * d < 1) (hC : C₀ ≤ 1410 * (1 - C₀ * d)) : Contr T τ := by
  have hd0 : 0 ≤ d := le_trans (norm_nonneg _) hd
  obtain ⟨u, hu'⟩ := hu
  set R : E →L[ℝ] E := ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) with hR
  have hRl : R * (1 - L₀) = 1 := by rw [hR, ← hu']; exact u.inv_mul
  have hRr : (1 - L₀) * R = 1 := by rw [hR, ← hu']; exact u.mul_inv
  have nR : ‖R‖ ≤ C₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun y => ?_
    have := ha (R y)
    have e : R y - L₀ (R y) = ((1 - L₀) * R) y := rfl
    rw [e, hRr] at this
    exact this
  set Δ := Lτ T τ - L₀ with hΔ
  have nRΔ : ‖R * Δ‖ ≤ C₀ * d :=
    le_trans (norm_mul_le _ _) (mul_le_mul nR hd (norm_nonneg _) hC0)
  have e1 : 1 - Lτ T τ = (1 - L₀) * (1 - R * Δ) := by
    have : (1 - L₀) * (1 - R * Δ) = (1 - L₀) - ((1 - L₀) * R) * Δ := by noncomm_ring
    rw [this, hRr, hΔ]; noncomm_ring
  refine ⟨?_, fun y => ?_⟩
  · rw [e1, ← hu']
    exact u.isUnit.mul (Units.oneSub (R * Δ) (lt_of_le_of_lt nRΔ h1)).isUnit
  · have h2 := ha y
    have e : y - L₀ y = (y - Lτ T τ y) + Δ y := by
      simp only [hΔ, ContinuousLinearMap.sub_apply]; abel
    have h3 : ‖y - L₀ y‖ ≤ ‖y - Lτ T τ y‖ + d * ‖y‖ := by
      rw [e]
      refine le_trans (norm_add_le _ _) (add_le_add le_rfl ?_)
      exact le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    have hy := norm_nonneg y
    have hr := norm_nonneg (y - Lτ T τ y)
    have h4 : (1 - C₀ * d) * ‖y‖ ≤ C₀ * ‖y - Lτ T τ y‖ := by nlinarith
    have h5 : 0 < 1 - C₀ * d := by linarith
    nlinarith

private theorem hB256 : 1535 < 2 ^ 256 := by norm_num

theorem Mτ_apply_zero (T τ : ℝ) (x : E) : Mτ T τ x 0 = x 0 := by
  unfold Mτ periodOpN
  simp only [ContinuousLinearMap.mul_apply]
  rw [shift_apply_zero (by omega), exp_apply_zero hB256 (Or.inr (Or.inr (by norm_num))),
    exp_apply_zero hB256 (Or.inr (Or.inl rfl))]

variable {T τ : ℝ}

/-- The fixed point of the affine period map (constant coordinate equal to 1). -/
noncomputable def xstar (T τ : ℝ) : E := e₀ + Ring.inverse (1 - Lτ T τ) (Mτ T τ e₀ - e₀)

private theorem ystar_spec (h : Contr T τ) :
    let y := Ring.inverse (1 - Lτ T τ) (Mτ T τ e₀ - e₀)
    y - Lτ T τ y = Mτ T τ e₀ - e₀ ∧ y 0 = 0 := by
  intro y
  have hu := h.isUnit
  have h1 : (1 - Lτ T τ) * Ring.inverse (1 - Lτ T τ) = 1 := Ring.mul_inverse_cancel _ hu
  have h2 : y - Lτ T τ y = Mτ T τ e₀ - e₀ := by
    have e : ((1 - Lτ T τ) * Ring.inverse (1 - Lτ T τ)) (Mτ T τ e₀ - e₀) = Mτ T τ e₀ - e₀ := by
      rw [h1]; rfl
    exact e
  refine ⟨h2, ?_⟩
  have h3 : y 0 = (Mτ T τ e₀ - e₀) 0 + Lτ T τ y 0 := by
    have := congrArg (fun z : E => z 0) h2
    simp only [Period.E.sub_apply] at this
    simp only [Period.E.sub_apply]
    linarith
  rw [h3, Lτ_eq]
  simp only [Period.E.sub_apply, ContinuousLinearMap.mul_apply, Mτ_apply_zero, e₀_apply, if_true,
    proj_apply (by norm_num : 1 < 2 ^ 256)]
  norm_num

theorem xstar_zero (h : Contr T τ) : xstar T τ 0 = 1 := by
  have := (ystar_spec h).2
  unfold xstar
  simp only [Period.E.add_apply, e₀_apply, if_true]
  rw [this, add_zero]

/-- **The periodic orbit exists**: `xstar T τ` is a fixed point of the period map. -/
theorem xstar_fixed (h : Contr T τ) : Mτ T τ (xstar T τ) = xstar T τ := by
  obtain ⟨h1, h2⟩ := ystar_spec h
  unfold xstar
  set y := Ring.inverse (1 - Lτ T τ) (Mτ T τ e₀ - e₀) with hy
  have hL : Lτ T τ y = Mτ T τ y := by
    rw [Lτ_eq, ContinuousLinearMap.mul_apply, proj_eq_self (by norm_num) h2]
  rw [map_add, ← hL]
  have : Lτ T τ y = y - (Mτ T τ e₀ - e₀) := by rw [← h1]; abel
  rw [this]; abel

/-- **A posteriori bound** for an approximate fixed point with constant coordinate 1. -/
theorem xstar_apost (h : Contr T τ) (x : E) (hx : x 0 = 1) :
    ‖xstar T τ - x‖ ≤ 141 * ‖Mτ T τ x - x‖ / (1 - 9 / 10) := by
  have hd0 : (xstar T τ - x) 0 = 0 := by simp [xstar_zero h, hx]
  have hL : Lτ T τ (xstar T τ - x) = Mτ T τ (xstar T τ - x) := by
    rw [Lτ_eq, ContinuousLinearMap.mul_apply, proj_eq_self (by norm_num) hd0]
  have h1 := h.apost (xstar T τ - x)
  have e : xstar T τ - x - Lτ T τ (xstar T τ - x) = Mτ T τ x - x := by
    rw [hL, map_sub, xstar_fixed h]; abel
  rw [e] at h1
  refine le_trans h1 (le_of_eq ?_)
  ring

/-! ### Continuity in the switch time -/

theorem continuous_Mτ (T : ℝ) : Continuous (Mτ T) := by
  unfold Mτ periodOpN
  refine continuous_const.mul (Continuous.mul ?_ (continuous_exp_smul _))
  exact (continuous_exp_smul _).comp (continuous_const.sub continuous_id)

theorem continuous_Lτ (T : ℝ) : Continuous (Lτ T) := by
  have : Lτ T = fun τ => Mτ T τ * projOp (2 ^ 256) := rfl
  rw [this]
  exact (continuous_Mτ T).mul continuous_const

theorem continuousAt_xstar (h : Contr T τ) : ContinuousAt (xstar T) τ := by
  have hu := h.isUnit
  have hinv : ContinuousAt (fun s => Ring.inverse (1 - Lτ T s)) τ := by
    have h1 : ContinuousAt (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (1 - Lτ T τ) := by
      have := NormedRing.inverse_continuousAt hu.unit
      simpa using this
    exact ContinuousAt.comp (g := Ring.inverse) h1
      (continuous_const.sub (continuous_Lτ T)).continuousAt
  have hc : ContinuousAt (fun s => Mτ T s e₀ - e₀) τ :=
    (((continuous_Mτ T).clm_apply continuous_const).sub continuous_const).continuousAt
  exact continuousAt_const.add (hinv.clm_apply hc)

end LatticeFracture.Range

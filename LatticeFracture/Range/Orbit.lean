/-
The periodic orbit for a general period `T` and switch time `τ` (switching bond `-1`: phase A
has stiff bonds from `-1` on, phase B from `0` on).  Everything is derived from the
contraction property `Contr T τ` of 32 periods, which the certificates provide.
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

/-- Contraction of 32 periods, with the partial geometric sum. -/
structure Contr (T τ : ℝ) : Prop where
  pow : ‖Lτ T τ ^ 32‖ ≤ 9 / 10
  geom : ‖∑ i ∈ range 32, Lτ T τ ^ i‖ ≤ 141

private theorem hB256 : 1535 < 2 ^ 256 := by norm_num

theorem Mτ_apply_zero (T τ : ℝ) (x : E) : Mτ T τ x 0 = x 0 := by
  unfold Mτ periodOpN
  simp only [ContinuousLinearMap.mul_apply]
  rw [shift_apply_zero (by omega), exp_apply_zero hB256 (Or.inr (Or.inr (by norm_num))),
    exp_apply_zero hB256 (Or.inr (Or.inl rfl))]

variable {T τ : ℝ}

theorem Contr.isUnit (h : Contr T τ) : IsUnit (1 - Lτ T τ) :=
  isUnit_one_sub_of_pow (Lτ T τ) 32 (lt_of_le_of_lt h.pow (by norm_num))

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
  refine apost_bound (Lτ T τ) 32 (9 / 10) 141 h.pow (by norm_num) h.geom _ _ ?_
  rw [hL, map_sub, xstar_fixed h]
  abel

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

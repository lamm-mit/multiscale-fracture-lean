/-
The periodic orbit: flows as solutions of the weighted lattice equations, the fixed point of
the affine period map for every switch time in the interval, a posteriori bound, continuity.
-/
import LatticeFracture.Period.Contract32
import LatticeFracture.Period.ShiftSpec
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

namespace LatticeFracture.Period

open LatticeFracture.Cert

/-- Evaluation at an index, as a continuous linear functional. -/
noncomputable def E.eval (p : ℤ) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    (fun x => by rw [one_mul]; exact E.abs_apply_le_norm x p)

@[simp] theorem E.eval_apply (p : ℤ) (x : E) : E.eval p x = x p := rfl

/-- The flow `t ↦ exp (t A) x` solves `ẋ = A x`. -/
theorem hasDerivAt_flow (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) x) (A (NormedSpace.exp (t • A) x)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  have := h.clm_apply (hasDerivAt_const t x)
  simpa using this

theorem hasDerivAt_flow_apply (A : E →L[ℝ] E) (x : E) (p : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) x p) (A (NormedSpace.exp (t • A) x) p) t :=
  (E.eval p).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_flow A x t)

theorem continuous_exp_smul (A : E →L[ℝ] E) :
    Continuous fun s : ℝ => NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).continuousAt

variable {B : ℕ} {ns : ℤ}

/-- The flows keep the constant coordinate. -/
theorem exp_apply_zero (hB : 1535 < B) (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (t : ℝ) (x : E) :
    NormedSpace.exp (t • genOp B ns) x 0 = x 0 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • genOp B ns) x 0) 0 s := by
    intro s
    have := hasDerivAt_flow_apply (genOp B ns) x 0 s
    rwa [show genOp B ns (NormedSpace.exp (s • genOp B ns) x) 0 = 0 from
      gen_apply_zero hB hns _] at this
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  rw [hc]
  simp

/-- The period map keeps the constant coordinate. -/
theorem periodOp_apply_zero (hB : 1535 < B) (t1 t2 : ℝ) (x : E) :
    periodOp B t1 t2 x 0 = x 0 := by
  unfold periodOp
  simp only [ContinuousLinearMap.mul_apply]
  rw [shift_apply_zero (by omega), exp_apply_zero hB (Or.inr (Or.inl rfl)), exp_apply_zero hB (Or.inl rfl)]

/-- The unit vector of the constant coordinate. -/
noncomputable def e₀ : E :=
  E.mk (fun p => if p = 0 then 1 else 0) 1 (fun p => by split_ifs <;> simp)

@[simp] theorem e₀_apply (p : ℤ) : e₀ p = if p = 0 then 1 else 0 := rfl

theorem proj_eq_self (hB : 1 < B) {y : E} (h : y 0 = 0) : projOp B y = y := by
  ext p
  rw [proj_apply hB]
  split_ifs with hp
  · rw [hp, h]
  · rfl

/-! ### The fixed point -/

/-- The period map at switch time `τ` (base `2^256` only names the tables used in the proof). -/
noncomputable def Mτ (τ : ℝ) : E →L[ℝ] E := periodOp (2 ^ 256) τ (20 / 19 - τ)

theorem Lτ_eq (τ : ℝ) : Lτ τ = Mτ τ * projOp (2 ^ 256) := rfl

private theorem hB256 : 1535 < 2 ^ 256 := by norm_num

theorem Mτ_apply_zero (τ : ℝ) (x : E) : Mτ τ x 0 = x 0 := periodOp_apply_zero hB256 _ _ x

/-- The fixed point of the affine period map (constant coordinate equal to 1). -/
noncomputable def xstar (τ : ℝ) : E := e₀ + Ring.inverse (1 - Lτ τ) (Mτ τ e₀ - e₀)

private theorem ystar_spec {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) :
    let y := Ring.inverse (1 - Lτ τ) (Mτ τ e₀ - e₀)
    y - Lτ τ y = Mτ τ e₀ - e₀ ∧ y 0 = 0 := by
  intro y
  have hu := isUnit_one_sub_Lτ h
  have h1 : (1 - Lτ τ) * Ring.inverse (1 - Lτ τ) = 1 := Ring.mul_inverse_cancel _ hu
  have h2 : y - Lτ τ y = Mτ τ e₀ - e₀ := by
    have e : ((1 - Lτ τ) * Ring.inverse (1 - Lτ τ)) (Mτ τ e₀ - e₀) = Mτ τ e₀ - e₀ := by
      rw [h1]; rfl
    exact e
  refine ⟨h2, ?_⟩
  have h3 : y 0 = (Mτ τ e₀ - e₀) 0 + Lτ τ y 0 := by
    have := congrArg (fun z : E => z 0) h2
    simp only [E.sub_apply] at this
    simp only [E.sub_apply]
    linarith
  rw [h3, Lτ_eq]
  simp only [E.sub_apply, ContinuousLinearMap.mul_apply, Mτ_apply_zero, e₀_apply, if_true,
    proj_apply (by norm_num : 1 < 2 ^ 256)]
  norm_num

theorem xstar_zero {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) : xstar τ 0 = 1 := by
  have := (ystar_spec h).2
  unfold xstar
  simp only [E.add_apply, e₀_apply, if_true]
  rw [this, add_zero]

/-- **The periodic orbit exists**: `xstar τ` is a fixed point of the period map. -/
theorem xstar_fixed {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) : Mτ τ (xstar τ) = xstar τ := by
  obtain ⟨h1, h2⟩ := ystar_spec h
  unfold xstar
  set y := Ring.inverse (1 - Lτ τ) (Mτ τ e₀ - e₀) with hy
  have hL : Lτ τ y = Mτ τ y := by
    rw [Lτ_eq, ContinuousLinearMap.mul_apply, proj_eq_self (by norm_num) h2]
  rw [map_add, ← hL]
  have : Lτ τ y = y - (Mτ τ e₀ - e₀) := by rw [← h1]; abel
  rw [this]; abel

/-- **A posteriori bound** for an approximate fixed point with constant coordinate 1. -/
theorem xstar_apost {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) (x : E) (hx : x 0 = 1) :
    ‖xstar τ - x‖ ≤ 141 * ‖Mτ τ x - x‖ / (1 - 807 / 1000) := by
  have hd0 : (xstar τ - x) 0 = 0 := by simp [xstar_zero h, hx]
  have hL : Lτ τ (xstar τ - x) = Mτ τ (xstar τ - x) := by
    rw [Lτ_eq, ContinuousLinearMap.mul_apply, proj_eq_self (by norm_num) hd0]
  refine apost_bound (Lτ τ) 32 (807 / 1000) 141 (norm_Lτ_pow32 h) (by norm_num) (norm_Lτ_geom h)
    _ _ ?_
  rw [hL, map_sub, xstar_fixed h]
  abel

/-! ### Continuity in the switch time -/

theorem continuous_Mτ : Continuous Mτ := by
  unfold Mτ periodOp
  refine continuous_const.mul (Continuous.mul ?_ (continuous_exp_smul _))
  exact (continuous_exp_smul _).comp (continuous_const.sub continuous_id)

theorem continuous_Lτ : Continuous Lτ := by
  have : Lτ = fun τ => Mτ τ * projOp (2 ^ 256) := rfl
  rw [this]
  exact continuous_Mτ.mul continuous_const

theorem continuousAt_xstar {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) : ContinuousAt xstar τ := by
  have hu := isUnit_one_sub_Lτ h
  have hinv : ContinuousAt (fun s => Ring.inverse (1 - Lτ s)) τ := by
    have h1 : ContinuousAt (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E)) (1 - Lτ τ) := by
      have := NormedRing.inverse_continuousAt hu.unit
      simpa using this
    exact ContinuousAt.comp (g := Ring.inverse) h1
      (continuous_const.sub continuous_Lτ).continuousAt
  have hc : ContinuousAt (fun s => Mτ s e₀ - e₀) τ :=
    ((continuous_Mτ.clm_apply continuous_const).sub continuous_const).continuousAt
  exact continuousAt_const.add (hinv.clm_apply hc)

end LatticeFracture.Period

/-
Fixed points of an affine map whose linear part has a contracting power: invertibility of
`1 - L`, norm of the partial geometric sum, a posteriori bound, continuity in a parameter.
-/
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

namespace LatticeFracture.Period

open Finset

section ring

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- Doubling of the partial geometric sum. -/
theorem geom_double (x : 𝔸) (m : ℕ) :
    ∑ i ∈ range (2 * m), x ^ i = (∑ i ∈ range m, x ^ i) * (1 + x ^ m) := by
  rw [two_mul, sum_range_add, mul_add, mul_one, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← pow_add, add_comm]

/-- Norm of the partial geometric sum of length `2^k` from the norms of the powers `x^(2^j)`. -/
theorem norm_geom_pow_two_le (h1' : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) (b : ℕ → ℝ) (k : ℕ)
    (hb : ∀ j < k, ‖x ^ 2 ^ j‖ ≤ b j) :
    ‖∑ i ∈ range (2 ^ k), x ^ i‖ ≤ ∏ j ∈ range k, (1 + b j) := by
  induction k with
  | zero => simpa using h1'
  | succ k ih =>
    have ih' := ih fun j hj => hb j (Nat.lt_succ_of_lt hj)
    rw [pow_succ, mul_comm, geom_double, prod_range_succ]
    have h1 : ‖1 + x ^ 2 ^ k‖ ≤ 1 + b k := by
      refine le_trans (norm_add_le _ _) ?_
      linarith [hb k (Nat.lt_succ_self k)]
    exact le_trans (norm_mul_le _ _)
      (mul_le_mul ih' h1 (norm_nonneg _) (le_trans (norm_nonneg _) ih'))

variable [CompleteSpace 𝔸]

/-- If a power of `x` has norm below one then `1 - x` is invertible. -/
theorem isUnit_one_sub_of_pow (x : 𝔸) (n : ℕ) (h : ‖x ^ n‖ < 1) : IsUnit (1 - x) := by
  have hu : IsUnit (1 - x ^ n) := (Units.oneSub (x ^ n) h).isUnit
  have e : (1 - x) * ∑ i ∈ range n, x ^ i = 1 - x ^ n := by
    have := mul_geom_sum x n
    have e2 : (1 - x) * ∑ i ∈ range n, x ^ i = -((x - 1) * ∑ i ∈ range n, x ^ i) := by
      noncomm_ring
    rw [e2, this]; abel
  have hc : Commute (1 - x) (∑ i ∈ range n, x ^ i) := by
    have h1 : Commute x (∑ i ∈ range n, x ^ i) :=
      Commute.sum_right _ _ _ fun i _ => (Commute.refl x).pow_right i
    exact (Commute.one_left _).sub_left h1
  rw [← e] at hu
  exact (hc.isUnit_mul_iff.mp hu).1

end ring

section op

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A posteriori bound: if `y - L y = r`, `‖L^n‖ ≤ ρ < 1` and `‖Σ_{i<n} L^i‖ ≤ κ`, then
`‖y‖ ≤ κ ‖r‖ / (1 - ρ)`. -/
theorem apost_bound (L : X →L[ℝ] X) (n : ℕ) (ρ κ : ℝ) (hρ : ‖L ^ n‖ ≤ ρ) (hρ1 : ρ < 1)
    (hκ : ‖∑ i ∈ range n, L ^ i‖ ≤ κ) (y r : X) (h : y - L y = r) :
    ‖y‖ ≤ κ * ‖r‖ / (1 - ρ) := by
  have e : (∑ i ∈ range n, L ^ i) * (1 - L) = 1 - L ^ n := by
    have := geom_sum_mul L n
    have e2 : (∑ i ∈ range n, L ^ i) * (1 - L) = -((∑ i ∈ range n, L ^ i) * (L - 1)) := by
      noncomm_ring
    rw [e2, this]; abel
  have e3 : (∑ i ∈ range n, L ^ i) r = y - (L ^ n) y := by
    have := congrArg (fun T : X →L[ℝ] X => T y) e
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply] at this
    rw [h] at this
    exact this
  have h1 : ‖(∑ i ∈ range n, L ^ i) r‖ ≤ κ * ‖r‖ :=
    le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))
  have h2 : ‖(L ^ n) y‖ ≤ ρ * ‖y‖ :=
    le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))
  have h3 : ‖y‖ ≤ ‖(∑ i ∈ range n, L ^ i) r‖ + ‖(L ^ n) y‖ := by
    have : y = (∑ i ∈ range n, L ^ i) r + (L ^ n) y := by rw [e3]; abel
    conv_lhs => rw [this]
    exact norm_add_le _ _
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end op

end LatticeFracture.Period

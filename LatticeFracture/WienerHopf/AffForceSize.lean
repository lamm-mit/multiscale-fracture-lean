/-
# Size of the deficit force of the affine problem on the line `Im ξ = -3`

For the deficit force of a solution with crossing bond `ηs` the jump at `ηs` and the value at
`ηs + 1` are both `(k - k₁)(e(ηs) - d)`, and the derivatives are differences of strain slopes.
-/
import LatticeFracture.WienerHopf.LowShift
import LatticeFracture.WienerHopf.StiffSplit

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- **The transform of the deficit force on the line `Im ξ = -3`.** -/
theorem affForce_line3 {k k₁ d ηs γ M E₁ E₂ : ℝ} {U U1 : ℝ → ℝ} (hk : k₁ ≤ k)
    (hS : StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1))
    (hE1 : ∀ t, t ≤ ηs → |U1 (t + 1) - 2 * U1 t + U1 (t - 1)| ≤ E₁)
    (hE2 : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |U1 t - U1 (t - 1)| ≤ E₂) (x : ℝ) :
    ‖(x : ℂ) + ((-3 : ℝ) : ℂ) * I‖
        * ‖sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖
      ≤ ((k - k₁) * |U (ηs + 1) - U ηs - d| * Real.exp (-3)
          + (k - k₁) * |U (ηs + 1) - U ηs - d|
          + (k - k₁) * E₁ * (Real.exp (-3) / 3) + (k - k₁) * E₂ / 3)
        * Real.exp (3 * (ηs + 1)) := by
  have hκ : 0 ≤ k - k₁ := by linarith
  refine hS.sfF_line3_decay_sharp (le_of_eq ?_) (le_of_eq ?_) (fun t ht => ?_)
    (fun t h1 h2 => ?_) x
  · unfold affG1 affG2
    have : -((k - k₁) * (U (ηs + 1) - 2 * U ηs + U (ηs - 1))) - (k - k₁) * (U ηs - U (ηs - 1) - d)
        = -((k - k₁) * (U (ηs + 1) - U ηs - d)) := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hκ]
  · unfold affG2
    have : U (ηs + 1) - U (ηs + 1 - 1) - d = U (ηs + 1) - U ηs - d := by
      rw [add_sub_cancel_right]
    rw [this, abs_mul, abs_of_nonneg hκ]
  · unfold affG1
    rw [abs_neg, abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left (hE1 t ht) hκ
  · unfold affG2'
    rw [abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left (hE2 t h1 h2) hκ

end LatticeFracture

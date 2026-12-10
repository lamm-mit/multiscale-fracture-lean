/-
# Taylor bounds of cosine and sine up to degree 13

Used for reference values at rational points up to about 3/2 with errors below `1e-7`.
-/
import LatticeFracture.Analytic.RootBounds

namespace LatticeFracture

open Set Real

theorem cos_ge_deg10 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ cos x := by
  have hd : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800))
      (-sin y - (-(2 * y / 2) + 4 * y ^ 3 / 24 - 6 * y ^ 5 / 720 + 8 * y ^ 7 / 40320 - 10 * y ^ 9 / 3628800)) y := fun y => by
    have h1 := (hasDerivAt_cos y).sub ((((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720)).add ((hasDerivAt_pow 8 y).div_const 40320)).sub ((hasDerivAt_pow 10 y).div_const 3628800))
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := x) hd (by simp) (fun y hy _ => by
    have := sin_le_nonic hy.le; linarith) hx le_rfl
  linarith

theorem sin_ge_deg11 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ sin x := by
  have hd : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - y ^ 11 / 39916800))
      (cos y - (1 - 3 * y ^ 2 / 6 + 5 * y ^ 4 / 120 - 7 * y ^ 6 / 5040 + 9 * y ^ 8 / 362880 - 11 * y ^ 10 / 39916800)) y := fun y => by
    have h1 := (hasDerivAt_sin y).sub ((((((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add ((hasDerivAt_pow 5 y).div_const 120)).sub ((hasDerivAt_pow 7 y).div_const 5040)).add ((hasDerivAt_pow 9 y).div_const 362880)).sub ((hasDerivAt_pow 11 y).div_const 39916800))
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := x) hd (by simp) (fun y hy _ => by
    have := cos_ge_deg10 hy.le; linarith) hx le_rfl
  linarith

theorem cos_le_deg12 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 := by
  have hd : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800 + y ^ 12 / 479001600 - cos y)
      (-(2 * y / 2) + 4 * y ^ 3 / 24 - 6 * y ^ 5 / 720 + 8 * y ^ 7 / 40320 - 10 * y ^ 9 / 3628800 + 12 * y ^ 11 / 479001600 - (-sin y)) y := fun y => by
    have h1 := (((((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720)).add ((hasDerivAt_pow 8 y).div_const 40320)).sub ((hasDerivAt_pow 10 y).div_const 3628800)).add ((hasDerivAt_pow 12 y).div_const 479001600)).sub (hasDerivAt_cos y)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := x) hd (by simp) (fun y hy _ => by
    have := sin_ge_deg11 hy.le; linarith) hx le_rfl
  linarith

theorem sin_le_deg13 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 := by
  have hd : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - y ^ 11 / 39916800 + y ^ 13 / 6227020800 - sin y)
      (1 - 3 * y ^ 2 / 6 + 5 * y ^ 4 / 120 - 7 * y ^ 6 / 5040 + 9 * y ^ 8 / 362880 - 11 * y ^ 10 / 39916800 + 13 * y ^ 12 / 6227020800 - (cos y)) y := fun y => by
    have h1 := (((((((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add ((hasDerivAt_pow 5 y).div_const 120)).sub ((hasDerivAt_pow 7 y).div_const 5040)).add ((hasDerivAt_pow 9 y).div_const 362880)).sub ((hasDerivAt_pow 11 y).div_const 39916800)).add ((hasDerivAt_pow 13 y).div_const 6227020800)).sub (hasDerivAt_sin y)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := x) hd (by simp) (fun y hy _ => by
    have := cos_le_deg12 hy.le; linarith) hx le_rfl
  linarith

/-- Cosine and sine at a point of `[0, ∞)`, enclosed by Taylor polynomials of degrees 10 to 13. -/
theorem trig_taylor12 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ cos x ∧
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 ∧
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ sin x ∧
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 :=
  ⟨cos_ge_deg10 hx, cos_le_deg12 hx, sin_ge_deg11 hx, sin_le_deg13 hx⟩

end LatticeFracture

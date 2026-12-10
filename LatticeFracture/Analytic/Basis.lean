/-
# The two basis kernels of the window

The window companion of a cubic test function is linear in the two parameters of the cubic,
nonnegative for a nonnegative test function, and its test function is bounded by `|α| + |β|`
on the window.
-/
import LatticeFracture.Analytic.Transfer
import LatticeFracture.Fracture.CubicTest

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real intervalIntegral

variable {k b ω a L α β : ℝ}

theorem compV_cubic_lin (k b ω a L α β t : ℝ) :
    compV k b ω a (cubT L α β (a + 1)) (cubT1 L α β (a + 1)) (cubT2 L α β (a + 1))
        (cubT3 L β) t
      = α * compV k b ω a (cubT L 1 0 (a + 1)) (cubT1 L 1 0 (a + 1)) (cubT2 L 1 0 (a + 1))
          (cubT3 L 0) t
        + β * compV k b ω a (cubT L 0 1 (a + 1)) (cubT1 L 0 1 (a + 1)) (cubT2 L 0 1 (a + 1))
          (cubT3 L 1) t := by
  unfold compV compP cubT cubT1 cubT2 cubT3
  ring

theorem compV1_cubic_lin (k b ω a L α β t : ℝ) :
    compV1 k b ω a (cubT L α β (a + 1)) (cubT1 L α β (a + 1)) (cubT2 L α β (a + 1))
        (cubT3 L β) t
      = α * compV1 k b ω a (cubT L 1 0 (a + 1)) (cubT1 L 1 0 (a + 1)) (cubT2 L 1 0 (a + 1))
          (cubT3 L 0) t
        + β * compV1 k b ω a (cubT L 0 1 (a + 1)) (cubT1 L 0 1 (a + 1)) (cubT2 L 0 1 (a + 1))
          (cubT3 L 1) t := by
  unfold compV1 compP cubT cubT1 cubT2 cubT3
  ring

theorem cubT_window_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) {t : ℝ} (h1 : a ≤ t) :
    0 ≤ cubT L α β (a + 1) (t + 1) := by
  unfold cubT
  have : 0 ≤ t + 1 - (a + 1) := by linarith
  positivity

theorem cubT_window_abs_le (hL : 1 ≤ L) {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ a + 1) :
    |cubT L α β (a + 1) (t + 1)| ≤ |α| + |β| := by
  unfold cubT
  have hy0 : 0 ≤ t + 1 - (a + 1) := by linarith
  have hy1 : t + 1 - (a + 1) ≤ 1 := by linarith
  have hL0 : 0 < L := by linarith
  have hq0 : 0 ≤ (t + 1 - (a + 1)) / L := div_nonneg hy0 hL0.le
  have hq1 : (t + 1 - (a + 1)) / L ≤ 1 := by
    rw [div_le_one hL0]; linarith
  have hs : (1 - (t + 1 - (a + 1)) / L) ^ 2 ≤ 1 := by nlinarith
  have hs0 : 0 ≤ (1 - (t + 1 - (a + 1)) / L) ^ 2 := sq_nonneg _
  rw [abs_mul, abs_of_nonneg hs0]
  have h3 : |α + β * (t + 1 - (a + 1))| ≤ |α| + |β| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hy0]
    have := mul_le_mul_of_nonneg_left hy1 (abs_nonneg β)
    linarith
  calc (1 - (t + 1 - (a + 1)) / L) ^ 2 * |α + β * (t + 1 - (a + 1))|
      ≤ 1 * (|α| + |β|) := mul_le_mul hs h3 (abs_nonneg _) (by norm_num)
    _ = |α| + |β| := one_mul _

/-- The window companion of a nonnegative test function is nonnegative on the window. -/
theorem compV_nonneg {ψ ψ1 ψ2 ψ3 : ℝ → ℝ} (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π)
    (hωb : ω ^ 2 * b = k)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x)
    (hpos : ∀ t, a ≤ t → t ≤ a + 1 → 0 ≤ ψ (t + 1)) {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ a + 1) :
    0 ≤ compV k b ω a ψ ψ1 ψ2 ψ3 t := by
  have hb : b ≠ 0 := by rintro rfl; exact hk (by rw [← hωb]; ring)
  have ode : ∀ s, compV2 k b ω a ψ ψ1 ψ2 ψ3 s + ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 s
      = ψ (s + 1) := by
    intro s
    have h := compV_ode (a := a) (ψ := ψ) (ψ1 := ψ1) (ψ2 := ψ2) (ψ3 := ψ3) hk hω.ne' hωb s
    have h' : b * (compV2 k b ω a ψ ψ1 ψ2 ψ3 s + ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 s)
        = b * ψ (s + 1) := by
      linear_combination h + compV k b ω a ψ ψ1 ψ2 ψ3 s * hωb
    exact mul_left_cancel₀ hb h'
  refine osc_nonneg (v := compV k b ω a ψ ψ1 ψ2 ψ3) (v1 := compV1 k b ω a ψ ψ1 ψ2 ψ3)
    (v2 := compV2 k b ω a ψ ψ1 ψ2 ψ3) hω h1 (by nlinarith)
    (compV_hasDerivAt hω.ne' hψ hψ2) (compV1_hasDerivAt hψ1 hψ3) compV_start compV1_start
    (fun s hs1 hs2 => by rw [ode s]; exact hpos s hs1 (hs2.trans h2))

/-- Positivity of the companion of a cubic with nonnegative parameters. -/
theorem compV_cubic_nonneg (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hωb : ω ^ 2 * b = k)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ a + 1) :
    0 ≤ compV k b ω a (cubT L α β (a + 1)) (cubT1 L α β (a + 1)) (cubT2 L α β (a + 1))
        (cubT3 L β) t :=
  compV_nonneg hk hω hωπ hωb cubT_hasDerivAt cubT1_hasDerivAt cubT2_hasDerivAt
    cubT3_hasDerivAt (fun s hs _ => cubT_window_nonneg hα hβ hs) h1 h2

end LatticeFracture

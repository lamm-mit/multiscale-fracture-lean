/-
# From reference parameters to the true parameters of a speed piece

Pointwise bounds of the window companion of a test function bounded by `Ψ` on the window:
`|v(t)| ≤ Ψ (t - a)²/2`, and for two frequencies
`|v_ω(t) - v_ω₀(t)| ≤ |ω₀² - ω²| Ψ (t - a)²/4`, `|v'_ω - v'_ω₀|(a + 1) ≤ |ω₀² - ω²| (Ψ/2)(1 + ω²/2)`.
-/
import LatticeFracture.Analytic.Lipschitz

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real intervalIntegral

variable {k b b₀ ω ω₀ a Ψ : ℝ} {ψ ψ1 ψ2 ψ3 : ℝ → ℝ}

theorem one_sub_cos_div_le {ω : ℝ} (hω : 0 < ω) (u : ℝ) :
    (1 - cos (ω * u)) / ω ^ 2 ≤ u ^ 2 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  have := Real.one_sub_sq_div_two_le_cos (x := ω * u)
  nlinarith

/-- The window companion is at most quadratic at the switch bond. -/
theorem compV_sq_bound (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hωb : ω ^ 2 * b = k)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x)
    (hΨ : ∀ t, a ≤ t → t ≤ a + 1 → |ψ (t + 1)| ≤ Ψ) {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ a + 1) :
    |compV k b ω a ψ ψ1 ψ2 ψ3 t| ≤ Ψ * ((t - a) ^ 2 / 2) := by
  have hΨ0 : 0 ≤ Ψ := (abs_nonneg _).trans (hΨ a le_rfl (by linarith))
  have hb : b ≠ 0 := by rintro rfl; exact hk (by rw [← hωb]; ring)
  have ode : ∀ s, compV2 k b ω a ψ ψ1 ψ2 ψ3 s + ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 s
      = ψ (s + 1) := by
    intro s
    have h := compV_ode (a := a) (ψ := ψ) (ψ1 := ψ1) (ψ2 := ψ2) (ψ3 := ψ3) hk hω.ne' hωb s
    have h' : b * (compV2 k b ω a ψ ψ1 ψ2 ψ3 s + ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 s)
        = b * ψ (s + 1) := by
      linear_combination h + compV k b ω a ψ ψ1 ψ2 ψ3 s * hωb
    exact mul_left_cancel₀ hb h'
  have key := osc_abs_le (v := compV k b ω a ψ ψ1 ψ2 ψ3) (v1 := compV1 k b ω a ψ ψ1 ψ2 ψ3)
    (v2 := compV2 k b ω a ψ ψ1 ψ2 ψ3) (M := Ψ) hω h1
    (by nlinarith) (compV_hasDerivAt hω.ne' hψ hψ2) (compV1_hasDerivAt hψ1 hψ3)
    compV_start compV1_start (fun s hs1 hs2 => by rw [ode s]; exact hΨ s hs1 (hs2.trans h2))
  exact key.trans (mul_le_mul_of_nonneg_left (one_sub_cos_div_le hω _) hΨ0)

/-- Change of the window companion with the frequency, pointwise on the window. -/
theorem compV_diff_sq (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hω₀ : 0 < ω₀) (hω₀π : ω₀ ≤ π)
    (hωb : ω ^ 2 * b = k) (hωb₀ : ω₀ ^ 2 * b₀ = k)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x)
    (hΨ : ∀ t, a ≤ t → t ≤ a + 1 → |ψ (t + 1)| ≤ Ψ) {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ a + 1) :
    |compV k b ω a ψ ψ1 ψ2 ψ3 t - compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t|
      ≤ |ω₀ ^ 2 - ω ^ 2| * (Ψ / 2) * ((t - a) ^ 2 / 2) := by
  have hΨ0 : 0 ≤ Ψ := (abs_nonneg _).trans (hΨ a le_rfl (by linarith))
  have hV : ∀ s, a ≤ s → s ≤ t → |compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 s| ≤ Ψ / 2 := by
    intro s hs1 hs2
    have h := compV_sq_bound hk hω₀ hω₀π hωb₀ hψ hψ1 hψ2 hψ3 hΨ hs1 (hs2.trans h2)
    have : (s - a) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have key := compV_lipschitz (x := t) (V := Ψ / 2) hk hω hω₀.ne' hωb hωb₀ hψ hψ1 hψ2 hψ3 h1
    (by nlinarith) hV
  exact key.trans (mul_le_mul_of_nonneg_left (one_sub_cos_div_le hω _)
    (mul_nonneg (abs_nonneg _) (by linarith)))

/-- Change of the end slope of the window companion with the frequency. -/
theorem compV1_diff_end (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hω₀ : 0 < ω₀) (hω₀π : ω₀ ≤ π)
    (hωb : ω ^ 2 * b = k) (hωb₀ : ω₀ ^ 2 * b₀ = k)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x)
    (hΨ : ∀ t, a ≤ t → t ≤ a + 1 → |ψ (t + 1)| ≤ Ψ) :
    |compV1 k b ω a ψ ψ1 ψ2 ψ3 (a + 1) - compV1 k b₀ ω₀ a ψ ψ1 ψ2 ψ3 (a + 1)|
      ≤ |ω₀ ^ 2 - ω ^ 2| * (Ψ / 2) * (1 + ω ^ 2 / 2) := by
  have hV : ∀ s, a ≤ s → s ≤ a + 1 → |compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 s| ≤ Ψ / 2 := by
    intro s hs1 hs2
    have h := compV_sq_bound hk hω₀ hω₀π hωb₀ hψ hψ1 hψ2 hψ3 hΨ hs1 hs2
    have hΨ0 : 0 ≤ Ψ := (abs_nonneg _).trans (hΨ a le_rfl (by linarith))
    have : (s - a) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have key := compV1_lipschitz (x := a + 1) (V := Ψ / 2) hk hω hω₀.ne' hωb hωb₀ hψ hψ1 hψ2 hψ3
    (by linarith) (by nlinarith) hV
  refine key.trans (le_of_eq ?_)
  rw [show a + 1 - a = 1 by ring]
  ring

end LatticeFracture

/-
# Tools for reference values of the window coefficients

End values of the window companion of a cubic in explicit form, and the product rule for
enclosures (`|x - x₀| ≤ ex`, `|y - y₀| ≤ ey`), used by the generated reference lemmas.
-/
import LatticeFracture.Analytic.WindowWave
import LatticeFracture.Analytic.RootBounds

namespace LatticeFracture

open Real

/-- End value of the window companion of a cubic. -/
theorem compV_end (k b ω a L α β : ℝ) :
    compV k b ω a (cubT L α β (a + 1)) (cubT1 L α β (a + 1)) (cubT2 L α β (a + 1))
        (cubT3 L β) (a + 1)
      = (b / k * cubT L α β 0 1 - (b / k) ^ 2 * cubT2 L α β 0 1)
        - (b / k * cubT L α β 0 0 - (b / k) ^ 2 * cubT2 L α β 0 0) * cos ω
        - (b / k * cubT1 L α β 0 0 - (b / k) ^ 2 * cubT3 L β 0) * (sin ω / ω) := by
  unfold compV compP cubT cubT1 cubT2 cubT3
  have h1 : a + 1 + 1 - (a + 1) = 1 - 0 := by ring
  have h2 : a + 1 - (a + 1) = 0 - 0 := by ring
  have h3 : ω * (a + 1 - a) = ω := by ring
  rw [h1, h2, h3]

/-- End slope of the window companion of a cubic. -/
theorem compV1_end (k b ω a L α β : ℝ) :
    compV1 k b ω a (cubT L α β (a + 1)) (cubT1 L α β (a + 1)) (cubT2 L α β (a + 1))
        (cubT3 L β) (a + 1)
      = (b / k * cubT1 L α β 0 1 - (b / k) ^ 2 * cubT3 L β 0)
        + (b / k * cubT L α β 0 0 - (b / k) ^ 2 * cubT2 L α β 0 0) * (ω * sin ω)
        - (b / k * cubT1 L α β 0 0 - (b / k) ^ 2 * cubT3 L β 0) * cos ω := by
  unfold compV1 compP cubT cubT1 cubT2 cubT3
  have h1 : a + 1 + 1 - (a + 1) = 1 - 0 := by ring
  have h2 : a + 1 - (a + 1) = 0 - 0 := by ring
  have h3 : ω * (a + 1 - a) = ω := by ring
  rw [h1, h2, h3]

/-- Product of two enclosed quantities. -/
theorem mul_enclosure {x y x₀ y₀ ex ey : ℝ} (hx : |x - x₀| ≤ ex) (hy : |y - y₀| ≤ ey) :
    |x * y - x₀ * y₀| ≤ |x₀| * ey + |y₀| * ex + ex * ey := by
  have e : x * y - x₀ * y₀ = x₀ * (y - y₀) + y₀ * (x - x₀) + (x - x₀) * (y - y₀) := by ring
  rw [e]
  have h1 : |x₀ * (y - y₀)| ≤ |x₀| * ey := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have h2 : |y₀ * (x - x₀)| ≤ |y₀| * ex := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h3 : |(x - x₀) * (y - y₀)| ≤ ex * ey := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  calc |x₀ * (y - y₀) + y₀ * (x - x₀) + (x - x₀) * (y - y₀)|
      ≤ |x₀ * (y - y₀) + y₀ * (x - x₀)| + |(x - x₀) * (y - y₀)| := abs_add_le _ _
    _ ≤ |x₀ * (y - y₀)| + |y₀ * (x - x₀)| + |(x - x₀) * (y - y₀)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- Cosine and sine of a rational point of `[0, 3/2]`, enclosed by Taylor polynomials. -/
theorem trig_taylor {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x ∧
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 ∧
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x ∧
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 :=
  ⟨cos_ge_sextic hx, cos_le_octic hx, sin_ge_septic hx, sin_le_nonic hx⟩

end LatticeFracture

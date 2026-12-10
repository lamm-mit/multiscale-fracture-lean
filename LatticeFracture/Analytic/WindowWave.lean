/-
# The wave integral of the window companion of a cubic, explicitly

In window coordinates (phase `ψ` of the wave at the right end of the window) the wave
integral of the companion is a combination of `cos ψ`, `sin ψ`, `cos(ψ + ξ)`, `sin(ψ + ξ)`
with coefficients given by the cubic and by the end values of the companion.
-/
import LatticeFracture.Analytic.WaveIntegrals

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real intervalIntegral

/-- **Wave integral of the window companion of a cubic test function.** -/
theorem window_wave_integral {k b ω a L α β : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0)
    (hωb : ω ^ 2 * b = k) (ξ ψ : ℝ) :
    ξ ^ 4 * (ω ^ 2 - ξ ^ 2) * ∫ t in a..(a + 1),
        compV k b ω a (cubT L α β (a + 1)) (cubT1 L α β (a + 1)) (cubT2 L α β (a + 1))
          (cubT3 L β) t * cos (ψ + ξ * (a + 1) - ξ * t)
      = ξ ^ 2 * ((cubT1 L α β 0 1 * cos ψ - ξ * cubT L α β 0 1 * sin ψ)
            - (cubT1 L α β 0 0 * cos (ψ + ξ) - ξ * cubT L α β 0 0 * sin (ψ + ξ)))
        - ((cubT3 L β 0 * cos ψ - ξ * cubT2 L α β 0 1 * sin ψ)
            - (cubT3 L β 0 * cos (ψ + ξ) - ξ * cubT2 L α β 0 0 * sin (ψ + ξ)))
        - ξ ^ 4 * (compV1 k b ω a (cubT L α β (a + 1)) (cubT1 L α β (a + 1))
              (cubT2 L α β (a + 1)) (cubT3 L β) (a + 1) * cos ψ
            - ξ * compV k b ω a (cubT L α β (a + 1)) (cubT1 L α β (a + 1))
              (cubT2 L α β (a + 1)) (cubT3 L β) (a + 1) * sin ψ) := by
  have h1 := compV_cos (k := k) (b := b) (ω := ω) (a := a) (ψ := cubT L α β (a + 1))
    (ψ1 := cubT1 L α β (a + 1)) (ψ2 := cubT2 L α β (a + 1)) (ψ3 := cubT3 L β) hk hω hωb
    cubT_hasDerivAt cubT1_hasDerivAt cubT2_hasDerivAt cubT3_hasDerivAt
    (ψ + ξ * (a + 1)) ξ a (a + 1)
  have sh : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) →
      ∀ x, HasDerivAt (fun t => f (t + 1)) (f' (x + 1)) x :=
    fun hf x => (hf (x + 1)).comp_add_const x 1
  have h2 := cos_ibp4 (f := fun t => cubT L α β (a + 1) (t + 1))
    (f1 := fun t => cubT1 L α β (a + 1) (t + 1)) (f2 := fun t => cubT2 L α β (a + 1) (t + 1))
    (f3 := fun t => cubT3 L β (t + 1))
    (sh cubT_hasDerivAt) (sh cubT1_hasDerivAt) (sh cubT2_hasDerivAt)
    (fun x => by simpa using sh (cubT3_hasDerivAt (L := L) (β := β)) x)
    (ψ + ξ * (a + 1)) ξ a (a + 1)
  have e1 : ψ + ξ * (a + 1) - ξ * (a + 1) = ψ := by ring
  have e2 : ψ + ξ * (a + 1) - ξ * a = ψ + ξ := by ring
  have c0 : cubT L α β (a + 1) (a + 1 + 1) = cubT L α β 0 1 := by unfold cubT; ring_nf
  have c0' : cubT L α β (a + 1) (a + 1) = cubT L α β 0 0 := by unfold cubT; ring_nf
  have c1 : cubT1 L α β (a + 1) (a + 1 + 1) = cubT1 L α β 0 1 := by unfold cubT1; ring_nf
  have c1' : cubT1 L α β (a + 1) (a + 1) = cubT1 L α β 0 0 := by unfold cubT1; ring_nf
  have c2 : cubT2 L α β (a + 1) (a + 1 + 1) = cubT2 L α β 0 1 := by unfold cubT2; ring_nf
  have c2' : cubT2 L α β (a + 1) (a + 1) = cubT2 L α β 0 0 := by unfold cubT2; ring_nf
  have c3 : ∀ x, cubT3 L β x = cubT3 L β 0 := fun x => rfl
  simp only [waveG, compV_start, compV1_start, e1, e2, c0, c0', c1, c1', c2, c2', c3 (a + 1 + 1),
    c3 (a + 1)] at h1 h2
  linear_combination ξ ^ 4 * h1 + h2

/-- **Mass of the window companion of a cubic test function.** -/
theorem window_mass {k b ω a L α β : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0) (hωb : ω ^ 2 * b = k)
    (hL : L ≠ 0) :
    ω ^ 2 * ∫ t in a..(a + 1),
        compV k b ω a (cubT L α β (a + 1)) (cubT1 L α β (a + 1)) (cubT2 L α β (a + 1))
          (cubT3 L β) t
      = α * (1 - 1 / L + 1 / (3 * L ^ 2)) + β * (1 / 2 - 2 / (3 * L) + 1 / (4 * L ^ 2))
        - compV1 k b ω a (cubT L α β (a + 1)) (cubT1 L α β (a + 1)) (cubT2 L α β (a + 1))
          (cubT3 L β) (a + 1) := by
  have h1 := compV_integral (k := k) (b := b) (ω := ω) (a := a) (ψ := cubT L α β (a + 1))
    (ψ1 := cubT1 L α β (a + 1)) (ψ2 := cubT2 L α β (a + 1)) (ψ3 := cubT3 L β) hk hω hωb
    cubT_hasDerivAt cubT1_hasDerivAt cubT2_hasDerivAt cubT3_hasDerivAt a (a + 1)
  rw [cubT_shift_integral L α β a hL, compV1_start] at h1
  linarith

/-- **Wave integral of the oscillator kernel on the window.** -/
theorem window_sin_wave (ω a ξ ψ : ℝ) :
    (ξ ^ 2 - ω ^ 2) * ∫ t in a..(a + 1), sin (ω * (t - a)) * cos (ψ + ξ * (a + 1) - ξ * t)
      = (ω * cos ω * cos ψ - ξ * sin ω * sin ψ) - ω * cos (ψ + ξ) := by
  have h := sin_cos_wave ω a (ψ + ξ * (a + 1)) ξ a (a + 1)
  have e1 : ψ + ξ * (a + 1) - ξ * (a + 1) = ψ := by ring
  have e2 : ψ + ξ * (a + 1) - ξ * a = ψ + ξ := by ring
  have e3 : ω * (a + 1 - a) = ω := by ring
  simp only [waveG, e1, e2, e3, sub_self, mul_zero, sin_zero, cos_zero, zero_mul, mul_one,
    sub_zero] at h
  linarith

end LatticeFracture

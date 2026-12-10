/-
# Two-sided bound of the multiple of the harmonic crack from the window relation

The matched window relation `AffSol.window_single` with a nonnegative kernel `v` gives the
multiple `c` (times the kernel-weighted reference strain behind the switch bond) between
explicit bounds: the loading strain `d`, bounds of the wake strain excess, and small terms.
-/
import LatticeFracture.Fracture.GreenRemBound

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

/-- **Two-sided bound of the multiple.**  `m = ∫ v` over the window, `mH` the `v`-weighted
integral of the reference strain one spacing behind. -/
theorem AffSol.multiple_bounds {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k) (hk₁ : 0 ≤ k₁)
    {H : ℝ → ℝ} (hcH : Continuous H) {c : ℝ} {v : ℝ → ℝ} (hvc : Continuous v)
    (hvpos : ∀ s, ηs ≤ s → s ≤ ηs + 1 → 0 ≤ v s)
    {glo ghi δ ρ R : ℝ}
    (hwake : ∀ s, ηs ≤ s → s ≤ ηs + 1 → glo ≤ U s - U (s - 1) - d ∧ U s - U (s - 1) - d ≤ ghi)
    (hahead : ∀ s, ηs ≤ s → s ≤ ηs + 1 → |U (s + 1) - c * H (s + 1)| ≤ δ)
    (hrel : k * ∫ s in ηs..(ηs + 1), v s * winDrive k k₁ d c U H s = R) (hR : |R| ≤ ρ) :
    k * ((k * d + k₁ * glo - k * δ) * ∫ s in ηs..(ηs + 1), v s) - ρ
        ≤ k ^ 2 * c * ∫ s in ηs..(ηs + 1), v s * (H s - H (s - 1))
      ∧ k ^ 2 * c * ∫ s in ηs..(ηs + 1), v s * (H s - H (s - 1))
        ≤ k * ((k * d + k₁ * ghi + k * δ) * ∫ s in ηs..(ηs + 1), v s) + ρ := by
  have hc := h.cont
  have hle : ηs ≤ ηs + 1 := by linarith
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume ηs (ηs + 1) :=
    fun hf => hf.intervalIntegrable _ _
  have c1 : Continuous fun s => v s * (U (s + 1) - c * H (s + 1)) := by fun_prop
  have c2 : Continuous fun s => v s * (U s - U (s - 1) - d) := by fun_prop
  have c3 : Continuous fun s => v s * (H s - H (s - 1)) := by fun_prop
  have split : ∫ s in ηs..(ηs + 1), v s * winDrive k k₁ d c U H s
      = k * (∫ s in ηs..(ηs + 1), v s * (U (s + 1) - c * H (s + 1)))
        - k₁ * (∫ s in ηs..(ηs + 1), v s * (U s - U (s - 1) - d))
        - k * d * (∫ s in ηs..(ηs + 1), v s)
        + k * c * ∫ s in ηs..(ηs + 1), v s * (H s - H (s - 1)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii c1).const_mul _) ((ii c2).const_mul _),
      ← intervalIntegral.integral_sub
        (((ii c1).const_mul _).sub ((ii c2).const_mul _)) ((ii hvc).const_mul _),
      ← intervalIntegral.integral_add
        ((((ii c1).const_mul _).sub ((ii c2).const_mul _)).sub ((ii hvc).const_mul _))
        ((ii c3).const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show _ = _
    unfold winDrive
    ring
  -- bounds of the three small integrals
  have b1u : ∫ s in ηs..(ηs + 1), v s * (U (s + 1) - c * H (s + 1))
      ≤ ∫ s in ηs..(ηs + 1), v s * δ :=
    intervalIntegral.integral_mono_on (μ := volume) hle (ii c1)
      (ii (hvc.mul continuous_const)) fun s hs =>
      mul_le_mul_of_nonneg_left (abs_le.mp (hahead s hs.1 hs.2)).2 (hvpos s hs.1 hs.2)
  have b1l : ∫ s in ηs..(ηs + 1), v s * (-δ)
      ≤ ∫ s in ηs..(ηs + 1), v s * (U (s + 1) - c * H (s + 1)) :=
    intervalIntegral.integral_mono_on (μ := volume) hle (ii (hvc.mul continuous_const))
      (ii c1) fun s hs =>
      mul_le_mul_of_nonneg_left (abs_le.mp (hahead s hs.1 hs.2)).1 (hvpos s hs.1 hs.2)
  have b2u : ∫ s in ηs..(ηs + 1), v s * (U s - U (s - 1) - d)
      ≤ ∫ s in ηs..(ηs + 1), v s * ghi :=
    intervalIntegral.integral_mono_on (μ := volume) hle (ii c2)
      (ii (hvc.mul continuous_const)) fun s hs =>
      mul_le_mul_of_nonneg_left (hwake s hs.1 hs.2).2 (hvpos s hs.1 hs.2)
  have b2l : ∫ s in ηs..(ηs + 1), v s * glo
      ≤ ∫ s in ηs..(ηs + 1), v s * (U s - U (s - 1) - d) :=
    intervalIntegral.integral_mono_on (μ := volume) hle (ii (hvc.mul continuous_const))
      (ii c2) fun s hs =>
      mul_le_mul_of_nonneg_left (hwake s hs.1 hs.2).1 (hvpos s hs.1 hs.2)
  rw [intervalIntegral.integral_mul_const] at b1u b1l b2u b2l
  rw [split] at hrel
  have hRb := abs_le.mp hR
  have m1u := mul_le_mul_of_nonneg_left b1u (mul_nonneg hk hk)
  have m1l := mul_le_mul_of_nonneg_left b1l (mul_nonneg hk hk)
  have m2u := mul_le_mul_of_nonneg_left b2u (mul_nonneg hk hk₁)
  have m2l := mul_le_mul_of_nonneg_left b2l (mul_nonneg hk hk₁)
  constructor <;> nlinarith [hRb.1, hRb.2]

end LatticeFracture

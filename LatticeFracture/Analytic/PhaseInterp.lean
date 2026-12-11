/-
# Phase dependence of the coefficients: interpolation between two phases

The wave phase `ψ` of the crossing position enters the coefficients of the bound system only
through `cos (ψ + …)`.  So the phase-dependent parts of `sysAh` and `sysEv` are of the form
`β cos ψ + γ sin ψ`, and their values at any phase are a combination of the values at two
phases: `X(ψ) sin(ψ₂ − ψ₁) = X(ψ₁) sin(ψ₂ − ψ) + X(ψ₂) sin(ψ − ψ₁)`.  The enclosures proved at
the two trial phases therefore give enclosures at every phase.
-/
import LatticeFracture.Analytic.SysMatched

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real intervalIntegral

/-- The pointwise identity behind the interpolation. -/
theorem cos_phase_interp (ψ ψ₁ ψ₂ θ : ℝ) :
    cos (ψ + θ) * sin (ψ₂ - ψ₁) = cos (ψ₁ + θ) * sin (ψ₂ - ψ) + cos (ψ₂ + θ) * sin (ψ - ψ₁) := by
  simp only [cos_add, sin_sub]
  ring

/-- Interpolation of a wave integral in the phase. -/
theorem wave_phase_interp {K : ℝ → ℝ} (hK : Continuous K) (a c ξ ψ ψ₁ ψ₂ : ℝ) :
    (∫ t in a..(a + 1), K t * cos (ψ + c - ξ * t)) * sin (ψ₂ - ψ₁)
      = (∫ t in a..(a + 1), K t * cos (ψ₁ + c - ξ * t)) * sin (ψ₂ - ψ)
        + (∫ t in a..(a + 1), K t * cos (ψ₂ + c - ξ * t)) * sin (ψ - ψ₁) := by
  have hi : ∀ φ : ℝ, IntervalIntegrable (fun t => K t * cos (φ + c - ξ * t)) volume a (a + 1) :=
    fun φ => (hK.mul (by fun_prop)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add ((hi ψ₁).mul_const _) ((hi ψ₂).mul_const _)]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  have e := cos_phase_interp ψ ψ₁ ψ₂ (c - ξ * t)
  have r : ∀ φ : ℝ, φ + c - ξ * t = φ + (c - ξ * t) := fun φ => by ring
  simp only [r]
  linear_combination K t * e

section sys

variable {k b ω ηs L α β' : ℝ}

theorem sCv_interp (hω : ω ≠ 0) (ψ ψ₁ ψ₂ ξ₁ : ℝ) :
    sCv k b ω ηs L α β' ψ ξ₁ * sin (ψ₂ - ψ₁)
      = sCv k b ω ηs L α β' ψ₁ ξ₁ * sin (ψ₂ - ψ) + sCv k b ω ηs L α β' ψ₂ ξ₁ * sin (ψ - ψ₁) :=
  wave_phase_interp (winV_continuous hω) ηs (ξ₁ * (ηs + 1)) ξ₁ ψ ψ₁ ψ₂

theorem sCs_interp (ψ ψ₁ ψ₂ ξ₁ : ℝ) :
    sCs ω ηs ψ ξ₁ * sin (ψ₂ - ψ₁)
      = sCs ω ηs ψ₁ ξ₁ * sin (ψ₂ - ψ) + sCs ω ηs ψ₂ ξ₁ * sin (ψ - ψ₁) :=
  wave_phase_interp (K := fun t => sin (ω * (t - ηs))) (by fun_prop) ηs (ξ₁ * (ηs + 1)) ξ₁ ψ ψ₁ ψ₂

/-- **The crossing coefficient at any phase from two phases.** -/
theorem sysAh_interp (hω : ω ≠ 0) (ρ ψ ψ₁ ψ₂ ξ₁ : ℝ) :
    (sysAh k b ω ηs L α β' ρ ψ ξ₁ - sysCh k b ω ηs L α β') * sin (ψ₂ - ψ₁)
      = (sysAh k b ω ηs L α β' ρ ψ₁ ξ₁ - sysCh k b ω ηs L α β') * sin (ψ₂ - ψ)
        + (sysAh k b ω ηs L α β' ρ ψ₂ ξ₁ - sysCh k b ω ηs L α β') * sin (ψ - ψ₁) := by
  have e1 := sCv_interp (k := k) (b := b) (ηs := ηs) (L := L) (α := α) (β' := β') hω ψ ψ₁ ψ₂ ξ₁
  have e2 := sCs_interp (ω := ω) (ηs := ηs) ψ ψ₁ ψ₂ ξ₁
  have e3 := cos_phase_interp ψ ψ₁ ψ₂ 0
  simp only [add_zero] at e3
  unfold sysAh sysCh
  linear_combination (-ρ) * e3 + ρ * sysA k b ω ηs L α β' * e1 + ω * ρ * e2

/-- **The multiple coefficient at any phase from two phases.** -/
theorem sysEv_interp (hω : ω ≠ 0) (ρ ψ ψ₁ ψ₂ ξ₁ : ℝ) :
    (sysEv k b ω ηs L α β' ρ ψ ξ₁ - sMv k b ω ηs L α β') * sin (ψ₂ - ψ₁)
      = (sysEv k b ω ηs L α β' ρ ψ₁ ξ₁ - sMv k b ω ηs L α β') * sin (ψ₂ - ψ)
        + (sysEv k b ω ηs L α β' ρ ψ₂ ξ₁ - sMv k b ω ηs L α β') * sin (ψ - ψ₁) := by
  have e1 := sCv_interp (k := k) (b := b) (ηs := ηs) (L := L) (α := α) (β' := β') hω ψ ψ₁ ψ₂ ξ₁
  unfold sysEv
  linear_combination (-ρ) * e1

end sys

end LatticeFracture

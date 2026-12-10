/-
# A kernel on a bond behind the tip against the strain of the harmonic crack

For a continuous kernel `K` on `[a, a + 1]`, `a + 1 ≤ 0`, the integral of `K` against the
strain `H(t) - H(t - 1)` of the harmonic crack is the drift times
`∫ K - ρ ∫ K cos(χ - ξ₁(t - 1/2))`, up to the evanescent rest.
-/
import LatticeFracture.Analytic.WaveForm
import LatticeFracture.Fracture.BoundSystem

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real intervalIntegral

variable {k b kp ξ₁ ζ₁ β : ℝ}

theorem SupKData.kernel_strain_wave (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {H : ℝ → ℝ}
    (hHd : H = fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) (hH : Continuous H)
    {K : ℝ → ℝ} (hK : Continuous K) {a : ℝ} (ha : a + 1 ≤ 0) :
    |(∫ t in a..(a + 1), K t * (H t - H (t - 1)))
        - (-(kp / (k - b))) * ((∫ t in a..(a + 1), K t) - waveRho k b kp ξ₁ ζ₁ β
            * ∫ t in a..(a + 1), K t * cos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (t - 1 + 1 / 2)))|
      ≤ kp / k * (β * exp 0.158 / (3 + β)) / 2.592
          * ∫ t in a..(a + 1), |K t| * (exp (3 * t) + exp (3 * (t - 1))) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = kp / (k - b) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = waveRho k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = waveChi k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = kp / k * (β * exp 0.158 / (3 + β)) / 2.592 := ⟨_, rfl⟩
  rw [← hp, ← hρ, ← hχ, ← hR]
  obtain ⟨D, hDd⟩ : ∃ D : ℝ → ℝ, D = fun t =>
      (H t - H (t - 1)) - (-p * (1 - ρ * cos (χ - ξ₁ * (t - 1 + 1 / 2)))) := ⟨_, rfl⟩
  have hDc : Continuous D := by rw [hDd]; fun_prop
  have hb : ∀ t, a ≤ t → t ≤ a + 1 → |D t| ≤ R * (exp (3 * t) + exp (3 * (t - 1))) := by
    intro t _ ht
    have h := S.strain_wave_cos W (s := t - 1) (by linarith)
    rw [show t - 1 + 1 = t by ring] at h
    rw [hDd, hHd, hp, hρ, hχ, hR]
    exact h
  have key := abs_integral_mul_le (f := K) (D := D)
    (wt := fun t => exp (3 * t) + exp (3 * (t - 1))) (u := a) (v := a + 1) (δ := R)
    (by linarith) hK hDc (by fun_prop) hb
  have e : ∫ t in a..(a + 1), K t * D t
      = (∫ t in a..(a + 1), K t * (H t - H (t - 1)))
        - -p * ((∫ t in a..(a + 1), K t)
          - ρ * ∫ t in a..(a + 1), K t * cos (χ - ξ₁ * (t - 1 + 1 / 2))) := by
    have i1 : IntervalIntegrable (fun t => K t * (H t - H (t - 1))) volume a (a + 1) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable K volume a (a + 1) := hK.intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => K t * cos (χ - ξ₁ * (t - 1 + 1 / 2))) volume a (a + 1) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← intervalIntegral.integral_const_mul ρ, ← intervalIntegral.integral_sub i2 (i3.const_mul ρ),
      ← intervalIntegral.integral_const_mul (-p),
      ← intervalIntegral.integral_sub i1 ((i2.sub (i3.const_mul ρ)).const_mul (-p))]
    congr 1
    ext t
    rw [hDd]
    ring
  rw [e] at key
  exact key

end LatticeFracture

/-
# The strain of the harmonic crack behind the tip: drift times `1 - ρ cos(phase)`

`SupKData.strain_wave` in the form used for the trial positions: with the drift
`p = k_p/(k - b)`, the phase `χ = arg U₊(ξ₁)` and the relative wave amplitude `ρ`,

  `e_H(s) = -p (1 - ρ cos(χ - ξ₁ (s + 1/2)))` up to the evanescent rest,

and the exact value `ρ² = 2 b ξ₁ (k - b) (ζ₁² - ξ₁²) / (k (2 b ξ₁ - 2 k sin ξ₁) ζ₁²)`.
-/
import LatticeFracture.WienerHopf.StrainWave
import LatticeFracture.WienerHopf.WaveAmp

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- The relative amplitude of the wave in the strain of the harmonic crack. -/
noncomputable def waveRho (k b kp ξ₁ ζ₁ β : ℝ) : ℝ :=
  2 * (2 * kp * ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁))
    * Real.sin (ξ₁ / 2) / (kp / (k - b))

/-- The phase of the wave. -/
noncomputable def waveChi (k b kp ξ₁ ζ₁ β : ℝ) : ℝ := (Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)).arg

theorem SupKData.strain_wave_cos (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {s : ℝ} (hs : s + 1 ≤ 0) :
    |((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
        - (-(kp / (k - b)) * (1 - waveRho k b kp ξ₁ ζ₁ β
            * Real.cos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s + 1 / 2))))|
      ≤ kp / k * (β * Real.exp 0.158 / (3 + β)) / 2.592
          * (Real.exp (3 * (s + 1)) + Real.exp (3 * s)) := by
  have key := S.strain_wave W hs
  have hp : kp / (k - b) ≠ 0 :=
    div_ne_zero S.kd.hkp.ne' (by linarith [S.kd.hbk])
  refine le_trans (le_of_eq ?_) key
  congr 1
  unfold waveRho waveChi
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = (Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)).arg := ⟨_, rfl⟩
  rw [← hχ]
  generalize 2 * kp * ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) = Aw
  have e1 : χ - ξ₁ * s = (χ - ξ₁ * (s + 1 / 2)) + ξ₁ / 2 := by ring
  have e2 : χ - ξ₁ * (s + 1) = (χ - ξ₁ * (s + 1 / 2)) - ξ₁ / 2 := by ring
  rw [e1, e2]
  generalize χ - ξ₁ * (s + 1 / 2) = X
  rw [Real.sin_add, Real.sin_sub]
  have hkp0 := S.kd.hkp.ne'
  have hkb0 : k - b ≠ 0 := by linarith [S.kd.hbk]
  field_simp
  ring

/-- **The relative wave amplitude, exactly.** -/
theorem SupKData.waveRho_sq (S : SupKData k b kp ξ₁ ζ₁ β) :
    waveRho k b kp ξ₁ ζ₁ β ^ 2 * (k * (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) * ζ₁ ^ 2)
      = 2 * b * ξ₁ * (k - b) * (ζ₁ ^ 2 - ξ₁ ^ 2) := by
  have kd := S.kd
  have hD : 0 < 2 * b * ξ₁ - 2 * k * Real.sin ξ₁ := by linarith [kd.free_deriv]
  have hkb : 0 < k - b := by linarith [kd.hbk]
  have hN := S.Up_xi_normSq
  have hroot := kd.free_root
  have hhalf : Real.sin (ξ₁ / 2) ^ 2 = (1 - Real.cos ξ₁) / 2 := by
    have h3 := Real.cos_two_mul (ξ₁ / 2)
    rw [show 2 * (ξ₁ / 2) = ξ₁ by ring] at h3
    have h2 := Real.sin_sq_add_cos_sq (ξ₁ / 2)
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = 2 * b * ξ₁ - 2 * k * Real.sin ξ₁ := ⟨_, rfl⟩
  unfold waveRho
  rw [← hn] at hN ⊢
  rw [← hDd] at hN hD ⊢
  have e : (2 * (2 * kp * n / D) * Real.sin (ξ₁ / 2) / (kp / (k - b))) ^ 2
      = 16 * n ^ 2 * Real.sin (ξ₁ / 2) ^ 2 * (k - b) ^ 2 / D ^ 2 := by
    have := kd.hkp.ne'
    field_simp
    ring
  rw [e, hhalf]
  have hζ := kd.hζ
  have hξ := kd.hξ
  -- n² (2 (k-b) ζ₁² ξ₁) = D (ζ₁² - ξ₁²),  b ξ₁² = 2k (1 - cos ξ₁)
  have hc : 1 - Real.cos ξ₁ = b * ξ₁ ^ 2 / (2 * k) := by
    have := kd.hk.ne'
    field_simp
    linarith
  rw [hc]
  have hn2 : n ^ 2 = D * (ζ₁ ^ 2 - ξ₁ ^ 2) / (2 * (k - b) * ζ₁ ^ 2 * ξ₁) := by
    rw [eq_div_iff (by positivity)]
    exact hN
  rw [hn2]
  have := kd.hk.ne'
  have := hD.ne'
  have := hkb.ne'
  field_simp
  ring

end LatticeFracture

/-
# Soft glue: the lattice resistance is the continuum value plus a small radiation correction

For the harmonic lattice the exact resistance is `R = Γ (ζ₁/ξ₁)²` with `Γ = k_p r²/2` the
energy of the snapped bond, which is the resistance of the Cauchy–Born continuum.  Here the
excess `R - Γ` (the energy radiated into the wake) is bounded explicitly by a multiple of
`Γ k_p/k`.
-/
import LatticeFracture.WienerHopf.SoftAdmissible
import LatticeFracture.Fracture.BiharmonicExistence

namespace LatticeFracture

open Real

theorem KernelData.xi_sq_ge {k b kp ξ₁ ζ₁ : ℝ} (h : KernelData k b kp ξ₁ ζ₁) :
    12 * (k - b) ≤ k * ξ₁ ^ 2 := by
  have hc := cos_le_quartic h.hξ.le
  have hr := h.free_root
  have hx : 0 < ξ₁ ^ 2 := pow_pos h.hξ 2
  have hk := h.hk
  have h0 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * k)
  have h1 : k * ξ₁ ^ 2 - k * ξ₁ ^ 4 / 12 ≤ b * ξ₁ ^ 2 := by nlinarith
  by_contra hcon
  push Not at hcon
  nlinarith [mul_lt_mul_of_pos_right hcon hx]

variable {k m w : ℝ}

/-- **Soft glue: lattice resistance = continuum value + small radiation correction.**  For a
crack speed between half the sound speed and the sound speed and `k_p ≤ k/400`, the exact
lattice resistance lies between the continuum value `Γ = k_p r²/2` and
`Γ (1 + (k_p/k) · C(v))` with `C(v) = k/(12 (k - m w²)) · (k/(k - m w²) + 7.32)`. -/
theorem soft_glue_resistance (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 400 * kp ≤ k) (r : ℝ) :
    kp / 2 * r ^ 2 ≤ latticeResistance k m kp w r ∧
      latticeResistance k m kp w r ≤ kp / 2 * r ^ 2
        * (1 + kp / k * (k / (12 * (k - m * w ^ 2))) * (k / (k - m * w ^ 2) + 7.32)) := by
  have kd := kernelData_of_speed hk hlo hhi hkp
  obtain ⟨β, hβ, hβ2, hroot⟩ := exists_beta hk hhi hkp
  have S : SoftData k (m * w ^ 2) kp (freeWavenumber k m w) (bondedWavenumber k m kp w) β :=
    ⟨kd, hβ, hroot, hlo, by linarith⟩
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  have e2 := S.kd.Dt0_c S.root
  have hx := kd.xi_sq_ge
  have hξ0 : 0 < (freeWavenumber k m w) ^ 2 := pow_pos kd.hξ 2
  have hD : 0 < k - m * w ^ 2 := by linarith
  obtain ⟨ξ2, hξ2⟩ : ∃ ξ2 : ℝ, ξ2 = (freeWavenumber k m w) ^ 2 := ⟨_, rfl⟩
  obtain ⟨ζ2, hζ2⟩ : ∃ ζ2 : ℝ, ζ2 = (bondedWavenumber k m kp w) ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = k - m * w ^ 2 := ⟨_, rfl⟩
  have hca : ζ2 - β ^ 2 - ξ2 = kp * Dc k (freeWavenumber k m w) (bondedWavenumber k m kp w) β := by
    rw [hζ2, hξ2]; unfold Dc; linarith
  rw [← hξ2] at hξ0 hx
  rw [← hDd] at hD hβ2 hx ⊢
  have hkD : kp * Dc k (freeWavenumber k m w) (bondedWavenumber k m kp w) β ≤ 7.32 * kp / k := by
    have := mul_le_mul_of_nonneg_left hD1 hkp.le
    rw [show 7.32 * kp / k = kp * (7.32 / k) by ring]; exact this
  have hkD0 : 0 ≤ kp * Dc k (freeWavenumber k m w) (bondedWavenumber k m kp w) β := mul_nonneg hkp.le hD0
  have hdiff : ζ2 - ξ2 ≤ kp / D + 7.32 * kp / k := by linarith
  have hdiff0 : 0 ≤ ζ2 - ξ2 := by nlinarith [sq_nonneg β]
  have hratio : ζ2 / ξ2 = 1 + (ζ2 - ξ2) / ξ2 := by field_simp; ring
  have hinv : 1 / ξ2 ≤ k / (12 * D) := by
    rw [div_le_div_iff₀ hξ0 (by positivity)]; linarith
  have hup : (ζ2 - ξ2) / ξ2 ≤ (kp / D + 7.32 * kp / k) * (k / (12 * D)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hdiff hinv (by positivity) (by positivity)
  have e3 : (kp / D + 7.32 * kp / k) * (k / (12 * D))
      = kp / k * (k / (12 * D)) * (k / D + 7.32) := by
    field_simp
  have hΓ : 0 ≤ kp / 2 * r ^ 2 := by positivity
  unfold latticeResistance
  rw [div_pow, ← hξ2, ← hζ2, hratio]
  constructor
  · nlinarith [mul_nonneg hΓ (div_nonneg hdiff0 hξ0.le)]
  · refine mul_le_mul_of_nonneg_left ?_ hΓ
    linarith

/-- **Biharmonic lattice with soft glue, small tip stretch.**  For the bilinear lattice
(`k₀` below `d_on`, any `k₁` above), a speed between half the sound speed and the sound
speed of the `k₀` chain and `k_p ≤ k₀/400`, there is `r₀ > 0` such that for `|r| ≤ r₀` a
steady crack exists, no bond passes `d_on`, and its energy release per bond lies between
the continuum value `Γ = k_p r²/2` and `Γ (1 + (k_p/k₀) C(v))`. -/
theorem biharmonic_soft_glue_resistance {k₀ m kp w don : ℝ} (k₁ : ℝ) (hk : 0 < k₀)
    (hlo : k₀ / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k₀) (hkp : 0 < kp) (hK : 400 * kp ≤ k₀)
    (hdon : 0 < don) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, |r| ≤ r₀ →
      ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
        SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon.le) m kp w U U1 U2 ∧
        LatticeCrackSolution k₀ m kp w r ε c₀ A (freeWavenumber k₀ m w) φ C δ U U1 U2 ∧
        (∀ η, U (η + 1) - U η ≤ don) ∧
        kp / 2 * r ^ 2 ≤ (k₀ - m * w ^ 2) / 2 * ε ^ 2 ∧
        (k₀ - m * w ^ 2) / 2 * ε ^ 2 ≤ kp / 2 * r ^ 2
          * (1 + kp / k₀ * (k₀ / (12 * (k₀ - m * w ^ 2))) * (k₀ / (k₀ - m * w ^ 2) + 7.32)) := by
  obtain ⟨r₀, hr₀, h⟩ := biharmonic_crack_exists (m := m) (w := w) k₁ hk hlo hhi hkp hdon
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨ε, c₀, A, φ, C, δ, U, U1, U2, h1, h2, h3, h4⟩ := h r hr
  obtain ⟨b1, b2⟩ := soft_glue_resistance hk hlo hhi hkp hK r
  exact ⟨ε, c₀, A, φ, C, δ, U, U1, U2, h1, h2, h3, by rw [h4]; exact b1, by rw [h4]; exact b2⟩

end LatticeFracture

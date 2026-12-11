/-
# From reference values to the coefficients of the bound system

The window companion and its integrals at the true parameters `(b, ω, ξ₁)` differ from their
values at rational reference parameters `(b₀, ω₀, ξ₀)` by explicit Lipschitz terms, and the
coefficients `sysA`, `sysCh`, `sysGm`, `sysAh`, `alphaM` are rational expressions in them.
-/
import LatticeFracture.Analytic.SysMatched

namespace LatticeFracture

open Set Real

variable {k b b₀ ω ω₀ ηs L α β' : ℝ}

/-- **Transfer of the window companion**: end value, mass and wave integral. -/
theorem basis_transfer (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hω₀ : 0 < ω₀) (hω₀π : ω₀ ≤ π)
    (hωb : ω ^ 2 * b = k) (hωb₀ : ω₀ ^ 2 * b₀ = k) (hL : 1 ≤ L) (ψ ξ ξ₀ : ℝ) :
    |winV k b ω ηs L α β' (ηs + 1) - winV k b₀ ω₀ ηs L α β' (ηs + 1)|
        ≤ |ω₀ ^ 2 - ω ^ 2| * (|α| + |β'|) / 4 ∧
    |sMv k b ω ηs L α β' - sMv k b₀ ω₀ ηs L α β'| ≤ |ω₀ ^ 2 - ω ^ 2| * (|α| + |β'|) / 12 ∧
    |sCv k b ω ηs L α β' ψ ξ - sCv k b₀ ω₀ ηs L α β' ψ ξ₀|
        ≤ |ω₀ ^ 2 - ω ^ 2| * (|α| + |β'|) / 12 + |ξ - ξ₀| * (|α| + |β'|) / 24 := by
  have hΨ : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |cubT L α β' (ηs + 1) (t + 1)| ≤ |α| + |β'| :=
    fun t h1 h2 => cubT_window_abs_le hL h1 h2
  refine ⟨?_, ?_, ?_⟩
  · have h := compV_diff_sq (a := ηs) hk hω hωπ hω₀ hω₀π hωb hωb₀ cubT_hasDerivAt
      cubT1_hasDerivAt cubT2_hasDerivAt cubT3_hasDerivAt hΨ (t := ηs + 1) (by linarith) le_rfl
    unfold winV
    refine h.trans (le_of_eq ?_)
    ring
  · exact compV_mass_transfer (a := ηs) hk hω hωπ hω₀ hω₀π hωb hωb₀ cubT_hasDerivAt
      cubT1_hasDerivAt cubT2_hasDerivAt cubT3_hasDerivAt hΨ
  · exact compV_wave_transfer (a := ηs) hk hω hωπ hω₀ hω₀π hωb hωb₀ cubT_hasDerivAt
      cubT1_hasDerivAt cubT2_hasDerivAt cubT3_hasDerivAt hΨ ψ ξ ξ₀

/-- Transfer of the wave integral of the oscillator kernel. -/
theorem sCs_transfer (hω₀ : 0 ≤ ω₀) (ω ηs ψ ξ ξ₀ : ℝ) :
    |sCs ω ηs ψ ξ - sCs ω₀ ηs ψ ξ₀| ≤ |ω - ω₀| / 2 + |ξ - ξ₀| * ω₀ / 6 :=
  sin_wave_transfer hω₀ ω ηs ψ ξ ξ₀

theorem sMs_eq (hω : ω ≠ 0) : ω * sMs ω ηs = 1 - cos ω := window_sin_mass hω ηs

/-- The denominator of the crossing relation per unit stiffness. -/
theorem sysN_div (hk : k ≠ 0) :
    sysN k b ω ηs L α β' / k = b / k * α - winV k b ω ηs L α β' (ηs + 1) := by
  unfold sysN; field_simp

theorem sysA_eq (hk : k ≠ 0) :
    sysA k b ω ηs L α β'
      = ω * sin ω * (1 / (b / k * α - winV k b ω ηs L α β' (ηs + 1))) := by
  rw [← sysN_div hk]; unfold sysA
  by_cases hN : sysN k b ω ηs L α β' = 0
  · simp [hN]
  · field_simp

theorem alphaM_eq (hk : k ≠ 0) :
    alphaM k b ω ηs L
      = winV k b ω ηs L 0 1 (ηs + 1) * (1 / (b / k * 1 - winV k b ω ηs L 1 0 (ηs + 1))) := by
  rw [← sysN_div hk]; unfold alphaM
  by_cases hN : sysN k b ω ηs L 1 0 = 0
  · simp [hN]
  · field_simp

theorem sysCh_eq (hω : ω ≠ 0) :
    sysCh k b ω ηs L α β' = cos ω - sysA k b ω ηs L α β' * sMv k b ω ηs L α β' := by
  unfold sysCh; rw [sMs_eq hω]; ring

theorem sysGm_eq (hω : ω ≠ 0) (k₁ : ℝ) :
    sysGm k b ω ηs L α β' k₁
      = k₁ / k * (sysA k b ω ηs L α β' * sMv k b ω ηs L α β' + (1 - cos ω)) := by
  unfold sysGm; rw [sMs_eq hω]

theorem sysAh_eq (hω : ω ≠ 0) (ρ ψ ξ₁ : ℝ) :
    sysAh k b ω ηs L α β' ρ ψ ξ₁
      = sysCh k b ω ηs L α β'
        - ρ * (cos ψ - sysA k b ω ηs L α β' * sCv k b ω ηs L α β' ψ ξ₁ - ω * sCs ω ηs ψ ξ₁) := by
  rw [sysCh_eq hω]; unfold sysAh
  have h := sMs_eq (ηs := ηs) hω
  linear_combination (-1 : ℝ) * h

/-- An enclosure of a reference value and a distance bound give an enclosure. -/
theorem enc_near {x x₀ c r d r' : ℝ} (h0 : |x₀ - c| ≤ r) (hd : |x - x₀| ≤ d) (h : r + d ≤ r') :
    |x - c| ≤ r' := by
  rw [abs_le] at h0 hd ⊢
  constructor <;> linarith [h0.1, h0.2, hd.1, hd.2]

/-- `basis_transfer` for a basis cubic, with numeric distance bounds. -/
theorem basis_transfer' (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hω₀ : 0 < ω₀) (hω₀π : ω₀ ≤ π)
    (hωb : ω ^ 2 * b = k) (hωb₀ : ω₀ ^ 2 * b₀ = k) (hL : 1 ≤ L) (hab : |α| + |β'| = 1)
    {D E : ℝ} (ψ : ℝ) {ξ ξ₀ : ℝ} (hD : |ω₀ ^ 2 - ω ^ 2| ≤ D) (hE : |ξ - ξ₀| ≤ E) :
    |winV k b ω ηs L α β' (ηs + 1) - winV k b₀ ω₀ ηs L α β' (ηs + 1)| ≤ D / 4 ∧
    |sMv k b ω ηs L α β' - sMv k b₀ ω₀ ηs L α β'| ≤ D / 12 ∧
    |sCv k b ω ηs L α β' ψ ξ - sCv k b₀ ω₀ ηs L α β' ψ ξ₀| ≤ D / 12 + E / 24 := by
  obtain ⟨h1, h2, h3⟩ := basis_transfer (ηs := ηs) (α := α) (β' := β') hk hω hωπ hω₀ hω₀π hωb
    hωb₀ hL ψ ξ ξ₀
  rw [hab] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem sCs_transfer' {ω ω₀ ξ ξ₀ D E : ℝ} (hω₀ : 0 ≤ ω₀) (ηs ψ : ℝ) (hD : |ω - ω₀| ≤ D)
    (hE : |ξ - ξ₀| ≤ E) :
    |sCs ω ηs ψ ξ - sCs ω₀ ηs ψ ξ₀| ≤ D / 2 + E * ω₀ / 6 := by
  have h := sCs_transfer hω₀ ω ηs ψ ξ ξ₀
  have : |ξ - ξ₀| * ω₀ ≤ E * ω₀ := mul_le_mul_of_nonneg_right hE hω₀
  linarith

end LatticeFracture

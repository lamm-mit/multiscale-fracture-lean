/-
# Speed limit of the crack whose bonds stay below `d_on`

Simulations of the bilinear chain (`sim/md_explore.py`) show that in the softening case the
crack speed stops growing with the load: it saturates at the speed at which the strain
emitted behind the tip reaches the onset strain.  This file proves the corresponding bound.

Far behind the tip the bond stretch of a steady crack oscillates about the emitted strain
`ε`, so a bound on all bond stretches is a bound on `ε` (`LatticeCrackSolution.strain_le`).
Since `(k - m w²) ε² / 2` is the energy release and this is at least the snapping energy
`k_p r² / 2`, a steady crack with all bonds within `d_on` satisfies
`k_p r² < (k - m w²) d_on²`, that is `w < √(k/m) · √(1 - k_p r² / (k d_on²))`
(`subdon_speed_limit`, `subdon_speed_lt`).
-/
import LatticeFracture.Fracture.BiharmonicLocal

namespace LatticeFracture

open Filter Topology

section

variable {k m kp w r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}

/-- Sum of the wake stretches at two points half a wavelength apart: the wave cancels. -/
theorem wake_stretch_pair (ε c₀ A φ : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (η : ℝ) :
    (wakeU ε c₀ A ξ φ (η + 1) - wakeU ε c₀ A ξ φ η)
      + (wakeU ε c₀ A ξ φ (η + Real.pi / ξ + 1) - wakeU ε c₀ A ξ φ (η + Real.pi / ξ))
      = 2 * ε := by
  have e1 : ξ * (η + Real.pi / ξ + 1) + φ = (ξ * (η + 1) + φ) + Real.pi := by
    field_simp; ring
  have e2 : ξ * (η + Real.pi / ξ) + φ = (ξ * η + φ) + Real.pi := by
    field_simp; ring
  simp only [wakeU]
  rw [e1, e2, Real.cos_add_pi, Real.cos_add_pi]
  ring

/-- Two-point stretch sum of the solution against that of the wake. -/
theorem LatticeCrackSolution.stretch_pair
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {η p : ℝ}
    (h1 : η + 1 ≤ 0) (h2 : η + p + 1 ≤ 0) (hp : η + p ≤ η + p + 1 := by linarith) :
    |(U (η + 1) - U η) + (U (η + p + 1) - U (η + p)) - 2 * ε
        - ((wakeU ε c₀ A ξ₁ φ (η + 1) - wakeU ε c₀ A ξ₁ φ η)
          + (wakeU ε c₀ A ξ₁ φ (η + p + 1) - wakeU ε c₀ A ξ₁ φ (η + p)) - 2 * ε)|
      ≤ 4 * (C * Real.exp (δ * (max (η + 1) (η + p + 1)))) := by
  have hδ := h.δ_pos
  have hC : 0 ≤ C := by
    have := (h.ahead 0 le_rfl).1
    simp at this
    exact (abs_nonneg _).trans this
  have mono : ∀ x, x ≤ max (η + 1) (η + p + 1) →
      C * Real.exp (δ * x) ≤ C * Real.exp (δ * max (η + 1) (η + p + 1)) := fun x hx =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hδ.le)) hC
  have a1 := ((h.behind (η + 1) h1).1).trans (mono _ (le_max_left _ _))
  have a2 := ((h.behind η (by linarith)).1).trans (mono _ ((by linarith : η ≤ η + 1).trans
    (le_max_left _ _)))
  have a3 := ((h.behind (η + p + 1) h2).1).trans (mono _ (le_max_right _ _))
  have a4 := ((h.behind (η + p) (by linarith)).1).trans (mono _ ((by linarith :
    η + p ≤ η + p + 1).trans (le_max_right _ _)))
  rw [abs_le] at a1 a2 a3 a4 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- **The emitted strain is the mean bond stretch of the wake**: if every bond stretch of a
steady crack is at most `d`, so is the strain `ε` emitted behind the tip. -/
theorem LatticeCrackSolution.strain_le
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {d : ℝ}
    (hd : ∀ η, U (η + 1) - U η ≤ d) : ε ≤ d := by
  have hδ := h.δ_pos
  set p : ℝ := Real.pi / ξ₁ with hp
  have lim : Tendsto (fun η : ℝ => 2 * d + 4 * (C * Real.exp (δ * (max (η + 1) (η + p + 1)))))
      atBot (𝓝 (2 * d + 4 * (C * 0))) := by
    have t1 : Tendsto (fun η : ℝ => max (η + 1) (η + p + 1)) atBot atBot := by
      have e : (fun η : ℝ => max (η + 1) (η + p + 1)) = fun η : ℝ => η + max 1 (p + 1) := by
        funext η
        rw [← max_add_add_left, add_assoc]
      rw [e]
      exact tendsto_atBot_add_const_right _ _ tendsto_id
    have t2 := Real.tendsto_exp_atBot.comp (t1.const_mul_atBot hδ)
    exact ((t2.const_mul C).const_mul 4).const_add (2 * d)
  have ev : ∀ᶠ η : ℝ in atBot, 2 * ε
      ≤ 2 * d + 4 * (C * Real.exp (δ * (max (η + 1) (η + p + 1)))) := by
    filter_upwards [eventually_le_atBot (-1 - |p| - 1)] with η hη
    have hp1 : η + 1 ≤ 0 := by linarith [abs_nonneg p]
    have hp2 : η + p + 1 ≤ 0 := by linarith [le_abs_self p]
    have s := h.stretch_pair (p := p) hp1 hp2
    rw [wake_stretch_pair ε c₀ A φ h.ξ₁_ne η] at s
    have := (abs_le.mp s).1
    linarith [hd η, hd (η + p)]
  have := ge_of_tendsto lim ev
  linarith

/-- The same from below. -/
theorem LatticeCrackSolution.le_strain
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {d : ℝ}
    (hd : ∀ η, d ≤ U (η + 1) - U η) : d ≤ ε := by
  have hs := h.smul (-1)
  have := hs.strain_le (d := -d) (fun η => by linarith [hd η])
  linarith

end

/-- **Speed limit when all bonds stay within `d_on`.**  A steady crack of the harmonic
lattice with tip stretch `r ≠ 0`, at a speed between half the sound speed and the sound
speed, all of whose bond stretches are at most `d_on` in absolute value, satisfies
`k_p r² < (k - m w²) d_on²`. -/
theorem subdon_speed_limit {k m kp w r ε c₀ A ξ₁ φ C δ don : ℝ} {U U1 U2 : ℝ → ℝ}
    (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k) (hkp : 0 < kp) (hr : r ≠ 0)
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2)
    (hd : ∀ η, |U (η + 1) - U η| ≤ don) :
    kp * r ^ 2 < (k - m * w ^ 2) * don ^ 2 := by
  have h1 := h.strain_le (d := don) fun η => (abs_le.mp (hd η)).2
  have h2 := h.le_strain (d := -don) fun η => (abs_le.mp (hd η)).1
  have h3 : ε ^ 2 ≤ don ^ 2 := by nlinarith
  have h4 := lattice_resistance_explicit hk hlo hhi hkp h
  have h5 := latticeResistance_gt (r := r) hk hlo hhi hkp hr
  nlinarith

/-- The same when the emitted strain is tensile: only stretches (not compressions) need to
stay below `d_on`, as in the bilinear lattice. -/
theorem subdon_speed_limit_tensile {k m kp w r ε c₀ A ξ₁ φ C δ don : ℝ} {U U1 U2 : ℝ → ℝ}
    (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k) (hkp : 0 < kp) (hr : r ≠ 0)
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hε : 0 ≤ ε)
    (hd : ∀ η, U (η + 1) - U η ≤ don) :
    kp * r ^ 2 < (k - m * w ^ 2) * don ^ 2 := by
  have h1 := h.strain_le (d := don) hd
  have h3 : ε ^ 2 ≤ don ^ 2 := by nlinarith
  have h4 := lattice_resistance_explicit hk hlo hhi hkp h
  have h5 := latticeResistance_gt (r := r) hk hlo hhi hkp hr
  nlinarith

/-- **Speed limit, in terms of the speed.**  Under the hypotheses of `subdon_speed_limit`
the crack speed is below `√((k - k_p r²/d_on²)/m)`: the sound speed reduced by the factor
`√(1 - k_p r² / (k d_on²))`. -/
theorem subdon_speed_lt {k m kp w r ε c₀ A ξ₁ φ C δ don : ℝ} {U U1 U2 : ℝ → ℝ}
    (hk : 0 < k) (hm : 0 < m) (hw : 0 < w) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    (hkp : 0 < kp) (hr : r ≠ 0) (hdon : 0 < don)
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2)
    (hd : ∀ η, |U (η + 1) - U η| ≤ don) :
    w < Real.sqrt ((k - kp * r ^ 2 / don ^ 2) / m) := by
  have h1 := subdon_speed_limit hk hlo hhi hkp hr h hd
  have h2 : kp * r ^ 2 / don ^ 2 < k - m * w ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    exact h1
  apply Real.lt_sqrt_of_sq_lt
  rw [lt_div_iff₀ hm]
  nlinarith

end LatticeFracture

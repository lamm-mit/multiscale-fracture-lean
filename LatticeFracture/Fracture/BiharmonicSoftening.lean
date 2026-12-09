/-
# Biharmonic bar that softens with strain: the supersonic case of Buehler & Gao (2004)

This is the case studied in the paper: the potential softens with strain (`E₁ ≤ E₀`; the
paper's `E_g < E_l`).  The far field is loaded into the soft large-strain branch
(`εₒₙ ≤ ε₀`), the material at the crack tip is at small strain (`ε_t ≤ εₒₙ`) and therefore
stiff: an elastically stiff zone at the tip.

For a stress–strain law that softens with strain an unloading wave steepens, so the far
state and the tip state are separated by a single shock front moving with a speed `s`
between the two wave speeds.  The exact solution is fixed by the jump conditions at the
shock (`JumpConditions … (-s) ε₀ 0 ε_t (-v ε_t)`).  Proved here:

* `shock_speed_bounds`: `E₁ ≤ ρ s² ≤ E₀`, the shock is faster than far-field sound and
  slower than local sound.
* `shockWindowEnergy_hasDerivAt`, `shock_dissipation_eq`, `shock_dissipation_nonneg`:
  the bar loses mechanical energy at the rate `G v + D`, where `G` is the energy release
  rate at the tip and `D = s (E₀ - E₁)(εₒₙ - ε_t)(ε₀ - εₒₙ)/2 ≥ 0` is dissipated at the
  shock (in the lattice: thermalised).
* `softening_tipEnergyRelease`, `softening_speed_lt`: `G = ρ ε_t² (c₀² - v²)/2`, so a
  crack that needs energy to advance is slower than the *local* (small-strain) wave speed
  `c₀`, whatever the far-field wave speed.
* `exists_supersonic_softening`: every speed between the far-field wave speed `c₁` and
  the local wave speed `c₀` is attained by an exact solution: supersonic crack propagation
  with respect to the far field.
* `jump_elim`, `local_ansatz_exact_iff`: comparison with the "local elastic properties"
  formula of the paper for the emitted strain, `ε_e = σ₀ / (E_l (1 + α_l))` (eq. 22).
  That formula satisfies the jump conditions of the bilinear continuum iff the far field
  is on the linear branch (`σ₀ = E₀ ε₀`); in the hyperelastic case it is an approximation,
  and `local_ansatz_lt_exact` shows that it underestimates the exact tip strain.
-/
import LatticeFracture.Fracture.Biharmonic

namespace LatticeFracture

variable {E₀ E₁ εon ρ c₀ c₁ v s ε₀ εt Γ : ℝ}

/-- Mechanical energy in the window `[-L, tip]` when the far state `(ε₀, 0)` and the tip
state `(ε_t, -v ε_t)` are separated by a single front moving with speed `s`. -/
noncomputable def shockWindowEnergy (ρ : ℝ) (W : ℝ → ℝ) (ε₀ εt v s L t : ℝ) : ℝ :=
  W ε₀ * (L - s * t) + (W εt + ρ / 2 * (v * εt) ^ 2) * ((s + v) * t)

/-- **Energy balance with a shock** (any material).  The mechanical energy decreases at
the rate `G v + s (W(ε₀) - W(ε_t) - (σ(ε₀) + σ(ε_t))(ε₀ - ε_t)/2)`: the first term is the
energy flux into the crack tip, the second the dissipation at the front. -/
theorem shockWindowEnergy_hasDerivAt {W σ : ℝ → ℝ}
    (hj : JumpConditions ρ σ (-s) ε₀ 0 εt (-(v * εt))) (L t : ℝ) :
    HasDerivAt (fun r => shockWindowEnergy ρ W ε₀ εt v s L r)
      (-(tipEnergyRelease ρ W σ v εt * v)
        - s * (W ε₀ - W εt - (σ ε₀ + σ εt) / 2 * (ε₀ - εt))) t := by
  have h1 : HasDerivAt (fun r : ℝ => L - s * r) (-s) t := by
    have h := ((hasDerivAt_id t).const_mul s).const_sub L
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ => (s + v) * r) (s + v) t := by
    have h := (hasDerivAt_id t).const_mul (s + v)
    exact h.congr_deriv (by ring)
  have h3 := (h1.const_mul (W ε₀)).add (h2.const_mul (W εt + ρ / 2 * (v * εt) ^ 2))
  refine h3.congr_deriv ?_
  unfold tipEnergyRelease
  linear_combination (-(σ εt + ρ * s * v * εt / 2)) * hj.kinematic
    + (s * (ε₀ - εt) / 2) * hj.momentum

/-- Eliminating the front speed from the jump conditions:
`ρ v² ε_t² = (σ(ε₀) - σ(ε_t)) (ε₀ - ε_t)`. -/
theorem jump_elim {σ : ℝ → ℝ} (hj : JumpConditions ρ σ (-s) ε₀ 0 εt (-(v * εt))) :
    ρ * v ^ 2 * εt ^ 2 = (σ ε₀ - σ εt) * (ε₀ - εt) := by
  linear_combination (-(ρ * v * εt)) * hj.kinematic + (ε₀ - εt) * hj.momentum

/-- Dissipation at the shock in the bilinear material: the area between the chord and
the stress–strain curve. -/
theorem shock_dissipation_eq (hfar : εon ≤ ε₀) (htip : εt ≤ εon) :
    biharmonicEnergy E₀ E₁ εon ε₀ - biharmonicEnergy E₀ E₁ εon εt
        - (biharmonicForce E₀ E₁ εon ε₀ + biharmonicForce E₀ E₁ εon εt) / 2 * (ε₀ - εt)
      = (E₀ - E₁) / 2 * (εon - εt) * (ε₀ - εon) := by
  rw [biharmonicEnergy_of_ge hfar, biharmonicEnergy_of_le htip, biharmonicForce_of_ge hfar,
    biharmonicForce_of_le htip]
  ring

/-- The shock dissipates energy (never creates it) exactly because the material softens. -/
theorem shock_dissipation_nonneg (hsoft : E₁ ≤ E₀) (hs : 0 ≤ s) (hfar : εon ≤ ε₀)
    (htip : εt ≤ εon) :
    0 ≤ s * (biharmonicEnergy E₀ E₁ εon ε₀ - biharmonicEnergy E₀ E₁ εon εt
        - (biharmonicForce E₀ E₁ εon ε₀ + biharmonicForce E₀ E₁ εon εt) / 2 * (ε₀ - εt)) := by
  rw [shock_dissipation_eq hfar htip]
  have h1 : 0 ≤ (E₀ - E₁) / 2 := by linarith
  have h2 : 0 ≤ εon - εt := by linarith
  have h3 : 0 ≤ ε₀ - εon := by linarith
  positivity

/-- **Admissibility of the shock**: its speed lies between the far-field (soft) and the
local (stiff) wave speed, `E₁ ≤ ρ s² ≤ E₀`. -/
theorem shock_speed_bounds (hsoft : E₁ ≤ E₀) (hfar : εon ≤ ε₀) (htip : εt ≤ εon)
    (hlt : εt < ε₀)
    (hj : JumpConditions ρ (biharmonicForce E₀ E₁ εon) (-s) ε₀ 0 εt (-(v * εt))) :
    E₁ ≤ ρ * s ^ 2 ∧ ρ * s ^ 2 ≤ E₀ := by
  have hm := hj.momentum
  have hk := hj.kinematic
  rw [biharmonicForce_of_ge hfar, biharmonicForce_of_le htip] at hm
  have hd : 0 < ε₀ - εt := by linarith
  have key : ρ * s ^ 2 * (ε₀ - εt) = E₀ * (εon - εt) + E₁ * (ε₀ - εon) := by
    linear_combination hm + (ρ * s) * hk
  have h2 : 0 ≤ εon - εt := by linarith
  have h3 : 0 ≤ ε₀ - εon := by linarith
  constructor
  · by_contra hcon
    have hcon' : ρ * s ^ 2 < E₁ := not_le.mp hcon
    nlinarith [mul_lt_mul_of_pos_right hcon' hd, mul_nonneg (sub_nonneg.mpr hsoft) h2]
  · by_contra hcon
    have hcon' : E₀ < ρ * s ^ 2 := not_le.mp hcon
    nlinarith [mul_lt_mul_of_pos_right hcon' hd, mul_nonneg (sub_nonneg.mpr hsoft) h3]

/-- Energy release rate at a tip in the small-strain (stiff) zone:
`G = ρ ε_t² (c₀² - v²) / 2`. -/
theorem softening_tipEnergyRelease (hE₀ : E₀ = ρ * c₀ ^ 2) (htip : εt ≤ εon) :
    tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v εt
      = ρ / 2 * εt ^ 2 * (c₀ ^ 2 - v ^ 2) := by
  unfold tipEnergyRelease
  rw [biharmonicEnergy_of_le htip, biharmonicForce_of_le htip, hE₀]
  ring

/-- **The limiting speed is the local wave speed.**  If the crack consumes energy
(`G = Γ > 0`), it is slower than the small-strain wave speed `c₀` of the stiff zone at the
tip, independently of the far-field wave speed. -/
theorem softening_speed_lt (hρ : 0 < ρ) (hc : 0 < c₀) (hv : 0 ≤ v) (hE₀ : E₀ = ρ * c₀ ^ 2)
    (htip : εt ≤ εon) (hΓ : 0 < Γ)
    (hG : tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v εt
      = Γ) : v < c₀ := by
  rw [softening_tipEnergyRelease hE₀ htip] at hG
  by_contra hcon
  have hcon' : c₀ ≤ v := not_lt.mp hcon
  have h1 : c₀ ^ 2 ≤ v ^ 2 := by nlinarith
  have h2 : 0 ≤ ρ / 2 * εt ^ 2 := by positivity
  nlinarith [mul_nonneg h2 (sub_nonneg.mpr h1)]

/-- **Supersonic crack propagation.**  In the softening material (`c₁ < c₀`), every speed
`v` between the far-field wave speed `c₁` and the local wave speed `c₀` is the speed of an
exact solution: there are a far-field strain in the soft branch, a tip strain in the stiff
branch, a front satisfying the jump conditions and a positive fracture energy with
`G = Γ`. -/
theorem exists_supersonic_softening (hρ : 0 < ρ) (hc₁ : 0 < c₁) (hE₀ : E₀ = ρ * c₀ ^ 2)
    (hE₁ : E₁ = ρ * c₁ ^ 2) (hon : 0 < εon) (hv₁ : c₁ < v) (hv₀ : v < c₀) :
    ∃ ε₀ εt s Γ : ℝ, εon ≤ ε₀ ∧ εt ≤ εon ∧ 0 < s ∧ 0 < Γ ∧
      JumpConditions ρ (biharmonicForce E₀ E₁ εon) (-s) ε₀ 0 εt (-(v * εt)) ∧
      tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v εt
        = Γ := by
  have hv : 0 < v := by linarith
  have hfar : εon ≤ εon * (1 + v / c₁) := by
    have : 0 ≤ εon * (v / c₁) := by positivity
    linarith
  refine ⟨εon * (1 + v / c₁), εon, c₁, ρ / 2 * εon ^ 2 * (c₀ ^ 2 - v ^ 2), hfar, le_refl _,
    hc₁, ?_, ?_, softening_tipEnergyRelease hE₀ (le_refl _)⟩
  · have : 0 < c₀ ^ 2 - v ^ 2 := by nlinarith
    positivity
  · constructor
    · field_ring
    · rw [biharmonicForce_of_ge hfar, biharmonicForce_of_le (le_refl εon), hE₀, hE₁]
      field_ring

/-! ### Comparison with the "local elastic properties" formula of the paper -/

/-- The paper's emitted strain (eq. 22), `ε_e = σ₀ / (E₀ (1 + v/c₀))`, written with
`ε_lin = σ₀ / E₀`, satisfies the exact relation `jump_elim` iff the far field lies on the
linear branch, i.e. iff the actual far-field strain `ε₀` equals `ε_lin`. -/
theorem local_ansatz_exact_iff {σ₀ εlin : ℝ} (hρ : 0 < ρ) (hc : 0 < c₀) (hv : 0 < v)
    (hE₀ : E₀ = ρ * c₀ ^ 2) (hlin : 0 < εlin) (hσ : σ₀ = E₀ * εlin) :
    ρ * v ^ 2 * tipStrain εlin c₀ v ^ 2
        = (σ₀ - E₀ * tipStrain εlin c₀ v) * (ε₀ - tipStrain εlin c₀ v)
      ↔ ε₀ = εlin := by
  have hcv : 0 < c₀ + v := by linarith
  have hP := tipStrain_mul (ε₀ := εlin) hcv.ne'
  have hPpos : 0 < tipStrain εlin c₀ v := by
    unfold tipStrain; positivity
  rw [hσ, hE₀]
  generalize tipStrain εlin c₀ v = εP at hP hPpos ⊢
  constructor
  · intro Q
    have h : ρ * v * εP * c₀ * (εlin - ε₀) = 0 := by
      linear_combination Q - (ρ * v * εP + ρ * c₀ * (ε₀ - εP)) * hP
    have hne : ρ * v * εP * c₀ ≠ 0 := by positivity
    have := (mul_eq_zero.mp h).resolve_left hne
    linarith
  · intro h
    subst h
    linear_combination (ρ * v * εP + ρ * c₀ * (ε₀ - εP)) * hP

/-- In the hyperelastic case (far-field strain larger than the linear estimate
`ε_lin = σ₀/E₀`), the residual of the exact relation at the paper's value is positive,
and it is negative at `ε_lin`: the exact tip strain lies strictly between the paper's
value and `ε_lin`, so eq. 22 underestimates the emitted strain. -/
theorem local_ansatz_lt_exact {σ₀ εlin : ℝ} (hρ : 0 < ρ) (hc : 0 < c₀) (hv : 0 < v)
    (hE₀ : E₀ = ρ * c₀ ^ 2) (hlin : 0 < εlin) (hσ : σ₀ = E₀ * εlin) (hhyper : εlin < ε₀) :
    0 < (σ₀ - E₀ * tipStrain εlin c₀ v) * (ε₀ - tipStrain εlin c₀ v)
          - ρ * v ^ 2 * tipStrain εlin c₀ v ^ 2
      ∧ (σ₀ - E₀ * εlin) * (ε₀ - εlin) - ρ * v ^ 2 * εlin ^ 2 < 0 := by
  have hcv : 0 < c₀ + v := by linarith
  have hP := tipStrain_mul (ε₀ := εlin) hcv.ne'
  have hPpos : 0 < tipStrain εlin c₀ v := by
    unfold tipStrain; positivity
  rw [hσ, hE₀]
  generalize tipStrain εlin c₀ v = εP at hP hPpos ⊢
  constructor
  · have h : (ρ * c₀ ^ 2 * εlin - ρ * c₀ ^ 2 * εP) * (ε₀ - εP) - ρ * v ^ 2 * εP ^ 2
        = ρ * v * εP * c₀ * (ε₀ - εlin) := by
      linear_combination (-(ρ * v * εP + ρ * c₀ * (ε₀ - εP))) * hP
    rw [h]
    have : 0 < ε₀ - εlin := by linarith
    positivity
  · have : 0 < ρ * v ^ 2 * εlin ^ 2 := by positivity
    nlinarith

end LatticeFracture

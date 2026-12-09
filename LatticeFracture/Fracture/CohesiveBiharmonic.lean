/-
# R(v) for the biharmonic (bilinear) chain, from the bond-snapping rule

`cohesive_energy_criterion` holds for every material.  This file supplies, for the
bilinear material, the profiles of the bonded part to which it applies, and the one case
in which the fracture resistance is *not* the bond energy.

* `biharmonic_flux_strictMono`, with `tip_strain_continuous`: for a crack slower than both
  wave speeds the strain is continuous at the tip.
* `biharmonic_snapping_energy_lower`: tip strain below the onset strain (in particular the
  softening chain with a stiff zone at the tip, the supersonic case of Buehler & Gao):
  the bonded part is the harmonic cohesive zone with the small-strain modulus and
  `G = κ r²/2 = Γ`.
* Stiffening chain, crack faster than the small-strain wave speed (`c₀ < v < c₁`): the
  material ahead of the tip cannot be warned by a wave.  The bonded part is at rest up to
  a **shock front** that runs with the tip, a distance `ℓ` ahead of it
  (`shockProfile`, `shockZoneLength`).  Then
  `G = κ r²/2 + D(v)`, `D(v) = (E₁ - E₀)(ρ v² - E₀) εₒₙ² / (2 (E₁ - ρ v²)) > 0`
  (`intersonic_snapping_energy`, `shock_dissipation_pos`): the fracture resistance is
  `R(v) = Γ + D(v)`, larger than the bond energy by the energy dissipated in the shock.
  `exists_intersonic_crack` shows that such cracks exist for every `c₀ < v < c₁`, and
  `intersonic_criterion_iff` gives the equation for their speed.
-/
import LatticeFracture.Fracture.CohesiveZone
import LatticeFracture.Fracture.Biharmonic
import Mathlib.Analysis.SpecialFunctions.Arsinh

namespace LatticeFracture

open Filter Topology Set

variable {E₀ E₁ εon ρ κ r v c₀ c₁ ε₀ Γ : ℝ}

theorem biharmonicForce_continuous (k₀ k₁ don : ℝ) :
    Continuous (biharmonicForce k₀ k₁ don) := by
  show Continuous (fun d : ℝ => if d ≤ don then k₀ * d else k₀ * don + k₁ * (d - don))
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  rw [hx]; ring

/-- For a crack slower than both wave speeds, the momentum flux `σ(ε) - ρ v² ε` is
strictly increasing in the strain. -/
theorem biharmonic_flux_strictMono (h₀ : ρ * v ^ 2 < E₀) (h₁ : ρ * v ^ 2 < E₁) :
    StrictMono (fun e => biharmonicForce E₀ E₁ εon e - ρ * v ^ 2 * e) := by
  intro x y hxy
  have hd : 0 < y - x := sub_pos.mpr hxy
  simp only [biharmonicForce]
  split_ifs with hx hy hy
  · nlinarith [mul_pos (sub_pos.mpr h₀) hd]
  · have hy' : 0 < y - εon := by linarith
    nlinarith [mul_nonneg (sub_pos.mpr h₀).le (sub_nonneg.mpr hx), mul_pos (sub_pos.mpr h₁) hy']
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr h₁) hd]

/-! ### Tip strain below the onset strain -/

theorem harmonicProfileStrain_le (hκ : 0 < κ) (hsub : 0 < E₀ - ρ * v ^ 2) (hr : 0 ≤ r)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    harmonicProfileStrain E₀ ρ κ r v ξ ≤ zoneDecay E₀ ρ κ v * r := by
  unfold harmonicProfileStrain
  have hμ := zoneDecay_pos hκ hsub
  have h1 : Real.exp (-(zoneDecay E₀ ρ κ v * ξ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hμ.le hξ])
  exact mul_le_of_le_one_right (mul_nonneg hμ.le hr) h1

/-- **Bilinear chain, tip in the small-strain zone: `G = Γ`.**  The harmonic cohesive zone
with the small-strain modulus `E₀` solves the steady equation of the bilinear material as
long as the tip strain `μ₀ r` does not exceed the onset strain, and the energy release
rate at the tip is the bond energy `κ r²/2`, whatever the large-strain modulus `E₁` and
however fast the crack is compared with the large-strain wave speed. -/
theorem biharmonic_snapping_energy_lower (hκ : 0 < κ) (hsub : 0 < E₀ - ρ * v ^ 2)
    (hr : 0 ≤ r) (htip : zoneDecay E₀ ρ κ v * r ≤ εon) :
    tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
        (zoneDecay E₀ ρ κ v * r) = κ / 2 * r ^ 2 := by
  have hon : 0 ≤ εon := le_trans (mul_nonneg (zoneDecay_pos hκ hsub).le hr) htip
  have hle : ∀ x, 0 ≤ x → harmonicProfileStrain E₀ ρ κ r v x ≤ εon := fun x hx =>
    (harmonicProfileStrain_le hκ hsub hr hx).trans htip
  have key := cohesive_energy_criterion (ρ := ρ) (v := v) (κ := κ)
    (W := biharmonicEnergy E₀ E₁ εon) (σ := biharmonicForce E₀ E₁ εon)
    (U := harmonicProfile E₀ ρ κ r v) (ε := harmonicProfileStrain E₀ ρ κ r v)
    (ε' := fun ξ => -(zoneDecay E₀ ρ κ v ^ 2 * r * Real.exp (-(zoneDecay E₀ ρ κ v * ξ))))
    (S' := fun ξ => E₀ * -(zoneDecay E₀ ρ κ v ^ 2 * r * Real.exp (-(zoneDecay E₀ ρ κ v * ξ))))
    (biharmonicEnergy_hasDerivAt E₀ E₁ εon) (by simp [biharmonicEnergy, hon])
    (biharmonicForce_continuous E₀ E₁ εon)
    (continuous_iff_continuousAt.mpr fun ξ =>
      (harmonicProfile_hasDerivAt E₀ ρ κ r v ξ).continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun ξ =>
      (harmonicProfileStrain_hasDerivAt E₀ ρ κ r v ξ).continuousAt).continuousOn
    (fun ξ _ => (harmonicProfile_hasDerivAt E₀ ρ κ r v ξ).hasDerivWithinAt)
    (fun ξ _ => (harmonicProfileStrain_hasDerivAt E₀ ρ κ r v ξ).hasDerivWithinAt)
    (fun ξ hξ => by
      have h := ((harmonicProfileStrain_hasDerivAt E₀ ρ κ r v ξ).const_mul
        E₀).hasDerivWithinAt (s := Ici ξ)
      refine h.congr (fun x hx => ?_) ?_
      · exact biharmonicForce_of_le (hle x (le_trans hξ hx))
      · exact biharmonicForce_of_le (hle ξ hξ))
    (fun ξ _ => harmonicProfile_ode hκ.le hsub r ξ)
    (harmonicProfile_tendsto hκ hsub r) (harmonicProfileStrain_tendsto hκ hsub r)
  have e1 : harmonicProfileStrain E₀ ρ κ r v 0 = zoneDecay E₀ ρ κ v * r := by
    simp [harmonicProfileStrain]
  have e2 : harmonicProfile E₀ ρ κ r v 0 = -r := by simp [harmonicProfile]
  rw [e1, e2] at key
  rw [key]
  ring

/-! ### Stiffening chain, crack faster than the small-strain wave speed -/

/-- Strain behind a shock that runs with speed `v` into the bilinear material at rest:
the intersection of the Rayleigh line `ρ v² ε` with the upper branch of the stress. -/
noncomputable def shockStrain (E₀ E₁ εon ρ v : ℝ) : ℝ := (E₁ - E₀) * εon / (E₁ - ρ * v ^ 2)

theorem lt_shockStrain (h₀ : E₀ < ρ * v ^ 2) (h₁ : ρ * v ^ 2 < E₁) (hon : 0 < εon) :
    εon < shockStrain E₀ E₁ εon ρ v := by
  unfold shockStrain
  rw [lt_div_iff₀ (sub_pos.mpr h₁)]
  nlinarith

/-- The shock state satisfies the momentum jump condition against the state of rest. -/
theorem shockStrain_rayleigh (h₁ : ρ * v ^ 2 < E₁) (hge : εon ≤ shockStrain E₀ E₁ εon ρ v) :
    biharmonicForce E₀ E₁ εon (shockStrain E₀ E₁ εon ρ v)
      = ρ * v ^ 2 * shockStrain E₀ E₁ εon ρ v := by
  have hne : E₁ - ρ * v ^ 2 ≠ 0 := (sub_pos.mpr h₁).ne'
  rw [biharmonicForce_of_ge hge]
  unfold shockStrain
  field_ring

/-- Energy dissipated in the shock, per unit length of crack advance. -/
theorem shock_dissipation (h₁ : ρ * v ^ 2 < E₁) (hge : εon ≤ shockStrain E₀ E₁ εon ρ v) :
    tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
        (shockStrain E₀ E₁ εon ρ v)
      = (E₁ - E₀) * (ρ * v ^ 2 - E₀) * εon ^ 2 / (2 * (E₁ - ρ * v ^ 2)) := by
  have hne : E₁ - ρ * v ^ 2 ≠ 0 := (sub_pos.mpr h₁).ne'
  unfold tipEnergyRelease
  rw [biharmonicEnergy_of_ge hge, biharmonicForce_of_ge hge]
  unfold shockStrain
  field_ring

theorem shock_dissipation_pos (h₀ : E₀ < ρ * v ^ 2) (h₁ : ρ * v ^ 2 < E₁) (hon : 0 < εon) :
    0 < (E₁ - E₀) * (ρ * v ^ 2 - E₀) * εon ^ 2 / (2 * (E₁ - ρ * v ^ 2)) := by
  have h2 : 0 < E₁ - E₀ := by linarith
  have h3 : 0 < ρ * v ^ 2 - E₀ := by linarith
  have h4 : 0 < E₁ - ρ * v ^ 2 := by linarith
  positivity

/-- Displacement of the bonded part between the tip (`ξ = 0`) and the shock front
(`ξ = ℓ`). -/
noncomputable def shockProfile (εs μ ℓ ξ : ℝ) : ℝ := -(εs / μ * Real.sinh (μ * (ℓ - ξ)))

/-- Its strain. -/
noncomputable def shockProfileStrain (εs μ ℓ ξ : ℝ) : ℝ := εs * Real.cosh (μ * (ℓ - ξ))

/-- Distance between the tip and the shock front, fixed by the snapping stretch `r`. -/
noncomputable def shockZoneLength (εs μ r : ℝ) : ℝ := Real.arsinh (μ * r / εs) / μ

private theorem hasDerivAt_inner (μ ℓ ξ : ℝ) :
    HasDerivAt (fun x : ℝ => μ * (ℓ - x)) (-μ) ξ := by
  have h := ((hasDerivAt_id ξ).const_sub ℓ).const_mul μ
  exact h.congr_deriv (by ring)

theorem shockProfile_hasDerivAt {μ : ℝ} (hμ : μ ≠ 0) (εs ℓ ξ : ℝ) :
    HasDerivAt (shockProfile εs μ ℓ) (shockProfileStrain εs μ ℓ ξ) ξ := by
  have h := (((hasDerivAt_inner μ ℓ ξ).sinh).const_mul (εs / μ)).neg
  refine h.congr_deriv ?_
  unfold shockProfileStrain
  field_ring

theorem shockProfileStrain_hasDerivAt (εs μ ℓ ξ : ℝ) :
    HasDerivAt (shockProfileStrain εs μ ℓ) (-(εs * μ * Real.sinh (μ * (ℓ - ξ)))) ξ := by
  have h := ((hasDerivAt_inner μ ℓ ξ).cosh).const_mul εs
  exact h.congr_deriv (by ring)

theorem le_shockProfileStrain {εs : ℝ} (hεs : 0 ≤ εs) (μ ℓ ξ : ℝ) :
    εs ≤ shockProfileStrain εs μ ℓ ξ := by
  unfold shockProfileStrain
  exact le_mul_of_one_le_right hεs (Real.one_le_cosh _)

theorem shockZoneLength_pos {εs μ : ℝ} (hεs : 0 < εs) (hμ : 0 < μ) (hr : 0 < r) :
    0 < shockZoneLength εs μ r := by
  unfold shockZoneLength
  exact div_pos (Real.arsinh_pos_iff.mpr (by positivity)) hμ

/-- At the tip the substrate bond is at its snapping stretch. -/
theorem shockProfile_tip {εs μ : ℝ} (hεs : εs ≠ 0) (hμ : μ ≠ 0) (r : ℝ) :
    shockProfile εs μ (shockZoneLength εs μ r) 0 = -r := by
  have e : μ * (shockZoneLength εs μ r - 0) = Real.arsinh (μ * r / εs) := by
    unfold shockZoneLength
    field_ring
  unfold shockProfile
  rw [e, Real.sinh_arsinh]
  field_ring

/-- At the front the displacement vanishes. -/
theorem shockProfile_front (εs μ ℓ : ℝ) : shockProfile εs μ ℓ ℓ = 0 := by
  simp [shockProfile]

theorem shockProfileStrain_front (εs μ ℓ : ℝ) : shockProfileStrain εs μ ℓ ℓ = εs := by
  simp [shockProfileStrain]

/-- Tip strain: `ε_t² = ε_s² + μ² r²`. -/
theorem shockProfileStrain_tip_sq {εs μ : ℝ} (hεs : εs ≠ 0) (hμ : μ ≠ 0) (r : ℝ) :
    shockProfileStrain εs μ (shockZoneLength εs μ r) 0 ^ 2 = εs ^ 2 + μ ^ 2 * r ^ 2 := by
  have e : μ * (shockZoneLength εs μ r - 0) = Real.arsinh (μ * r / εs) := by
    unfold shockZoneLength
    field_ring
  unfold shockProfileStrain
  rw [e, mul_pow, Real.cosh_sq, Real.sinh_arsinh]
  field_ring

/-- **Energy release rate of the intersonic crack in the stiffening chain.**  For
`E₀ < ρ v² < E₁` the profile with a shock front ahead of the tip is a steady solution of
the bonded part, and the energy release rate at the tip is the bond energy plus the shock
dissipation. -/
theorem intersonic_snapping_energy (hκ : 0 < κ) (h₀ : E₀ < ρ * v ^ 2) (h₁ : ρ * v ^ 2 < E₁)
    (hon : 0 < εon) (hr : 0 < r) :
    tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
        (shockProfileStrain (shockStrain E₀ E₁ εon ρ v) (zoneDecay E₁ ρ κ v)
          (shockZoneLength (shockStrain E₀ E₁ εon ρ v) (zoneDecay E₁ ρ κ v) r) 0)
      = κ / 2 * r ^ 2 + (E₁ - E₀) * (ρ * v ^ 2 - E₀) * εon ^ 2 / (2 * (E₁ - ρ * v ^ 2)) := by
  have hsub : 0 < E₁ - ρ * v ^ 2 := sub_pos.mpr h₁
  have hμ := zoneDecay_pos hκ hsub
  have hμ2 := zoneDecay_sq (E := E₁) (ρ := ρ) (v := v) hκ.le hsub
  have hs := lt_shockStrain h₀ h₁ hon
  have hs0 : 0 < shockStrain E₀ E₁ εon ρ v := hon.trans hs
  set εs := shockStrain E₀ E₁ εon ρ v with hεs
  set μ := zoneDecay E₁ ρ κ v with hμdef
  set ℓ := shockZoneLength εs μ r with hℓ
  have hup : ∀ x, εon ≤ shockProfileStrain εs μ ℓ x := fun x =>
    hs.le.trans (le_shockProfileStrain hs0.le μ ℓ x)
  have hfun : (fun x => biharmonicForce E₀ E₁ εon (shockProfileStrain εs μ ℓ x))
      = fun x => E₁ * shockProfileStrain εs μ ℓ x - (E₁ - E₀) * εon :=
    funext fun x => biharmonicForce_of_ge (hup x)
  have key := cohesive_energy_criterion_front (ρ := ρ) (v := v) (κ := κ)
    (W := biharmonicEnergy E₀ E₁ εon) (σ := biharmonicForce E₀ E₁ εon)
    (U := shockProfile εs μ ℓ) (ε := shockProfileStrain εs μ ℓ)
    (ε' := fun ξ => -(εs * μ * Real.sinh (μ * (ℓ - ξ))))
    (S' := fun ξ => E₁ * -(εs * μ * Real.sinh (μ * (ℓ - ξ))))
    (ℓ := ℓ) (shockZoneLength_pos hs0 hμ hr).le
    (biharmonicEnergy_hasDerivAt E₀ E₁ εon) (biharmonicForce_continuous E₀ E₁ εon)
    (continuous_iff_continuousAt.mpr fun ξ =>
      (shockProfile_hasDerivAt hμ.ne' εs ℓ ξ).continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun ξ =>
      (shockProfileStrain_hasDerivAt εs μ ℓ ξ).continuousAt).continuousOn
    (fun ξ _ => (shockProfile_hasDerivAt hμ.ne' εs ℓ ξ).hasDerivWithinAt)
    (fun ξ _ => (shockProfileStrain_hasDerivAt εs μ ℓ ξ).hasDerivWithinAt)
    (fun ξ _ => by
      rw [hfun]
      exact (((shockProfileStrain_hasDerivAt εs μ ℓ ξ).const_mul E₁).sub_const
        _).hasDerivWithinAt)
    (fun ξ _ => by
      unfold shockProfile
      have hne : μ ≠ 0 := hμ.ne'
      rw [← hμ2]
      field_ring)
    (shockProfile_front εs μ ℓ)
  rw [key, shockProfile_tip hs0.ne' hμ.ne', shockProfileStrain_front, hεs,
    shock_dissipation h₁ (lt_shockStrain h₀ h₁ hon).le]
  ring

/-- **Intersonic cracks exist, and their resistance exceeds the bond energy.**  In the
stiffening chain, for every speed between the small-strain and the large-strain wave
speed there are a load `ε₀` on the upper branch and a front distance `ℓ > 0` such that
the Hellan field of the free part and the shock profile of the bonded part fit together
at the tip (same strain, tip bond at its snapping stretch `r`), with
`G = κ r²/2 + D(v)` and `D(v) > 0`. -/
theorem exists_intersonic_crack (hc₁ : 0 < c₁) (hE₀ : E₀ = ρ * c₀ ^ 2)
    (hE₁ : E₁ = ρ * c₁ ^ 2) (hρ : 0 < ρ) (hc₀ : 0 < c₀) (hv₀ : c₀ < v) (hv₁ : v < c₁)
    (hκ : 0 < κ) (hon : 0 < εon) (hr : 0 < r) :
    ∃ ε₀ ℓ : ℝ, εon ≤ ε₀ ∧ 0 < ℓ ∧
      shockProfile (shockStrain E₀ E₁ εon ρ v) (zoneDecay E₁ ρ κ v) ℓ 0 = -r ∧
      shockProfile (shockStrain E₀ E₁ εon ρ v) (zoneDecay E₁ ρ κ v) ℓ ℓ = 0 ∧
      shockProfileStrain (shockStrain E₀ E₁ εon ρ v) (zoneDecay E₁ ρ κ v) ℓ 0
        = tipStrain ε₀ c₁ v ∧
      tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
          (tipStrain ε₀ c₁ v)
        = κ / 2 * r ^ 2 + (E₁ - E₀) * (ρ * v ^ 2 - E₀) * εon ^ 2 / (2 * (E₁ - ρ * v ^ 2)) ∧
      0 < (E₁ - E₀) * (ρ * v ^ 2 - E₀) * εon ^ 2 / (2 * (E₁ - ρ * v ^ 2)) := by
  have hv : 0 < v := hc₀.trans hv₀
  have h₀ : E₀ < ρ * v ^ 2 := by
    rw [hE₀]
    have : c₀ ^ 2 < v ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left this hρ
  have h₁ : ρ * v ^ 2 < E₁ := by
    rw [hE₁]
    have : v ^ 2 < c₁ ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left this hρ
  have hsub : 0 < E₁ - ρ * v ^ 2 := sub_pos.mpr h₁
  have hμ := zoneDecay_pos hκ hsub
  have hs := lt_shockStrain h₀ h₁ hon
  have hs0 : 0 < shockStrain E₀ E₁ εon ρ v := hon.trans hs
  have hcv : 0 < c₁ + v := by linarith
  set εs := shockStrain E₀ E₁ εon ρ v with hεs
  set μ := zoneDecay E₁ ρ κ v with hμdef
  set ℓ := shockZoneLength εs μ r with hℓ
  set εt := shockProfileStrain εs μ ℓ 0 with hεt
  have hεt_ge : εs ≤ εt := le_shockProfileStrain hs0.le μ ℓ 0
  have hεt_pos : 0 < εt := hs0.trans_le hεt_ge
  have htip : tipStrain (εt * (c₁ + v) / c₁) c₁ v = εt := by
    unfold tipStrain
    field_ring
  refine ⟨εt * (c₁ + v) / c₁, ℓ, ?_, shockZoneLength_pos hs0 hμ hr,
    shockProfile_tip hs0.ne' hμ.ne' r, shockProfile_front εs μ ℓ, htip.symm, ?_,
    shock_dissipation_pos h₀ h₁ hon⟩
  · rw [le_div_iff₀ hc₁]
    nlinarith [mul_pos hεt_pos hv]
  · rw [htip]
    exact intersonic_snapping_energy hκ h₀ h₁ hon hr

/-- **Speed equation of the intersonic crack.**  With the far-field solution on the upper
branch (`biharmonic_tipEnergyRelease`), the criterion `G = Γ + D(v)` reads
`(E₁ ε₀²/2)(c₁ - v)/(c₁ + v) = Γ + (E₁ - E₀)² εₒₙ² / (2 (E₁ - ρ v²))`.
The right-hand side grows without bound as `v → c₁`. -/
theorem intersonic_criterion_iff (hcv : c₁ + v ≠ 0) (hE : E₁ = ρ * c₁ ^ 2)
    (htip : εon ≤ tipStrain ε₀ c₁ v) (h₁ : ρ * v ^ 2 < E₁) :
    tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
        (tipStrain ε₀ c₁ v)
      = Γ + (E₁ - E₀) * (ρ * v ^ 2 - E₀) * εon ^ 2 / (2 * (E₁ - ρ * v ^ 2))
    ↔ E₁ / 2 * ε₀ ^ 2 * (c₁ - v) / (c₁ + v)
      = Γ + (E₁ - E₀) ^ 2 * εon ^ 2 / (2 * (E₁ - ρ * v ^ 2)) := by
  have hne : E₁ - ρ * v ^ 2 ≠ 0 := (sub_pos.mpr h₁).ne'
  rw [biharmonic_tipEnergyRelease hcv hE htip]
  have e : (E₁ - E₀) * (ρ * v ^ 2 - E₀) * εon ^ 2 / (2 * (E₁ - ρ * v ^ 2))
      + (E₁ - E₀) / 2 * εon ^ 2 = (E₁ - E₀) ^ 2 * εon ^ 2 / (2 * (E₁ - ρ * v ^ 2)) := by
    field_ring
  constructor <;> intro h <;> linarith

end LatticeFracture

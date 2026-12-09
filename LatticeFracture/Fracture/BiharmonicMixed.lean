/-
# Biharmonic bar, intermediate regime: the unloading wave crosses the onset strain

Stiffening material (`c₀ < c₁`), far-field strain above the onset (`εₒₙ ≤ ε₀`), tip strain
below it (`ε_t ≤ εₒₙ`).  The unloading wave then splits into two fronts:

* a fast front `x = -c₁ t` taking the far state `(ε₀, 0)` down to the onset strain,
  `(εₒₙ, c₁ (εₒₙ - ε₀))`, entirely on the stiff branch;
* a slow front `x = -c₀ t` taking the onset state to the tip state `(ε_t, -v ε_t)`,
  entirely on the soft branch.

Both fronts are characteristic (no energy is dissipated at them), and the tip sees the
small-strain material.  The result is the harmonic formula with modulus `E₀`, wave speed
`c₀` and the *effective* far-field strain `ε_eff = εₒₙ + (c₁/c₀)(ε₀ - εₒₙ)`:

  `ε_t = ε_eff c₀/(c₀ + v)`,  `G(v) = (E₀ ε_eff²/2)(c₀ - v)/(c₀ + v)`,
  `v = c₀ (G_eff - Γ)/(G_eff + Γ)`.

The regime is self-consistent iff `c₁ (ε₀ - εₒₙ) ≤ εₒₙ v` (`mixed_valid_iff`).
-/
import LatticeFracture.Fracture.Biharmonic

namespace LatticeFracture

variable {E₀ E₁ εon ρ c₀ c₁ v ε₀ Γ x t : ℝ}

/-- Effective far-field strain seen by the tip in the intermediate regime. -/
noncomputable def effectiveStrain (ε₀ εon c₀ c₁ : ℝ) : ℝ := εon + c₁ / c₀ * (ε₀ - εon)

/-- The relation fixing the tip strain: continuity of the displacement at both fronts. -/
theorem mixed_tipStrain_mul (hc : c₀ ≠ 0) (hcv : c₀ + v ≠ 0) :
    tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v * (c₀ + v)
      = c₀ * εon + c₁ * (ε₀ - εon) := by
  rw [tipStrain_mul hcv]
  unfold effectiveStrain
  field_ring

/-- The intermediate regime is self-consistent (tip strain at or below the onset strain)
iff `c₁ (ε₀ - εₒₙ) ≤ εₒₙ v`. -/
theorem mixed_valid_iff (hc : 0 < c₀) (hv : 0 ≤ v) :
    tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v ≤ εon ↔ c₁ * (ε₀ - εon) ≤ εon * v := by
  have hcv : 0 < c₀ + v := by linarith
  have hs := mixed_tipStrain_mul (ε₀ := ε₀) (εon := εon) (c₁ := c₁) hc.ne' hcv.ne'
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h hcv.le
    linarith
  · intro h
    by_contra hcon
    have hlt : εon < tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v := not_le.mp hcon
    have := mul_lt_mul_of_pos_right hlt hcv
    linarith

/-- The displacement field with two unloading fronts. -/
noncomputable def mixedField (ε₀ εon c₀ c₁ v x t : ℝ) : ℝ :=
  if x ≤ -(c₁ * t) then ε₀ * x
  else if x ≤ -(c₀ * t) then ε₀ * (-(c₁ * t)) + εon * (x + c₁ * t)
  else if x ≤ v * t then tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v * (x - v * t)
  else 0

/-- The bonded part of the bar does not move. -/
theorem mixedField_bonded (hc₀ : 0 < c₀) (hcc : c₀ ≤ c₁) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hx : v * t ≤ x) : mixedField ε₀ εon c₀ c₁ v x t = 0 := by
  have h0 : 0 ≤ c₀ * t := mul_nonneg hc₀.le ht
  have h1 : c₀ * t ≤ c₁ * t := mul_le_mul_of_nonneg_right hcc ht
  have h2 : 0 ≤ v * t := mul_nonneg hv ht
  unfold mixedField
  split_ifs with ha hb hd
  · have hx0 : x = 0 := by linarith
    rw [hx0, mul_zero]
  · have hx0 : x = 0 := by linarith
    have hct : c₀ * t = 0 := by linarith
    have ht0 : t = 0 := (mul_eq_zero.mp hct).resolve_left hc₀.ne'
    rw [hx0, ht0]; ring
  · have hxv : x = v * t := le_antisymm hd hx
    rw [hxv, sub_self, mul_zero]
  · rfl

/-- The displacement is continuous along the bar. -/
theorem mixedField_continuous (hc₀ : 0 < c₀) (hcc : c₀ ≤ c₁) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (ε₀ εon : ℝ) : Continuous fun x => mixedField ε₀ εon c₀ c₁ v x t := by
  have hcv : 0 < c₀ + v := by linarith
  have h1 : c₀ * t ≤ c₁ * t := mul_le_mul_of_nonneg_right hcc ht
  unfold mixedField
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
      intro x hx
      rw [hx, sub_self, mul_zero]
    · intro x hx
      have hx' : x = -(c₀ * t) := hx
      subst hx'
      have hs := mixed_tipStrain_mul (ε₀ := ε₀) (εon := εon) (c₁ := c₁) hc₀.ne' hcv.ne'
      have h : -(c₀ * t) ≤ v * t := by nlinarith [mul_nonneg hcv.le ht]
      simp only [h, ↓reduceIte]
      linear_combination t * hs
  · intro x hx
    have hx' : x = -(c₁ * t) := hx
    subst hx'
    have h : -(c₁ * t) ≤ -(c₀ * t) := by linarith
    simp only [h, ↓reduceIte]
    ring

/-- Jump conditions at the fast front (velocity `-c₁`), on the stiff branch. -/
theorem mixed_jump_fast (hE₁ : E₁ = ρ * c₁ ^ 2) (hfar : εon ≤ ε₀) :
    JumpConditions ρ (biharmonicForce E₀ E₁ εon) (-c₁) ε₀ 0 εon (c₁ * (εon - ε₀)) := by
  constructor
  · ring
  · rw [biharmonicForce_of_ge hfar, biharmonicForce_of_ge (le_refl εon), hE₁]
    ring

/-- Jump conditions at the slow front (velocity `-c₀`), on the soft branch. -/
theorem mixed_jump_slow (hc : c₀ ≠ 0) (hcv : c₀ + v ≠ 0) (hE₀ : E₀ = ρ * c₀ ^ 2)
    (htip : tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v ≤ εon) :
    JumpConditions ρ (biharmonicForce E₀ E₁ εon) (-c₀) εon (c₁ * (εon - ε₀))
      (tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v)
      (-(v * tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v)) := by
  have hs := mixed_tipStrain_mul (ε₀ := ε₀) (εon := εon) (c₁ := c₁) hc hcv
  constructor
  · linear_combination (-1 : ℝ) * hs
  · rw [biharmonicForce_of_le htip, biharmonicForce_of_le (le_refl εon), hE₀]
    linear_combination (ρ * c₀) * hs

/-- Mechanical energy in the window `[-L, tip]` for the two-front solution
(`0 ≤ t ≤ L / c₁`): far segment at rest with strain `ε₀`; middle segment `[-c₁ t, -c₀ t]`
at the onset strain with velocity `c₁ (εₒₙ - ε₀)`; tip segment `[-c₀ t, v t]` with strain
`ε_t` and velocity `-v ε_t`. -/
noncomputable def mixedWindowEnergy (ρ : ℝ) (W : ℝ → ℝ) (ε₀ εon c₀ c₁ v L t : ℝ) : ℝ :=
  W ε₀ * (L - c₁ * t)
    + (W εon + ρ / 2 * (c₁ * (εon - ε₀)) ^ 2) * ((c₁ - c₀) * t)
    + (W (tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v)
        + ρ / 2 * (v * tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v) ^ 2) * ((c₀ + v) * t)

/-- **Energy balance, intermediate regime.**  The mechanical energy of the bar decreases
exactly at the rate `G v`: nothing is lost at the two wave fronts, everything at the tip. -/
theorem mixed_energyBalance (hc : c₀ ≠ 0) (hcv : c₀ + v ≠ 0) (hE₀ : E₀ = ρ * c₀ ^ 2)
    (hE₁ : E₁ = ρ * c₁ ^ 2) (hfar : εon ≤ ε₀)
    (htip : tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v ≤ εon) (L t : ℝ) :
    HasDerivAt (fun s => mixedWindowEnergy ρ (biharmonicEnergy E₀ E₁ εon) ε₀ εon c₀ c₁ v L s)
      (-(tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
        (tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v) * v)) t := by
  have h1 : HasDerivAt (fun s : ℝ => L - c₁ * s) (-c₁) t := by
    have h := ((hasDerivAt_id t).const_mul c₁).const_sub L
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => (c₁ - c₀) * s) (c₁ - c₀) t := by
    have h := (hasDerivAt_id t).const_mul (c₁ - c₀)
    exact h.congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ => (c₀ + v) * s) (c₀ + v) t := by
    have h := (hasDerivAt_id t).const_mul (c₀ + v)
    exact h.congr_deriv (by ring)
  have h4 := ((h1.const_mul (biharmonicEnergy E₀ E₁ εon ε₀)).add
    (h2.const_mul (biharmonicEnergy E₀ E₁ εon εon + ρ / 2 * (c₁ * (εon - ε₀)) ^ 2))).add
    (h3.const_mul (biharmonicEnergy E₀ E₁ εon (tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v)
      + ρ / 2 * (v * tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v) ^ 2))
  refine h4.congr_deriv ?_
  have hs := mixed_tipStrain_mul (ε₀ := ε₀) (εon := εon) (c₁ := c₁) hc hcv
  unfold tipEnergyRelease
  rw [biharmonicEnergy_of_ge hfar, biharmonicEnergy_of_le (le_refl εon),
    biharmonicEnergy_of_le htip, biharmonicForce_of_le htip, hE₀, hE₁]
  generalize tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v = εt at hs ⊢
  linear_combination
    (ρ * c₀ ^ 2 * εt + c₀ * ρ / 2 * (v * εt + c₁ * (ε₀ - εon) + c₀ * (εon - εt))) * hs

/-- **Crack initiation and crack speed, intermediate regime.**  With
`G_eff = E₀ ε_eff² / 2`: a steady speed `0 ≤ v < c₀` whose tip strain lies on the soft
branch and which satisfies `G(v) = Γ` exists iff `Γ ≤ G_eff` and the speed
`v = c₀ (G_eff - Γ)/(G_eff + Γ)` is consistent with the regime. -/
theorem mixed_crack_speed (hc : 0 < c₀) (hE₀ : E₀ = ρ * c₀ ^ 2)
    (hG : 0 < E₀ / 2 * effectiveStrain ε₀ εon c₀ c₁ ^ 2) (hΓ : 0 < Γ) :
    (0 ≤ v ∧ v < c₀ ∧ tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v ≤ εon ∧
        tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
          (tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v) = Γ)
      ↔ (Γ ≤ E₀ / 2 * effectiveStrain ε₀ εon c₀ c₁ ^ 2 ∧
          v = c₀ * (E₀ / 2 * effectiveStrain ε₀ εon c₀ c₁ ^ 2 - Γ)
            / (E₀ / 2 * effectiveStrain ε₀ εon c₀ c₁ ^ 2 + Γ) ∧
          tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v ≤ εon) := by
  have key : 0 ≤ v → v < c₀ → tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v ≤ εon →
      tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
          (tipStrain (effectiveStrain ε₀ εon c₀ c₁) c₀ v)
        = E₀ / 2 * effectiveStrain ε₀ εon c₀ c₁ ^ 2 * (c₀ - v) / (c₀ + v) := by
    intro h0 _ htip
    have h := tipEnergyRelease_affine (ρ := ρ) (c := c₀) (v := v)
      (ε₀ := effectiveStrain ε₀ εon c₀ c₁) (E := E₀) (s₀ := 0) (w₀ := 0)
      (W := biharmonicEnergy E₀ E₁ εon) (σ := biharmonicForce E₀ E₁ εon)
      (by linarith) hE₀ (by rw [biharmonicForce_of_le htip]; ring)
      (by rw [biharmonicEnergy_of_le htip]; ring)
    rw [h, sub_zero]
  constructor
  · rintro ⟨h0, h1, ht, h⟩
    rw [key h0 h1 ht] at h
    obtain ⟨ha, hb⟩ := (speed_eq_iff hc hG hΓ).mp ⟨h0, h1, h⟩
    exact ⟨ha, hb, ht⟩
  · rintro ⟨ha, hb, ht⟩
    obtain ⟨h0, h1, h⟩ := (speed_eq_iff hc hG hΓ).mpr ⟨ha, hb⟩
    exact ⟨h0, h1, ht, by rw [key h0 h1 ht]; exact h⟩

end LatticeFracture

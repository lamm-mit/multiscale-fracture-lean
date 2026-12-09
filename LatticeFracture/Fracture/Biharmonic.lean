/-
# Dynamic fracture of the biharmonic (bilinear hyperelastic) bar

Material: the Cauchy–Born continuum of the biharmonic chain, with modulus `E₀` below the
onset strain `εₒₙ` and tangent modulus `E₁` above it (`biharmonicForce E₀ E₁ εₒₙ` is the
stress, `biharmonicEnergy E₀ E₁ εₒₙ` the strain energy density).  Wave speeds:
`E₀ = ρ c₀²` at small strain, `E₁ = ρ c₁²` at large strain.

Two regimes are treated completely.

**Large-strain regime** (`2 εₒₙ ≤ ε₀`): the far state and the tip state both lie on the
stiff (or soft) upper branch, so the unloading wave travels with `c₁`.
* `biharmonic_energyBalance`, `biharmonic_tipEnergyRelease`:
  `G(v) = (E₁ ε₀²/2)(c₁ - v)/(c₁ + v) - (E₁ - E₀) εₒₙ²/2`.
* `biharmonic_crack_speed`: `v = c₁ (H - Γ')/(H + Γ')`, with `H = E₁ ε₀²/2` and
  `Γ' = Γ + (E₁ - E₀) εₒₙ²/2`; the limiting speed is the *local* wave speed `c₁`.
* `biharmonic_supersonic_iff`, `exists_supersonic`: in the stiffening case (`c₀ < c₁`)
  the crack runs faster than the small-strain wave speed `c₀` as soon as
  `Γ' (c₁ + c₀) < H (c₁ - c₀)`, and such loads exist.

**Small-strain regime** (`0 ≤ ε₀ ≤ εₒₙ`): all states lie on the lower branch and the
harmonic result holds with `E₀`, `c₀` (`biharmonic_crack_speed_small`).

The intermediate regime, in which the unloading wave crosses the onset strain and splits
into two fronts, is not treated in this file.
-/
import LatticeFracture.Fracture.Hellan
import LatticeFracture.Atomistic.Potential

namespace LatticeFracture

variable {E₀ E₁ εon ρ c₀ c₁ v ε₀ Γ : ℝ}

/-- For a subsonic tip the tip strain is at least half the far-field strain. -/
theorem half_le_tipStrain {c : ℝ} (hε : 0 ≤ ε₀) (hv : 0 ≤ v) (hvc : v < c) :
    ε₀ / 2 ≤ tipStrain ε₀ c v := by
  have hcv : 0 < c + v := by linarith
  unfold tipStrain
  rw [le_div_iff₀ hcv]
  nlinarith [mul_nonneg hε (sub_nonneg.mpr hvc.le)]

/-- The tip strain never exceeds the far-field strain. -/
theorem tipStrain_le {c : ℝ} (hε : 0 ≤ ε₀) (hc : 0 < c) (hv : 0 ≤ v) :
    tipStrain ε₀ c v ≤ ε₀ := by
  have hcv : 0 < c + v := by linarith
  unfold tipStrain
  rw [div_le_iff₀ hcv]
  nlinarith [mul_nonneg hε hv]

theorem tipStrain_nonneg {c : ℝ} (hε : 0 ≤ ε₀) (hc : 0 < c) (hv : 0 ≤ v) :
    0 ≤ tipStrain ε₀ c v := by
  unfold tipStrain
  exact div_nonneg (mul_nonneg hε hc.le) (by linarith)

/-! ### Large-strain regime -/

/-- Energy balance of Hellan's solution on the upper branch of the bilinear bar. -/
theorem biharmonic_energyBalance (hcv : c₁ + v ≠ 0) (hE : E₁ = ρ * c₁ ^ 2)
    (hfar : εon ≤ ε₀) (htip : εon ≤ tipStrain ε₀ c₁ v) (L t : ℝ) :
    HasDerivAt (fun s => windowEnergy ρ (biharmonicEnergy E₀ E₁ εon) ε₀ c₁ v L s)
      (-(tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
        (tipStrain ε₀ c₁ v) * v)) t := by
  refine windowEnergy_hasDerivAt hcv ?_ ?_ L t
  · rw [biharmonicForce_of_ge hfar, biharmonicForce_of_ge htip, hE]; ring
  · rw [biharmonicEnergy_of_ge hfar, biharmonicEnergy_of_ge htip, biharmonicForce_of_ge hfar,
      biharmonicForce_of_ge htip]
    ring

/-- Dynamic energy release rate on the upper branch:
`G(v) = (E₁ ε₀²/2)(c₁ - v)/(c₁ + v) - (E₁ - E₀) εₒₙ²/2`. -/
theorem biharmonic_tipEnergyRelease (hcv : c₁ + v ≠ 0) (hE : E₁ = ρ * c₁ ^ 2)
    (htip : εon ≤ tipStrain ε₀ c₁ v) :
    tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
        (tipStrain ε₀ c₁ v)
      = E₁ / 2 * ε₀ ^ 2 * (c₁ - v) / (c₁ + v) - (E₁ - E₀) / 2 * εon ^ 2 := by
  refine tipEnergyRelease_affine (s₀ := (E₁ - E₀) * εon) hcv hE ?_ ?_
  · rw [biharmonicForce_of_ge htip]
  · rw [biharmonicEnergy_of_ge htip]

/-- **Crack initiation and crack speed, large-strain regime.**  With `H = E₁ ε₀²/2` and the
effective fracture energy `Γ' = Γ + (E₁ - E₀) εₒₙ²/2`, a steady speed `0 ≤ v < c₁` with
`G(v) = Γ` exists iff `Γ' ≤ H`, and then `v = c₁ (H - Γ')/(H + Γ')`. -/
theorem biharmonic_crack_speed (hc : 0 < c₁) (hE : E₁ = ρ * c₁ ^ 2) (hon : 0 ≤ εon)
    (hload : 2 * εon ≤ ε₀) (hH : 0 < E₁ / 2 * ε₀ ^ 2)
    (hΓ : 0 < Γ + (E₁ - E₀) / 2 * εon ^ 2) :
    (0 ≤ v ∧ v < c₁ ∧
        tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
          (tipStrain ε₀ c₁ v) = Γ)
      ↔ (Γ + (E₁ - E₀) / 2 * εon ^ 2 ≤ E₁ / 2 * ε₀ ^ 2 ∧
          v = c₁ * (E₁ / 2 * ε₀ ^ 2 - (Γ + (E₁ - E₀) / 2 * εon ^ 2))
            / (E₁ / 2 * ε₀ ^ 2 + (Γ + (E₁ - E₀) / 2 * εon ^ 2))) := by
  have hε : 0 ≤ ε₀ := by linarith
  have key : ∀ w : ℝ, 0 ≤ w → w < c₁ →
      tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) w
          (tipStrain ε₀ c₁ w)
        = E₁ / 2 * ε₀ ^ 2 * (c₁ - w) / (c₁ + w) - (E₁ - E₀) / 2 * εon ^ 2 := by
    intro w hw0 hw1
    have htip : εon ≤ tipStrain ε₀ c₁ w := by
      have := half_le_tipStrain hε hw0 hw1
      linarith
    exact biharmonic_tipEnergyRelease (by linarith) hE htip
  rw [← speed_eq_iff hc hH hΓ]
  constructor
  · rintro ⟨h0, h1, h⟩
    rw [key v h0 h1] at h
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h⟩
    rw [key v h0 h1]
    exact ⟨h0, h1, by linarith⟩

/-- **Supersonic criterion.**  The large-strain crack speed exceeds the small-strain wave
speed `c₀` iff `Γ' (c₁ + c₀) < H (c₁ - c₀)`. -/
theorem biharmonic_supersonic_iff {H Γ' : ℝ} (hH : 0 < H) (hΓ : 0 < Γ') :
    c₀ < c₁ * (H - Γ') / (H + Γ') ↔ Γ' * (c₁ + c₀) < H * (c₁ - c₀) := by
  have hs : 0 < H + Γ' := by linarith
  rw [lt_div_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- The crack never exceeds the local (large-strain) wave speed `c₁`. -/
theorem biharmonic_speed_lt {H Γ' : ℝ} (hc : 0 < c₁) (hH : 0 < H) (hΓ : 0 < Γ') :
    c₁ * (H - Γ') / (H + Γ') < c₁ := by
  have hs : 0 < H + Γ' := by linarith
  rw [div_lt_iff₀ hs]
  nlinarith [mul_pos hc hΓ]

/-- **Supersonic cracks exist in the stiffening chain.**  If `c₀ < c₁`, there is a load
`ε₀` in the large-strain regime for which the crack speed selected by `G = Γ` is larger
than the small-strain wave speed `c₀` (while staying below `c₁`).

Note: this is a statement about the criterion `G = Γ`.  When the criterion is derived from
the bond-snapping rule (`Fracture/CohesiveBiharmonic`), a crack faster than `c₀` drives a
shock ahead of its tip and the criterion becomes `G = Γ + D(v)` with `D(v) > 0`
(`exists_intersonic_crack`). -/
theorem exists_supersonic (hc₀ : 0 < c₀) (hcc : c₀ < c₁) (hE : E₁ = ρ * c₁ ^ 2)
    (hE₁ : 0 < E₁) (hon : 0 ≤ εon) (hΓ : 0 < Γ + (E₁ - E₀) / 2 * εon ^ 2) :
    ∃ ε₀ v : ℝ, 2 * εon ≤ ε₀ ∧ c₀ < v ∧ v < c₁ ∧
      tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
        (tipStrain ε₀ c₁ v) = Γ := by
  have hc₁ : 0 < c₁ := by linarith
  set Γ' := Γ + (E₁ - E₀) / 2 * εon ^ 2 with hΓ'
  set K := 2 * Γ' * (c₁ + c₀) / (E₁ * (c₁ - c₀)) with hK
  have hd : 0 < E₁ * (c₁ - c₀) := mul_pos hE₁ (by linarith)
  have hK0 : 0 ≤ K := div_nonneg (by positivity) hd.le
  have hKeq : E₁ / 2 * (c₁ - c₀) * K = Γ' * (c₁ + c₀) := by
    rw [hK]
    have h1 : c₁ - c₀ ≠ 0 := by linarith
    field_ring
  set e := 2 * εon + 1 + K with he
  have he1 : 1 ≤ e := by linarith
  have heK : K < e := by linarith
  have hH : 0 < E₁ / 2 * e ^ 2 := by positivity
  have hsup : Γ' * (c₁ + c₀) < E₁ / 2 * e ^ 2 * (c₁ - c₀) := by
    have h1 : K < e ^ 2 := by nlinarith
    have h2 : 0 < E₁ / 2 * (c₁ - c₀) := by
      have : 0 < c₁ - c₀ := by linarith
      positivity
    nlinarith [mul_lt_mul_of_pos_left h1 h2]
  have hv := (biharmonic_supersonic_iff (c₀ := c₀) (c₁ := c₁) hH hΓ).mpr hsup
  have hle : Γ' ≤ E₁ / 2 * e ^ 2 := by
    by_contra hcon
    have hcon' : E₁ / 2 * e ^ 2 < Γ' := not_le.mp hcon
    nlinarith [mul_pos hΓ hc₀, mul_pos hH hc₀, mul_pos (sub_pos.mpr hcon') hc₁]
  have hsol := (biharmonic_crack_speed (E₀ := E₀) (ρ := ρ) (v := c₁ * (E₁ / 2 * e ^ 2 - Γ')
    / (E₁ / 2 * e ^ 2 + Γ')) hc₁ hE hon (by linarith) hH hΓ).mpr ⟨hle, rfl⟩
  exact ⟨e, _, by linarith, hv, hsol.2.1, hsol.2.2⟩

/-! ### Small-strain regime -/

/-- **Crack initiation and crack speed, small-strain regime** (`0 ≤ ε₀ ≤ εₒₙ`): the
harmonic result with the small-strain modulus `E₀` and wave speed `c₀`. -/
theorem biharmonic_crack_speed_small (hc : 0 < c₀) (hE : E₀ = ρ * c₀ ^ 2) (hε : 0 ≤ ε₀)
    (hload : ε₀ ≤ εon) (hG : 0 < E₀ / 2 * ε₀ ^ 2) (hΓ : 0 < Γ) :
    (0 ≤ v ∧ v < c₀ ∧
        tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
          (tipStrain ε₀ c₀ v) = Γ)
      ↔ (Γ ≤ E₀ / 2 * ε₀ ^ 2 ∧ v = c₀ * (E₀ / 2 * ε₀ ^ 2 - Γ) / (E₀ / 2 * ε₀ ^ 2 + Γ)) := by
  have key : ∀ w : ℝ, 0 ≤ w → w < c₀ →
      tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) w
          (tipStrain ε₀ c₀ w)
        = E₀ / 2 * ε₀ ^ 2 * (c₀ - w) / (c₀ + w) := by
    intro w hw0 hw1
    have htip : tipStrain ε₀ c₀ w ≤ εon := (tipStrain_le hε hc hw0).trans hload
    have h := tipEnergyRelease_affine (ρ := ρ) (c := c₀) (v := w) (ε₀ := ε₀) (E := E₀)
      (s₀ := 0) (w₀ := 0) (W := biharmonicEnergy E₀ E₁ εon) (σ := biharmonicForce E₀ E₁ εon)
      (by linarith) hE (by rw [biharmonicForce_of_le htip]; ring)
      (by rw [biharmonicEnergy_of_le htip]; ring)
    rw [h, sub_zero]
  rw [← speed_eq_iff hc hG hΓ]
  constructor
  · rintro ⟨h0, h1, h⟩
    rw [key v h0 h1] at h
    exact ⟨h0, h1, h⟩
  · rintro ⟨h0, h1, h⟩
    rw [key v h0 h1]
    exact ⟨h0, h1, h⟩

end LatticeFracture

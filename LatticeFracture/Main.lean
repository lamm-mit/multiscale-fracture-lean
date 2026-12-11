/-
# From the interatomic potential to crack initiation and crack speed (1D)

Headline theorems, stated purely in terms of the atomistic parameters

* `k` (or `k₀`, `k₁`, `dₒₙ`): spring constant(s) of the pair potential,
* `m`: atomic mass, `a`: lattice spacing,
* `γ`: energy of one substrate bond,
* `F`: force in the chain (or `ε₀`, the strain of the loaded free segment).

No statement in this file has a hypothesis other than positivity of these parameters and
the loading regime; the continuum quantities appearing in them (`stress`,
`strainEnergyDensity`, `massDensity`, `fractureEnergy`, `latticeSoundSpeed`) are *defined*
from the lattice and their properties are proved in the other files.
-/
import LatticeFracture.Atomistic.CauchyBorn
import LatticeFracture.Fracture.Harmonic
import LatticeFracture.Fracture.Biharmonic
import LatticeFracture.Fracture.CohesiveKink
import LatticeFracture.WienerHopf.Resistance
import LatticeFracture.WienerHopf.Existence
import LatticeFracture.Period.Supersonic
import LatticeFracture.Range.P0.Point
import LatticeFracture.Range.Interval
import LatticeFracture.Analytic.Range974

namespace LatticeFracture

/-- **Harmonic chain: crack initiation and crack speed.**

Chain with spring constant `k`, mass `m`, spacing `a`, substrate bond energy `γ`, loaded so
that the free segment carries the force `F` (static strain `ε₀ = F/(k a)`).  A steady crack
speed `0 ≤ v < c` (with `c = a √(k/m)` the lattice sound speed) satisfying the energy
criterion at the tip exists iff `γ ≤ F²/(2k)` (the discrete Griffith criterion, cf.
`griffith_harmonic`), and it is then uniquely

  `v = a √(k/m) · (F² - 2kγ) / (F² + 2kγ)`. -/
theorem harmonic_chain_crack_speed {k m a γ F : ℝ} (hk : 0 < k) (hm : 0 < m) (ha : 0 < a)
    (hγ : 0 < γ) (hF : F ≠ 0) (v : ℝ) :
    (0 ≤ v ∧ v < latticeSoundSpeed k m a ∧
        tipEnergyRelease (massDensity m a) (strainEnergyDensity (harmonic k) a)
          (stress (harmonic k) a) v (tipStrain (F / (k * a)) (latticeSoundSpeed k m a) v)
          = fractureEnergy γ a)
      ↔ (γ ≤ F ^ 2 / (2 * k) ∧
          v = a * √(k / m) * (F ^ 2 - 2 * k * γ) / (F ^ 2 + 2 * k * γ)) := by
  have hW : strainEnergyDensity (harmonic k) a = fun ε => youngsModulus k a / 2 * ε ^ 2 :=
    funext (harmonic_strainEnergyDensity k ha.ne')
  have hσ : stress (harmonic k) a = fun ε => youngsModulus k a * ε :=
    funext (harmonic_stress k a)
  have hE : youngsModulus k a = massDensity m a * latticeSoundSpeed k m a ^ 2 :=
    youngsModulus_eq ha hk.le hm
  have hc : 0 < latticeSoundSpeed k m a := mul_pos ha (Real.sqrt_pos.mpr (div_pos hk hm))
  have hF2 : 0 < F ^ 2 := by positivity
  have e1 : youngsModulus k a / 2 * (F / (k * a)) ^ 2 = F ^ 2 / (2 * k) / a := by
    unfold youngsModulus
    field_ring
  have hG : 0 < youngsModulus k a / 2 * (F / (k * a)) ^ 2 := by
    rw [e1]; positivity
  rw [hW, hσ]
  unfold fractureEnergy
  rw [harmonic_crack_speed hc hE hG (div_pos hγ ha), e1]
  have hpos : 0 < F ^ 2 + 2 * k * γ := by positivity
  have hD : 0 < F ^ 2 / (2 * k) / a + γ / a := by positivity
  have e2 : latticeSoundSpeed k m a * (F ^ 2 / (2 * k) / a - γ / a)
        / (F ^ 2 / (2 * k) / a + γ / a)
      = a * √(k / m) * (F ^ 2 - 2 * k * γ) / (F ^ 2 + 2 * k * γ) := by
    unfold latticeSoundSpeed
    rw [div_eq_div_iff hD.ne' hpos.ne']
    field_ring
  rw [e2, div_le_div_iff_of_pos_right ha]

/-- The crack in the harmonic chain is always slower than sound. -/
theorem harmonic_chain_subsonic {k m a γ F : ℝ} (hk : 0 < k) (hm : 0 < m) (ha : 0 < a)
    (hγ : 0 < γ) (hF : F ≠ 0) :
    a * √(k / m) * (F ^ 2 - 2 * k * γ) / (F ^ 2 + 2 * k * γ) < a * √(k / m) := by
  have hc : 0 < a * √(k / m) := mul_pos ha (Real.sqrt_pos.mpr (div_pos hk hm))
  have hpos : 0 < F ^ 2 + 2 * k * γ := by positivity
  rw [div_lt_iff₀ hpos]
  nlinarith [mul_pos hc (mul_pos hk hγ)]

/-- **Biharmonic chain, large-strain regime: crack initiation and crack speed.**

Chain with spring constants `k₀` (stretch below `dₒₙ`) and `k₁` (above), loaded to a strain
`ε₀ ≥ 2 dₒₙ / a`.  With `H = k₁ a ε₀² / 2` and `Γ' = γ/a + (k₁ - k₀) dₒₙ² / (2a)`, a steady
crack speed below the large-strain sound speed `c₁ = a √(k₁/m)` exists iff `Γ' ≤ H`, and
then `v = c₁ (H - Γ') / (H + Γ')`. -/
theorem biharmonic_chain_crack_speed {k₀ k₁ don m a γ ε₀ : ℝ} (hk₁ : 0 < k₁) (hm : 0 < m)
    (ha : 0 < a) (hdon : 0 ≤ don) (hload : 2 * (don / a) ≤ ε₀) (hε : 0 < ε₀)
    (hΓ : 0 < γ / a + (k₁ * a - k₀ * a) / 2 * (don / a) ^ 2) (v : ℝ) :
    (0 ≤ v ∧ v < latticeSoundSpeed k₁ m a ∧
        tipEnergyRelease (massDensity m a) (strainEnergyDensity (biharmonic k₀ k₁ don hdon) a)
          (stress (biharmonic k₀ k₁ don hdon) a) v (tipStrain ε₀ (latticeSoundSpeed k₁ m a) v)
          = fractureEnergy γ a)
      ↔ (γ / a + (k₁ * a - k₀ * a) / 2 * (don / a) ^ 2 ≤ k₁ * a / 2 * ε₀ ^ 2 ∧
          v = latticeSoundSpeed k₁ m a
            * (k₁ * a / 2 * ε₀ ^ 2 - (γ / a + (k₁ * a - k₀ * a) / 2 * (don / a) ^ 2))
            / (k₁ * a / 2 * ε₀ ^ 2 + (γ / a + (k₁ * a - k₀ * a) / 2 * (don / a) ^ 2))) := by
  have hW : strainEnergyDensity (biharmonic k₀ k₁ don hdon) a
      = biharmonicEnergy (k₀ * a) (k₁ * a) (don / a) :=
    funext (biharmonic_strainEnergyDensity hdon ha)
  have hσ : stress (biharmonic k₀ k₁ don hdon) a
      = biharmonicForce (k₀ * a) (k₁ * a) (don / a) :=
    funext (biharmonic_stress hdon ha)
  have hE : k₁ * a = massDensity m a * latticeSoundSpeed k₁ m a ^ 2 :=
    youngsModulus_eq ha hk₁.le hm
  have hc : 0 < latticeSoundSpeed k₁ m a := mul_pos ha (Real.sqrt_pos.mpr (div_pos hk₁ hm))
  have hH : 0 < k₁ * a / 2 * ε₀ ^ 2 := by positivity
  rw [hW, hσ]
  unfold fractureEnergy
  exact biharmonic_crack_speed hc hE (div_nonneg hdon ha.le) hload hH hΓ

/-- **Supersonic cracks in the stiffening biharmonic chain.**  If `k₀ < k₁`, there is a
load for which the crack speed selected by the energy criterion exceeds the small-strain
sound speed `a √(k₀/m)` of the chain (it always stays below `a √(k₁/m)`).  For the
criterion that follows from the bond-snapping rule in this speed range see
`biharmonic_chain_intersonic`. -/
theorem biharmonic_chain_supersonic {k₀ k₁ don m a γ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ < k₁)
    (hm : 0 < m) (ha : 0 < a) (hdon : 0 ≤ don) (hγ : 0 < γ) :
    ∃ ε₀ v : ℝ, 2 * (don / a) ≤ ε₀ ∧
      latticeSoundSpeed k₀ m a < v ∧ v < latticeSoundSpeed k₁ m a ∧
      tipEnergyRelease (massDensity m a) (strainEnergyDensity (biharmonic k₀ k₁ don hdon) a)
          (stress (biharmonic k₀ k₁ don hdon) a) v (tipStrain ε₀ (latticeSoundSpeed k₁ m a) v)
        = fractureEnergy γ a := by
  have hk₁ : 0 < k₁ := by linarith
  have hW : strainEnergyDensity (biharmonic k₀ k₁ don hdon) a
      = biharmonicEnergy (k₀ * a) (k₁ * a) (don / a) :=
    funext (biharmonic_strainEnergyDensity hdon ha)
  have hσ : stress (biharmonic k₀ k₁ don hdon) a
      = biharmonicForce (k₀ * a) (k₁ * a) (don / a) :=
    funext (biharmonic_stress hdon ha)
  have hE : k₁ * a = massDensity m a * latticeSoundSpeed k₁ m a ^ 2 :=
    youngsModulus_eq ha hk₁.le hm
  have hc₀ : 0 < latticeSoundSpeed k₀ m a := mul_pos ha (Real.sqrt_pos.mpr (div_pos hk₀ hm))
  have hcc : latticeSoundSpeed k₀ m a < latticeSoundSpeed k₁ m a := by
    unfold latticeSoundSpeed
    have h : k₀ / m < k₁ / m := div_lt_div_of_pos_right hk hm
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (div_pos hk₀ hm).le h) ha
  have hΓ : 0 < γ / a + (k₁ * a - k₀ * a) / 2 * (don / a) ^ 2 := by
    have h1 : 0 < γ / a := div_pos hγ ha
    have h2 : 0 ≤ (k₁ * a - k₀ * a) / 2 * (don / a) ^ 2 := by
      have : 0 ≤ k₁ * a - k₀ * a := by nlinarith
      positivity
    linarith
  rw [hW, hσ]
  unfold fractureEnergy
  exact exists_supersonic hc₀ hcc hE (mul_pos hk₁ ha) (div_nonneg hdon ha.le) hΓ

/-- **Harmonic chain: crack speed from the bond-snapping rule alone.**

Chain with spring constant `k`, mass `m`, spacing `a`; substrate bonds are springs of
stiffness `k_p` that snap at the stretch `r`; the free segment carries the force `F > 0`.
No energy criterion is assumed.  The far field requires the tip strain
`ε₀ c/(c+v)`; the bonded part (Cauchy–Born continuum on the foundation `k_p/a`) with its
tip bond at the snapping stretch requires the tip strain `r √((k_p/a)/(k a - (m/a) v²))`.
Both hold for a speed `0 ≤ v < c` iff `k_p r²/2 ≤ F²/(2k)` (Griffith, with the bond
energy `γ = k_p r²/2`) and

  `v = a √(k/m) · (F² - k k_p r²) / (F² + k k_p r²)`.

So the fracture resistance is `R(v) = k_p r²/(2a)` at every speed. -/
theorem harmonic_chain_crack_speed_from_snapping {k m a kp r F : ℝ} (hk : 0 < k) (hm : 0 < m)
    (ha : 0 < a) (hkp : 0 < kp) (hr : 0 < r) (hF : 0 < F) (v : ℝ) :
    (0 ≤ v ∧ v < latticeSoundSpeed k m a ∧
        tipStrain (F / (k * a)) (latticeSoundSpeed k m a) v
          = zoneDecay (youngsModulus k a) (massDensity m a) (kp / a) v * r)
      ↔ (kp * r ^ 2 / 2 ≤ F ^ 2 / (2 * k) ∧
          v = a * √(k / m) * (F ^ 2 - k * kp * r ^ 2) / (F ^ 2 + k * kp * r ^ 2)) := by
  have hE : youngsModulus k a = massDensity m a * latticeSoundSpeed k m a ^ 2 :=
    youngsModulus_eq ha hk.le hm
  have hc : 0 < latticeSoundSpeed k m a := mul_pos ha (Real.sqrt_pos.mpr (div_pos hk hm))
  have hρ : 0 < massDensity m a := div_pos hm ha
  have hε : 0 < F / (k * a) := by positivity
  rw [snapping_crack_speed hρ hc hE (div_pos hkp ha) hr hε]
  have e1 : youngsModulus k a / 2 * (F / (k * a)) ^ 2 = F ^ 2 / (2 * k) / a := by
    unfold youngsModulus
    field_ring
  have e0 : kp / a / 2 * r ^ 2 = kp * r ^ 2 / 2 / a := by ring
  rw [e1, e0]
  have hpos : 0 < F ^ 2 + k * kp * r ^ 2 := by positivity
  have hD : 0 < F ^ 2 / (2 * k) / a + kp * r ^ 2 / 2 / a := by positivity
  have e2 : latticeSoundSpeed k m a * (F ^ 2 / (2 * k) / a - kp * r ^ 2 / 2 / a)
        / (F ^ 2 / (2 * k) / a + kp * r ^ 2 / 2 / a)
      = a * √(k / m) * (F ^ 2 - k * kp * r ^ 2) / (F ^ 2 + k * kp * r ^ 2) := by
    unfold latticeSoundSpeed
    rw [div_eq_div_iff hD.ne' hpos.ne']
    field_ring
  rw [e2, div_le_div_iff_of_pos_right ha]

/-- **Biharmonic chain: `R(v) = Γ` for every crack slower than both sound speeds.**

Chain with spring constants `k₀`, `k₁`, onset stretch `dₒₙ > 0`, substrate springs `k_p`
snapping at `r > 0`.  For every speed `v` below both sound speeds there is a steady
profile of the bonded part with its tip bond at the snapping stretch, and the energy
release rate at its tip strain equals the bond energy per unit length `k_p r²/(2a)`. -/
theorem biharmonic_chain_resistance {k₀ k₁ don m a kp r v : ℝ} (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (hm : 0 < m) (ha : 0 < a) (hdon : 0 < don) (hkp : 0 < kp) (hr : 0 < r) (hv : 0 ≤ v)
    (hv₀ : v < latticeSoundSpeed k₀ m a) (hv₁ : v < latticeSoundSpeed k₁ m a) :
    ∃ εt : ℝ, 0 < εt ∧
      tipEnergyRelease (massDensity m a) (strainEnergyDensity (biharmonic k₀ k₁ don hdon.le) a)
          (stress (biharmonic k₀ k₁ don hdon.le) a) v εt
        = fractureEnergy (kp * r ^ 2 / 2) a := by
  have hW : strainEnergyDensity (biharmonic k₀ k₁ don hdon.le) a
      = biharmonicEnergy (k₀ * a) (k₁ * a) (don / a) :=
    funext (biharmonic_strainEnergyDensity hdon.le ha)
  have hσ : stress (biharmonic k₀ k₁ don hdon.le) a
      = biharmonicForce (k₀ * a) (k₁ * a) (don / a) :=
    funext (biharmonic_stress hdon.le ha)
  have hρ : 0 < massDensity m a := div_pos hm ha
  have hsub : ∀ {k : ℝ}, 0 < k → v < latticeSoundSpeed k m a →
      massDensity m a * v ^ 2 < k * a := by
    intro k hk hvk
    have hE : k * a = massDensity m a * latticeSoundSpeed k m a ^ 2 :=
      youngsModulus_eq ha hk.le hm
    rw [hE]
    have : v ^ 2 < latticeSoundSpeed k m a ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left this hρ
  have h₀ := hsub hk₀ hv₀
  have h₁ := hsub hk₁ hv₁
  have hκ : 0 < kp / a := div_pos hkp ha
  have hon : 0 < don / a := div_pos hdon ha
  have hμ₀ := zoneDecay_pos hκ (sub_pos.mpr h₀)
  have hΓ : fractureEnergy (kp * r ^ 2 / 2) a = kp / a / 2 * r ^ 2 := by
    unfold fractureEnergy; ring
  rw [hW, hσ, hΓ]
  rcases le_total (zoneDecay (k₀ * a) (massDensity m a) (kp / a) v * r) (don / a) with h | h
  · exact ⟨_, mul_pos hμ₀ hr, biharmonic_snapping_energy_lower hκ (sub_pos.mpr h₀) hr.le h⟩
  · obtain ⟨ℓ, _, _, hge, hG⟩ := exists_kink_snapping hκ h₀ h₁ hon h
    exact ⟨_, hon.trans_le hge, hG⟩

/-- **Stiffening biharmonic chain, crack between the two sound speeds: `R(v) > Γ`.**

For `k₀ < k₁` and every speed between the small-strain and the large-strain sound speed
there is a load for which the far field and a bonded part with a shock front ahead of the
tip fit together with the tip bond at its snapping stretch.  The energy release rate at
the tip then exceeds the bond energy `k_p r²/(2a)` by the shock dissipation `D > 0`. -/
theorem biharmonic_chain_intersonic {k₀ k₁ don m a kp r v : ℝ} (hk₀ : 0 < k₀) (hk : k₀ < k₁)
    (hm : 0 < m) (ha : 0 < a) (hdon : 0 < don) (hkp : 0 < kp) (hr : 0 < r)
    (hv₀ : latticeSoundSpeed k₀ m a < v) (hv₁ : v < latticeSoundSpeed k₁ m a) :
    ∃ ε₀ D : ℝ, don / a ≤ ε₀ ∧ 0 < D ∧
      tipEnergyRelease (massDensity m a) (strainEnergyDensity (biharmonic k₀ k₁ don hdon.le) a)
          (stress (biharmonic k₀ k₁ don hdon.le) a) v
          (tipStrain ε₀ (latticeSoundSpeed k₁ m a) v)
        = fractureEnergy (kp * r ^ 2 / 2) a + D := by
  have hk₁ : 0 < k₁ := hk₀.trans hk
  have hW : strainEnergyDensity (biharmonic k₀ k₁ don hdon.le) a
      = biharmonicEnergy (k₀ * a) (k₁ * a) (don / a) :=
    funext (biharmonic_strainEnergyDensity hdon.le ha)
  have hσ : stress (biharmonic k₀ k₁ don hdon.le) a
      = biharmonicForce (k₀ * a) (k₁ * a) (don / a) :=
    funext (biharmonic_stress hdon.le ha)
  have hc₀ : 0 < latticeSoundSpeed k₀ m a := mul_pos ha (Real.sqrt_pos.mpr (div_pos hk₀ hm))
  have hc₁ : 0 < latticeSoundSpeed k₁ m a := mul_pos ha (Real.sqrt_pos.mpr (div_pos hk₁ hm))
  obtain ⟨ε₀, ℓ, hfar, _, _, _, _, hG, hD⟩ := exists_intersonic_crack (r := r) hc₁
    (youngsModulus_eq ha hk₀.le hm) (youngsModulus_eq ha hk₁.le hm) (div_pos hm ha) hc₀ hv₀ hv₁
    (div_pos hkp ha) (div_pos hdon ha) hr
  unfold youngsModulus at hG hD
  refine ⟨ε₀, _, hfar, hD, ?_⟩
  rw [hW, hσ, hG]
  unfold fractureEnergy
  ring

/-- **Discrete lattice: exact fracture resistance `R(v)`** (Wiener–Hopf).  For any steady
crack `u_n(t) = U(n - w t)` of the Newtonian chain with substrate springs `k_p` snapping at
stretch `r`, which decays exponentially ahead of the tip and approaches exponentially the
wake `ε η + c₀ + A cos(ξ₁ η + φ)` behind it (`ξ₁ ≠ 0` a wavenumber of the free chain whose
phase velocity is the crack speed), and any real wavenumber `ζ₁` of the bonded chain with
the same phase velocity:

  energy released per bond `(k - m w²) ε²/2`  =  bond energy `k_p r²/2`  ×  `(ζ₁/ξ₁)²`,

and the energy radiated per bond is `(k_p r²/2)((ζ₁/ξ₁)² - 1)`. -/
theorem lattice_crack_resistance {k m kp w r ε c₀ A ξ₁ φ C δ ζ₁ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hkp : kp ≠ 0)
    (hζ : kp + 2 * k * (1 - Real.cos ζ₁) = m * w ^ 2 * ζ₁ ^ 2) :
    (k - m * w ^ 2) / 2 * ε ^ 2 = kp / 2 * r ^ 2 * (ζ₁ / ξ₁) ^ 2 ∧
      k * A ^ 2 / 2 * (2 * (1 - Real.cos ξ₁) - ξ₁ * Real.sin ξ₁)
        = kp / 2 * r ^ 2 * ((ζ₁ / ξ₁) ^ 2 - 1) :=
  ⟨h.resistance_ratio hkp (by linarith), h.radiated_wave hkp (by linarith)⟩

/-- **Discrete lattice: the steady crack exists and its resistance is explicit.**  For the
Newtonian chain with bond stiffness `k`, mass `m`, substrate springs `k_p > 0` snapping at
stretch `r`, and any crack speed `w` (lattice spacings per unit time) between half the sound
speed and the sound speed, `k/4 ≤ m w² < k`:

* there is a steady crack `u_n(t) = U(n - w t)` solving Newton's equations with the
  substrate springs acting exactly ahead of the tip, decaying exponentially ahead of the tip,
  approaching exponentially the wake `ε η + c₀ + A cos(ξ₁ η + φ)` behind it, with tip
  stretch `r` (no hypothesis on the existence of such a solution is left);
* its energy release per bond `(k - m w²) ε²/2` equals `latticeResistance`, that is
  `k_p r²/2 · (ζ₁/ξ₁)²` with the two wavenumbers defined from the dispersion relations;
* this resistance is strictly larger than the bond energy `k_p r²/2` when `r ≠ 0`. -/
theorem lattice_crack_exists {k m kp w : ℝ} (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2)
    (hhi : m * w ^ 2 < k) (hkp : 0 < kp) (r : ℝ) :
    (∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 ∧
        (k - m * w ^ 2) / 2 * ε ^ 2 = latticeResistance k m kp w r) ∧
      (r ≠ 0 → kp / 2 * r ^ 2 < latticeResistance k m kp w r) :=
  ⟨steady_crack_exists_resistance hk hlo hhi hkp r, fun hr => latticeResistance_gt hk hlo hhi hkp hr⟩

/-- **The supersonic crack exists** (computer-assisted, no hypotheses).  The lattice with
bilinear softening bonds (stiffness `1` up to the stretch `1`, then `1/4`: softening by 75 %),
mass `1`, glued to a substrate ahead of the tip with stiffness `1/10`, has a steady crack
`u_n(t) = U(n - w t)` at the speed `w = 19/20`.  This is `1.9` times the sound speed `1/2` of
the stretched chain behind the tip (and below the sound speed `1` of the unstretched chain).
Newton's equations hold with the true bilinear bond law at every bond and every time:

* the bond stretch `U(η+1) - U(η)` is at most the onset stretch for `η > ηs` and at least the
  onset stretch for `η < ηs`, with a single crossing point `ηs ∈ (-2.2118928, -2.2118927)`;
* the displacement decays geometrically ahead of the tip;
* the glue bond of the tip atom breaks at the stretch `-U(0) = 0.5041007 ± 10⁻⁷` times the
  onset stretch (the speed is prescribed here and this breaking stretch is the result).

The parameters are those of the supersonic case of Sect. 6.4 of Buehler, *Atomistic Modeling
of Materials Failure* (2008).  All numerical work is integer arithmetic checked by the Lean
kernel; see `LatticeFracture/Period`. -/
theorem supersonic_crack_exists :
    ∃ (U U1 U2 : ℝ → ℝ) (ηs : ℝ),
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (19 / 20) U U1 U2
      ∧ -22118928 / 10 ^ 7 < ηs ∧ ηs < -22118927 / 10 ^ 7
      ∧ (∀ η, ηs < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < ηs → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ -5041008 / 10 ^ 7 < U 0 ∧ U 0 < -5041006 / 10 ^ 7 :=
  Period.supersonic_crack_exists

/-- **The supersonic crack at the speed where the glue breaks at `0.65 d_on`.**  Same lattice
(bond stiffness `1` up to the stretch `d_on = 1`, then `1/4`; glue stiffness `1/10`).  There
is a steady crack at the speed `9341185/10^7`, which is `1.868237` times the sound speed of the
soft chain behind the tip.  The bonds are stiff ahead of the point `ηs ≈ -1.87302577` and soft
behind it, the displacement decays geometrically ahead of the tip, and the glue bond of the
tip atom breaks at the stretch `-U(0)` with `0.6500001 < -U(0) < 0.6500002`.  This is the
supersonic point `r / d_on = 0.65`, Mach 1.867 of Fig. 6.20 of the book.  No hypotheses;
proof in `LatticeFracture/Range` (theory for a general period) and `Range/P0` (certificates). -/
theorem supersonic_crack_exists_r065 :
    ∃ (U U1 U2 : ℝ → ℝ) (ηs : ℝ),
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (9341185 / 10 ^ 7)
        U U1 U2
      ∧ -18730258 / 10 ^ 7 < ηs ∧ ηs < -18730257 / 10 ^ 7
      ∧ (∀ η, ηs < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < ηs → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ -6500002 / 10 ^ 7 < U 0 ∧ U 0 < -6500001 / 10 ^ 7 :=
  Range.P0.supersonic_crack_exists_r065

/-- **A steady supersonic crack exists at every speed of an interval around the
`r/d_on = 0.65` point.**  For every speed `w` from `0.934066` to `0.934150` (Mach `1.86813` to
`1.86830` with respect to the sound speed `1/2` of the stretched chain), the lattice with the
softening bilinear bonds (stiffness `1` up to the stretch `1`, then `1/4`), glued to a
substrate ahead of the tip with stiffness `1/10`, has a steady crack that runs at the speed
`w`.  The bonds are stiff ahead of a point `ηs` with `-1.8736 < ηs < -1.8721` and soft behind
it, the displacement decays geometrically ahead of the tip, and the glue bond of the tip atom
breaks at a stretch `-U(0)` between `0.64971` and `0.65048`.  No hypotheses; proof in
`LatticeFracture/Range` (theory), twelve adjacent boxes of periods `Range/Bm4` … `Range/Bp7`
(certificates) and `Range/Interval` (union). -/
theorem supersonic_crack_exists_interval (w : ℝ) (h1 : 934066 / 10 ^ 6 ≤ w)
    (h2 : w ≤ 934150 / 10 ^ 6) :
    ∃ (U U1 U2 : ℝ → ℝ) (ηs : ℝ),
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) w U U1 U2
      ∧ -18736 / 10 ^ 4 < ηs ∧ ηs < -18721 / 10 ^ 4
      ∧ (∀ η, ηs < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < ηs → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ -65048 / 10 ^ 5 < U 0 ∧ U 0 < -64971 / 10 ^ 5 :=
  Range.supersonic_crack_exists_interval w h1 h2

/-- **A steady supersonic crack at every speed of a whole speed piece, fully analytic.**
For every spring stiffness `k > 0`, every breaking stretch `d > 0`, and every mass `m` and
speed `w` with `0.94965025 k ≤ m w² ≤ 0.95160025 k` (speed between `0.9745` and `0.9755` of
the sound speed of the stiff branch, about `1.95` times the sound speed of the soft branch),
the bilinear chain with soft stiffness `k/4` beyond `d` and pinning springs `k/10` ahead of the
tip has a steady crack with the bond sign pattern and admissible glue (`U 0 < 0`,
`|U η| < -U 0` for `η > 0`).  No hypotheses and no certificates: the proof is analytic
(`LatticeFracture/Analytic`, assembly in `Analytic/Crack9750`). -/
theorem supersonic_crack_exists_speed_piece {m w k d : ℝ} (hk : 0 < k)
    (hlo : (3798601 / 4000000 : ℝ) * k ≤ m * w ^ 2)
    (hhi : m * w ^ 2 ≤ (3806401 / 4000000 : ℝ) * k) (hd : 0 < d) :
    ∃ U U1 U2 : ℝ → ℝ, ∃ ηs : ℝ,
      SteadyNonlinearCrack (biharmonic k (1 / 4 * k) d hd.le) m (1 / 10 * k) w U U1 U2 ∧ ηs ≤ -2 ∧
      (∀ η, ηs ≤ η → U (η + 1) - U η ≤ d) ∧ (∀ η, η < ηs → d ≤ U (η + 1) - U η) ∧
      U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0 :=
  P9750.crack hk hlo hhi hd

/-- **A steady supersonic crack at every speed of an interval, fully analytic.**
For every spring stiffness `k > 0`, every breaking stretch `d > 0`, and every mass `m` and
speed `w` with `0.9745² k ≤ m w² ≤ 0.9775² k` (speed between `0.9745` and `0.9775` of the
sound speed of the stiff branch, Mach 1.949 to 1.955 with respect to the soft branch), the
bilinear chain with soft stiffness `k/4` beyond `d` and pinning springs `k/10` ahead of the tip
has a steady crack with crossing position `ηs ≤ -2`: every bond at or ahead of `ηs` is stretched
at most `d`, every bond behind it at least `d` (so the solution is not trivial).  The glue is
admissible: the tip glue spring is stretched (`U 0 < 0`) and every glue spring ahead of the tip
is stretched strictly less than it (`|U η| < -U 0` for `η > 0`, `SupKData.glue_admissible`).
No hypotheses and no certificates: three analytic speed pieces
(`Analytic/Crack9750`, `Crack9760`, `Crack9770`), union in `Analytic/Range974`. -/
theorem supersonic_crack_exists_speed_range {m w k d : ℝ} (hk : 0 < k)
    (hlo : (3798601 / 4000000 : ℝ) * k ≤ m * w ^ 2)
    (hhi : m * w ^ 2 ≤ (152881 / 160000 : ℝ) * k) (hd : 0 < d) :
    ∃ U U1 U2 : ℝ → ℝ, ∃ ηs : ℝ,
      SteadyNonlinearCrack (biharmonic k (1 / 4 * k) d hd.le) m (1 / 10 * k) w U U1 U2 ∧ ηs ≤ -2 ∧
      (∀ η, ηs ≤ η → U (η + 1) - U η ≤ d) ∧ (∀ η, η < ηs → d ≤ U (η + 1) - U η) ∧
      U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0 :=
  supersonic_crack_range_Range974 hk hlo hhi hd

/-- **The breaking stretch varies across the interval.**  At the slow end `0.934066` there is
a steady crack whose tip glue bond breaks at a stretch above `0.65040`, and at the fast end
`0.934150` one whose tip glue bond breaks at a stretch below `0.64979`. -/
theorem supersonic_breaking_stretch_ends :
    (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (934066 / 10 ^ 6)
        U U1 U2 ∧ U 0 < -65040 / 10 ^ 5)
    ∧ (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (934150 / 10 ^ 6)
        U U1 U2 ∧ -64979 / 10 ^ 5 < U 0) :=
  Range.supersonic_breaking_stretch_ends

/-- **The breaking stretch crosses `0.65 d_on` inside the interval.**  At the speed
`9341150/10^7` there is a steady crack whose tip glue bond breaks at a stretch above
`0.65002`, and at the speed `9341220/10^7` one whose tip glue bond breaks at a stretch
below `0.64998`.  The book's value `r / d_on = 0.65` (Fig. 6.20) lies between. -/
theorem supersonic_breaking_stretch_brackets_065 :
    (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (9341150 / 10 ^ 7)
        U U1 U2 ∧ U 0 < -65002 / 10 ^ 5)
    ∧ (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (9341220 / 10 ^ 7)
        U U1 U2 ∧ -64998 / 10 ^ 5 < U 0) :=
  Range.B0.supersonic_breaking_stretch_brackets_065

end LatticeFracture

/-
# From the potential to continuum constitutive data (Cauchy–Born)

Under a homogeneous strain `ε` every bond of the chain is stretched by `a ε`.  The energy
per unit reference length is therefore `W(ε) = φ(a ε) / a`, and its derivative, the stress,
is the bond force `φ'(a ε)`.  For the harmonic chain this gives Young's modulus `E = k a`;
with the mass density `ρ = m / a` the continuum wave speed `√(E/ρ)` is *equal* to the
long-wave limit `a √(k/m)` of the lattice phonon speed proved in `Dynamics.lean`.
For the biharmonic chain it gives the bilinear material with moduli `k₀ a`, `k₁ a` and
onset strain `dₒₙ / a`.
-/
import LatticeFracture.Atomistic.Dynamics
import LatticeFracture.Atomistic.Statics

namespace LatticeFracture

open Finset

/-- Strain energy per unit reference length at homogeneous strain `ε`. -/
noncomputable def strainEnergyDensity (P : PairPotential) (a ε : ℝ) : ℝ := P.energy (a * ε) / a

/-- Stress (in 1D: the force transmitted through any cross-section) at strain `ε`. -/
def stress (P : PairPotential) (a ε : ℝ) : ℝ := P.force (a * ε)

/-- Mass per unit reference length. -/
noncomputable def massDensity (m a : ℝ) : ℝ := m / a

/-- Fracture energy per unit length: one substrate bond of energy `γ` per lattice spacing. -/
noncomputable def fractureEnergy (γ a : ℝ) : ℝ := γ / a

/-- The lattice energy of `n` bonds in a homogeneously strained chain is exactly the
strain energy density times the reference length `n a`. -/
theorem sum_energy_homogeneous (P : PairPotential) {a : ℝ} (ha : a ≠ 0) (ε : ℝ) (n : ℕ) :
    ∑ i ∈ range n, P.energy (ε * (a * ((i + 1 : ℕ) : ℝ)) - ε * (a * (i : ℝ)))
      = (n * a) * strainEnergyDensity P a ε := by
  have h : ∀ i ∈ range n,
      P.energy (ε * (a * ((i + 1 : ℕ) : ℝ)) - ε * (a * (i : ℝ))) = P.energy (a * ε) := by
    intro i _
    congr 1
    push_cast
    ring
  rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]
  unfold strainEnergyDensity
  field_ring

/-- **Stress is the derivative of the strain energy density** (for any pair potential). -/
theorem strainEnergyDensity_hasDerivAt (P : PairPotential) {a : ℝ} (ha : a ≠ 0) (ε : ℝ) :
    HasDerivAt (strainEnergyDensity P a) (stress P a ε) ε := by
  have h1 : HasDerivAt (fun e : ℝ => a * e) a ε := by
    have h := (hasDerivAt_id ε).const_mul a
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun e : ℝ => P.energy (a * e)) (P.force (a * ε) * a) ε :=
    HasDerivAt.comp ε (P.hasDerivAt (a * ε)) h1
  have h3 := h2.div_const a
  refine h3.congr_deriv ?_
  unfold stress
  field_ring

/-! ## Harmonic chain -/

/-- Young's modulus of the harmonic chain, `E = k a`. -/
def youngsModulus (k a : ℝ) : ℝ := k * a

theorem harmonic_stress (k a ε : ℝ) : stress (harmonic k) a ε = youngsModulus k a * ε := by
  unfold stress youngsModulus
  simp only [harmonic_force]
  ring

theorem harmonic_strainEnergyDensity (k : ℝ) {a : ℝ} (ha : a ≠ 0) (ε : ℝ) :
    strainEnergyDensity (harmonic k) a ε = youngsModulus k a / 2 * ε ^ 2 := by
  unfold strainEnergyDensity youngsModulus
  simp only [harmonic_energy]
  field_ring

/-- **Lattice sound speed = continuum wave speed.**  The long-wave phonon speed `a √(k/m)`
equals `√(E/ρ)` with `E = k a` and `ρ = m / a`. -/
theorem latticeSoundSpeed_eq_sqrt {a : ℝ} (ha : 0 < a) (k m : ℝ) :
    latticeSoundSpeed k m a = √(youngsModulus k a / massDensity m a) := by
  unfold latticeSoundSpeed youngsModulus massDensity
  have h : k * a / (m / a) = k / m * a ^ 2 := by
    by_cases hm : m = 0
    · simp [hm]
    · field_simp
  rw [h, Real.sqrt_mul' _ (sq_nonneg a), Real.sqrt_sq ha.le]
  ring

/-- `E = ρ c²` for the harmonic chain. -/
theorem youngsModulus_eq {a k m : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hm : 0 < m) :
    youngsModulus k a = massDensity m a * latticeSoundSpeed k m a ^ 2 := by
  unfold latticeSoundSpeed youngsModulus massDensity
  rw [mul_pow, Real.sq_sqrt (div_nonneg hk hm.le)]
  field_ring

/-- The energy released per bond, per unit length, is the continuum strain energy density
at the equilibrium strain `ε₀ = F / (k a)`: `F²/(2k) / a = E ε₀² / 2`. -/
theorem harmonic_release_density {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (F : ℝ) :
    bondEnergyRelease (harmonic k) F (F / k) / a
      = youngsModulus k a / 2 * (F / (k * a)) ^ 2 := by
  rw [harmonic_bondEnergyRelease hk]
  unfold youngsModulus
  field_ring

/-! ## Biharmonic chain -/

/-- The Cauchy–Born stress of the biharmonic chain is the bilinear law with moduli
`k₀ a`, `k₁ a` and onset strain `dₒₙ / a`. -/
theorem biharmonic_stress {k₀ k₁ don a : ℝ} (hdon : 0 ≤ don) (ha : 0 < a) (ε : ℝ) :
    stress (biharmonic k₀ k₁ don hdon) a ε
      = biharmonicForce (k₀ * a) (k₁ * a) (don / a) ε := by
  show biharmonicForce k₀ k₁ don (a * ε) = _
  unfold biharmonicForce
  by_cases h : a * ε ≤ don
  · have h' : ε ≤ don / a := by rw [le_div_iff₀ ha]; linarith
    simp only [h, h', ↓reduceIte]
    ring
  · have h' : ¬ ε ≤ don / a := by rw [le_div_iff₀ ha]; intro hh; exact h (by linarith)
    simp only [h, h', ↓reduceIte]
    field_ring

/-- The Cauchy–Born strain energy density of the biharmonic chain is the bilinear energy
with moduli `k₀ a`, `k₁ a` and onset strain `dₒₙ / a`. -/
theorem biharmonic_strainEnergyDensity {k₀ k₁ don a : ℝ} (hdon : 0 ≤ don) (ha : 0 < a) (ε : ℝ) :
    strainEnergyDensity (biharmonic k₀ k₁ don hdon) a ε
      = biharmonicEnergy (k₀ * a) (k₁ * a) (don / a) ε := by
  show biharmonicEnergy k₀ k₁ don (a * ε) / a = _
  unfold biharmonicEnergy
  by_cases h : a * ε ≤ don
  · have h' : ε ≤ don / a := by rw [le_div_iff₀ ha]; linarith
    simp only [h, h', ↓reduceIte]
    field_ring
  · have h' : ¬ ε ≤ don / a := by rw [le_div_iff₀ ha]; intro hh; exact h (by linarith)
    simp only [h, h', ↓reduceIte]
    field_ring

end LatticeFracture

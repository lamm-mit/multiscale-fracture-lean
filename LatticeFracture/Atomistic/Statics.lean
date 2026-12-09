/-
# Statics of the chain and the discrete Griffith criterion

The model (the atomistic version of Hellan's one-dimensional fracture model): a chain of
atoms connected by nearest-neighbour bonds with pair potential `P`.  Atom `0` is the crack
tip: it is the first atom that is still bonded to the rigid substrate, so its displacement
is zero.  Atoms `1, …, n` have been debonded and are free; a dead load `F` pulls on atom
`n`.  Every substrate bond costs the energy `γ` to break.

Results (all exact statements about the discrete chain):

* `chainEnergy_isLeast`: the uniformly stretched configuration, in which every bond carries
  the force `F`, minimises the potential energy among *all* configurations.
* `griffith_discrete`: breaking one more substrate bond lowers the total energy if and only
  if the energy released per bond, `F d* - φ(d*)`, exceeds `γ`.
* closed forms for the harmonic and the biharmonic potential.
-/
import LatticeFracture.Atomistic.Potential

namespace LatticeFracture

open Finset

/-- For a potential whose force law is monotone, `d ↦ φ(d) - F d` attains its global
minimum at any stretch `ds` whose bond force equals `F`. -/
theorem PairPotential.energy_sub_le (P : PairPotential) (hmono : Monotone P.force)
    {F ds : ℝ} (hF : P.force ds = F) (d : ℝ) :
    P.energy ds - F * ds ≤ P.energy d - F * d := by
  have hd : ∀ x, HasDerivAt (fun y : ℝ => P.energy y - F * y) (P.force x - F) x := by
    intro x
    have h := (P.hasDerivAt x).sub ((hasDerivAt_id x).const_mul F)
    have e : P.force x - F * 1 = P.force x - F := by ring
    rw [e] at h
    exact h
  have hdiff : Differentiable ℝ (fun y : ℝ => P.energy y - F * y) :=
    fun x => (hd x).differentiableAt
  rcases le_total ds d with h | h
  · have hm : MonotoneOn (fun y : ℝ => P.energy y - F * y) (Set.Ici ds) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici ds) hdiff.continuous.continuousOn
        hdiff.differentiableOn ?_
      intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      have := hmono (le_of_lt (Set.mem_Ioi.mp hx))
      linarith
    exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  · have hm : AntitoneOn (fun y : ℝ => P.energy y - F * y) (Set.Iic ds) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic ds) hdiff.continuous.continuousOn
        hdiff.differentiableOn ?_
      intro x hx
      rw [interior_Iic] at hx
      rw [(hd x).deriv]
      have := hmono (le_of_lt (Set.mem_Iio.mp hx))
      linarith
    exact hm (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr le_rfl) h

/-- Potential energy of the debonded segment with `n` bonds under the dead load `F`:
bond energies minus the work of the load.  `u i` is the displacement of atom `i`. -/
noncomputable def chainEnergy (P : PairPotential) (F : ℝ) (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, P.energy (u (i + 1) - u i) - F * u n

/-- The uniformly stretched configuration, every bond stretched by `ds`. -/
def uniformStretch (ds : ℝ) : ℕ → ℝ := fun i => i * ds

/-- Energy released per debonded bond at load `F` (the complementary energy of a bond). -/
def bondEnergyRelease (P : PairPotential) (F ds : ℝ) : ℝ := F * ds - P.energy ds

theorem chainEnergy_uniformStretch (P : PairPotential) (F ds : ℝ) (n : ℕ) :
    chainEnergy P F n (uniformStretch ds) = -(n * bondEnergyRelease P F ds) := by
  unfold chainEnergy uniformStretch bondEnergyRelease
  have h : ∀ i ∈ range n, P.energy (((i + 1 : ℕ) : ℝ) * ds - (i : ℝ) * ds) = P.energy ds := by
    intro i _
    congr 1
    push_cast
    ring
  rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]
  ring

/-- Every configuration with the tip atom held (`u 0 = 0`) has at least the energy of the
uniformly stretched one. -/
theorem chainEnergy_ge (P : PairPotential) (hmono : Monotone P.force) {F ds : ℝ}
    (hF : P.force ds = F) (n : ℕ) (u : ℕ → ℝ) (hu : u 0 = 0) :
    -(n * bondEnergyRelease P F ds) ≤ chainEnergy P F n u := by
  have htel : ∑ i ∈ range n, (u (i + 1) - u i) = u n := by
    rw [sum_range_sub, hu, sub_zero]
  have hrew : chainEnergy P F n u
      = ∑ i ∈ range n, (P.energy (u (i + 1) - u i) - F * (u (i + 1) - u i)) := by
    unfold chainEnergy
    rw [sum_sub_distrib, ← mul_sum, htel]
  have hle : ∑ _i ∈ range n, (P.energy ds - F * ds)
      ≤ ∑ i ∈ range n, (P.energy (u (i + 1) - u i) - F * (u (i + 1) - u i)) :=
    sum_le_sum fun i _ => P.energy_sub_le hmono hF _
  rw [sum_const, card_range, nsmul_eq_mul] at hle
  rw [hrew]
  unfold bondEnergyRelease
  linarith

/-- **Equilibrium of the debonded chain.**  Among all configurations with the tip atom held,
the least potential energy is `-n (F d* - φ(d*))`, attained by the uniform stretch. -/
theorem chainEnergy_isLeast (P : PairPotential) (hmono : Monotone P.force) {F ds : ℝ}
    (hF : P.force ds = F) (n : ℕ) :
    IsLeast {e | ∃ u : ℕ → ℝ, u 0 = 0 ∧ chainEnergy P F n u = e}
      (-(n * bondEnergyRelease P F ds)) := by
  constructor
  · exact ⟨uniformStretch ds, by simp [uniformStretch], chainEnergy_uniformStretch P F ds n⟩
  · rintro e ⟨u, hu, rfl⟩
    exact chainEnergy_ge P hmono hF n u hu

/-- Total energy of the system when `n` substrate bonds have been broken: equilibrium
potential energy of the debonded segment plus the energy `γ` of each broken bond. -/
def totalEnergy (P : PairPotential) (F ds γ : ℝ) (n : ℕ) : ℝ :=
  -(n * bondEnergyRelease P F ds) + n * γ

/-- **Discrete Griffith criterion.**  Breaking one more substrate bond lowers the total
energy if and only if the energy released per bond exceeds the bond energy `γ`. -/
theorem griffith_discrete (P : PairPotential) (F ds γ : ℝ) (n : ℕ) :
    totalEnergy P F ds γ (n + 1) < totalEnergy P F ds γ n ↔ γ < bondEnergyRelease P F ds := by
  unfold totalEnergy
  push_cast
  constructor <;> intro h <;> nlinarith

/-- At the threshold the energy is stationary in the crack length (equilibrium crack). -/
theorem griffith_discrete_eq (P : PairPotential) (F ds γ : ℝ) (n : ℕ) :
    totalEnergy P F ds γ (n + 1) = totalEnergy P F ds γ n ↔ γ = bondEnergyRelease P F ds := by
  unfold totalEnergy
  push_cast
  constructor <;> intro h <;> nlinarith

/-! ## Harmonic chain -/

/-- Equilibrium stretch of a harmonic bond under the force `F`. -/
theorem harmonic_force_eq {k : ℝ} (hk : 0 < k) (F : ℝ) : (harmonic k).force (F / k) = F := by
  simp only [harmonic_force]
  field_ring

/-- Energy released per bond in the harmonic chain: `F² / (2k)`. -/
theorem harmonic_bondEnergyRelease {k : ℝ} (hk : 0 < k) (F : ℝ) :
    bondEnergyRelease (harmonic k) F (F / k) = F ^ 2 / (2 * k) := by
  unfold bondEnergyRelease
  simp only [harmonic_energy]
  field_ring

/-- **Griffith criterion for the harmonic chain**: debonding is energetically favourable
iff `F² / (2k) > γ`. -/
theorem griffith_harmonic {k : ℝ} (hk : 0 < k) (F γ : ℝ) (n : ℕ) :
    totalEnergy (harmonic k) F (F / k) γ (n + 1) < totalEnergy (harmonic k) F (F / k) γ n
      ↔ γ < F ^ 2 / (2 * k) := by
  rw [griffith_discrete, harmonic_bondEnergyRelease hk]

/-! ## Biharmonic chain (loaded beyond the onset stretch) -/

/-- Equilibrium stretch of a biharmonic bond under a force at or above the onset force. -/
noncomputable def biharmonicStretch (k₀ k₁ don F : ℝ) : ℝ := don + (F - k₀ * don) / k₁

theorem biharmonicStretch_ge {k₀ k₁ don F : ℝ} (h₁ : 0 < k₁) (hF : k₀ * don ≤ F) :
    don ≤ biharmonicStretch k₀ k₁ don F := by
  unfold biharmonicStretch
  have : 0 ≤ (F - k₀ * don) / k₁ := div_nonneg (by linarith) h₁.le
  linarith

theorem biharmonic_force_eq {k₀ k₁ don F : ℝ} (h₁ : 0 < k₁) (hF : k₀ * don ≤ F) :
    biharmonicForce k₀ k₁ don (biharmonicStretch k₀ k₁ don F) = F := by
  have hge := biharmonicStretch_ge h₁ hF
  unfold biharmonicForce
  split_ifs with h
  · have heq : biharmonicStretch k₀ k₁ don F = don := le_antisymm h hge
    have h0 : (F - k₀ * don) / k₁ = 0 := by
      unfold biharmonicStretch at heq; linarith
    have h0' : F - k₀ * don = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h h₁.ne'
    rw [heq]; linarith
  · unfold biharmonicStretch
    field_ring

/-- Energy released per bond in the biharmonic chain above onset:
`k₁ d*² / 2 - (k₁ - k₀) dₒₙ² / 2`. -/
theorem biharmonic_bondEnergyRelease {k₀ k₁ don F : ℝ} (hdon : 0 ≤ don) (h₁ : 0 < k₁)
    (hF : k₀ * don ≤ F) :
    bondEnergyRelease (biharmonic k₀ k₁ don hdon) F (biharmonicStretch k₀ k₁ don F)
      = k₁ / 2 * (biharmonicStretch k₀ k₁ don F) ^ 2 - (k₁ - k₀) / 2 * don ^ 2 := by
  have hge := biharmonicStretch_ge h₁ hF
  have hFeq : F = k₀ * don + k₁ * (biharmonicStretch k₀ k₁ don F - don) := by
    unfold biharmonicStretch
    field_ring
  unfold bondEnergyRelease
  show F * biharmonicStretch k₀ k₁ don F
      - biharmonicEnergy k₀ k₁ don (biharmonicStretch k₀ k₁ don F) = _
  generalize biharmonicStretch k₀ k₁ don F = d at hge hFeq ⊢
  unfold biharmonicEnergy
  split_ifs with h
  · have : d = don := le_antisymm h hge
    subst this
    rw [hFeq]; ring
  · rw [hFeq]; ring

end LatticeFracture

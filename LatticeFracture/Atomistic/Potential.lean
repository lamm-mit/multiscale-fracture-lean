/-
# Interatomic pair potentials in one dimension

A pair potential is described by the bond energy as a function of the bond *stretch*
`d = r - a` (current bond length minus the equilibrium spacing `a`), together with its
force law.  The harmonic and the biharmonic (bilinear, "two spring constants") potentials
are constructed here; any other differentiable potential (Lennard-Jones, Morse, a
Tersoff-type bond-order potential restricted to the chain, ...) can be supplied as another
term of `PairPotential` and all general theorems apply to it.
-/
import LatticeFracture.Prelude

namespace LatticeFracture

/-- Gluing lemma: if `f` agrees with `f₁` to the left of `c` and with `f₂` to the right, and
`f₁`, `f₂` have the same derivative at `c`, then `f` has that derivative at `c`. -/
theorem hasDerivAt_of_glue {f f₁ f₂ : ℝ → ℝ} {c f' : ℝ}
    (h₁ : ∀ x, x ≤ c → f x = f₁ x) (h₂ : ∀ x, c ≤ x → f x = f₂ x)
    (d₁ : HasDerivAt f₁ f' c) (d₂ : HasDerivAt f₂ f' c) : HasDerivAt f f' c := by
  have hl : HasDerivWithinAt f f' (Set.Iic c) c :=
    d₁.hasDerivWithinAt.congr (fun x hx => h₁ x hx) (h₁ c le_rfl)
  have hr : HasDerivWithinAt f f' (Set.Ici c) c :=
    d₂.hasDerivWithinAt.congr (fun x hx => h₂ x hx) (h₂ c le_rfl)
  have h := hl.union hr
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h

/-- A one-dimensional pair potential, as a function of the bond stretch `d = r - a`.
`force d` is the tension carried by a bond stretched by `d`; it is *proved* (not assumed)
to be the derivative of the energy for every instance constructed below. -/
structure PairPotential where
  /-- bond energy as a function of stretch -/
  energy : ℝ → ℝ
  /-- bond tension as a function of stretch -/
  force : ℝ → ℝ
  /-- the force is the derivative of the energy -/
  hasDerivAt : ∀ d, HasDerivAt energy (force d) d
  /-- the unstretched bond is the zero of energy -/
  energy_zero : energy 0 = 0

/-! ## Harmonic potential -/

/-- Harmonic bond energy `φ(d) = k d² / 2`. -/
noncomputable def harmonicEnergy (k d : ℝ) : ℝ := k / 2 * d ^ 2

/-- The harmonic potential with spring constant `k`. -/
noncomputable def harmonic (k : ℝ) : PairPotential where
  energy := harmonicEnergy k
  force := fun d => k * d
  hasDerivAt := by
    intro d
    have h := ((hasDerivAt_id d).pow 2).const_mul (k / 2)
    have e : k / 2 * ((2 : ℕ) * id d ^ (2 - 1) * 1) = k * d := by simp; ring
    rw [e] at h
    exact h
  energy_zero := by simp [harmonicEnergy]

@[simp] theorem harmonic_energy (k d : ℝ) : (harmonic k).energy d = k / 2 * d ^ 2 := rfl
@[simp] theorem harmonic_force (k d : ℝ) : (harmonic k).force d = k * d := rfl

/-! ## Biharmonic potential

Two spring constants: `k₀` for stretches below the onset stretch `dₒₙ`, `k₁` above it.
The force is continuous at `dₒₙ`; `k₁ > k₀` is the stiffening (hyperelastic) case and
`k₁ < k₀` the softening case. -/

/-- Biharmonic bond energy. -/
noncomputable def biharmonicEnergy (k₀ k₁ don d : ℝ) : ℝ :=
  if d ≤ don then k₀ / 2 * d ^ 2
  else k₀ / 2 * don ^ 2 + k₀ * don * (d - don) + k₁ / 2 * (d - don) ^ 2

/-- Biharmonic bond force (tension). -/
noncomputable def biharmonicForce (k₀ k₁ don d : ℝ) : ℝ :=
  if d ≤ don then k₀ * d else k₀ * don + k₁ * (d - don)

private theorem hasDerivAt_lower (k₀ d : ℝ) :
    HasDerivAt (fun x : ℝ => k₀ / 2 * x ^ 2) (k₀ * d) d := by
  have h := ((hasDerivAt_id d).pow 2).const_mul (k₀ / 2)
  have e : k₀ / 2 * ((2 : ℕ) * id d ^ (2 - 1) * 1) = k₀ * d := by simp; ring
  rw [e] at h
  exact h

private theorem hasDerivAt_upper (k₀ k₁ don d : ℝ) :
    HasDerivAt (fun x : ℝ => k₀ / 2 * don ^ 2 + k₀ * don * (x - don) + k₁ / 2 * (x - don) ^ 2)
      (k₀ * don + k₁ * (d - don)) d := by
  have h1 : HasDerivAt (fun x : ℝ => x - don) 1 d := (hasDerivAt_id d).sub_const don
  have h2 := (h1.const_mul (k₀ * don)).const_add (k₀ / 2 * don ^ 2)
  have h3 := (h1.pow 2).const_mul (k₁ / 2)
  have h := h2.add h3
  have e : k₀ * don * 1 + k₁ / 2 * ((2 : ℕ) * (d - don) ^ (2 - 1) * 1)
      = k₀ * don + k₁ * (d - don) := by simp; ring
  rw [e] at h
  exact h

theorem biharmonicEnergy_hasDerivAt (k₀ k₁ don d : ℝ) :
    HasDerivAt (biharmonicEnergy k₀ k₁ don) (biharmonicForce k₀ k₁ don d) d := by
  rcases lt_trichotomy d don with hlt | heq | hgt
  · -- strictly below the onset: locally the lower branch
    have hf : biharmonicForce k₀ k₁ don d = k₀ * d := by simp [biharmonicForce, hlt.le]
    rw [hf]
    refine (hasDerivAt_lower k₀ d).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    simp [biharmonicEnergy, (Set.mem_Iio.mp hx).le]
  · -- at the onset: glue the two branches
    subst heq
    have hf : biharmonicForce k₀ k₁ d d = k₀ * d := by simp [biharmonicForce]
    rw [hf]
    refine hasDerivAt_of_glue (f₁ := fun x : ℝ => k₀ / 2 * x ^ 2)
      (f₂ := fun x : ℝ => k₀ / 2 * d ^ 2 + k₀ * d * (x - d) + k₁ / 2 * (x - d) ^ 2) ?_ ?_
      (hasDerivAt_lower k₀ d) ?_
    · intro x hx; simp [biharmonicEnergy, hx]
    · intro x hx
      rcases hx.eq_or_lt with h | h
      · subst h; simp [biharmonicEnergy]
      · simp [biharmonicEnergy, not_le.mpr h]
    · have h := hasDerivAt_upper k₀ k₁ d d
      simpa using h
  · -- strictly above the onset: locally the upper branch
    have hf : biharmonicForce k₀ k₁ don d = k₀ * don + k₁ * (d - don) := by
      simp [biharmonicForce, not_le.mpr hgt]
    rw [hf]
    refine (hasDerivAt_upper k₀ k₁ don d).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    simp [biharmonicEnergy, not_le.mpr (Set.mem_Ioi.mp hx)]

/-- The biharmonic potential with spring constants `k₀` (small stretch) and `k₁` (large
stretch) and onset stretch `don ≥ 0`. -/
noncomputable def biharmonic (k₀ k₁ don : ℝ) (hdon : 0 ≤ don) : PairPotential where
  energy := biharmonicEnergy k₀ k₁ don
  force := biharmonicForce k₀ k₁ don
  hasDerivAt := biharmonicEnergy_hasDerivAt k₀ k₁ don
  energy_zero := by simp [biharmonicEnergy, hdon]

/-- With equal spring constants the biharmonic force law is the harmonic one. -/
theorem biharmonicForce_eq_harmonic (k don d : ℝ) : biharmonicForce k k don d = k * d := by
  unfold biharmonicForce; split_ifs <;> ring

/-- With equal spring constants the biharmonic energy is the harmonic one. -/
theorem biharmonicEnergy_eq_harmonic (k don d : ℝ) :
    biharmonicEnergy k k don d = harmonicEnergy k d := by
  unfold biharmonicEnergy harmonicEnergy; split_ifs <;> ring

/-- The biharmonic force is monotone when both spring constants are nonnegative. -/
theorem biharmonicForce_monotone {k₀ k₁ : ℝ} (h₀ : 0 ≤ k₀) (h₁ : 0 ≤ k₁) (don : ℝ) :
    Monotone (biharmonicForce k₀ k₁ don) := by
  intro x y hxy
  unfold biharmonicForce
  split_ifs with hx hy hy
  · exact mul_le_mul_of_nonneg_left hxy h₀
  · have : 0 ≤ k₁ * (y - don) := mul_nonneg h₁ (by linarith)
    have : k₀ * x ≤ k₀ * don := mul_le_mul_of_nonneg_left hx h₀
    linarith
  · linarith
  · have : k₁ * (x - don) ≤ k₁ * (y - don) := mul_le_mul_of_nonneg_left (by linarith) h₁
    linarith

theorem harmonicForce_monotone {k : ℝ} (hk : 0 ≤ k) : Monotone (harmonic k).force := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left hxy hk

/-- Closed form of the biharmonic energy on the upper branch. -/
theorem biharmonicEnergy_of_ge {k₀ k₁ don d : ℝ} (h : don ≤ d) :
    biharmonicEnergy k₀ k₁ don d
      = k₁ / 2 * d ^ 2 - (k₁ - k₀) * don * d + (k₁ - k₀) / 2 * don ^ 2 := by
  unfold biharmonicEnergy
  split_ifs with h'
  · have e : d = don := le_antisymm h' h
    subst e
    ring
  · ring

/-- Closed form of the biharmonic force on the upper branch. -/
theorem biharmonicForce_of_ge {k₀ k₁ don d : ℝ} (h : don ≤ d) :
    biharmonicForce k₀ k₁ don d = k₁ * d - (k₁ - k₀) * don := by
  unfold biharmonicForce
  split_ifs with h'
  · have e : d = don := le_antisymm h' h
    subst e
    ring
  · ring

/-- Closed form of the biharmonic energy on the lower branch. -/
theorem biharmonicEnergy_of_le {k₀ k₁ don d : ℝ} (h : d ≤ don) :
    biharmonicEnergy k₀ k₁ don d = k₀ / 2 * d ^ 2 := by
  unfold biharmonicEnergy
  simp only [h, ↓reduceIte]

/-- Closed form of the biharmonic force on the lower branch. -/
theorem biharmonicForce_of_le {k₀ k₁ don d : ℝ} (h : d ≤ don) :
    biharmonicForce k₀ k₁ don d = k₀ * d := by
  unfold biharmonicForce
  simp only [h, ↓reduceIte]

end LatticeFracture

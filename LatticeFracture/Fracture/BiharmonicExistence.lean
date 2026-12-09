/-
# The biharmonic lattice crack when no bond reaches the second branch

For the bilinear pair potential (stiffness `k₀` below the stretch `d_on`, `k₁` above) the
steady lattice crack is proved to exist, with its exact resistance, whenever the snapping
stretch `r` of the substrate springs is small enough against `d_on`: then no bond of the
harmonic steady crack is stretched to `d_on`, the harmonic crack is a crack of the
biharmonic lattice, and `R(v)` is the harmonic formula with `k = k₀`.

`biharmonic_crack_exists`: there is `r₀ > 0` (depending on the lattice, the speed and
`d_on`, linear in `d_on`) such that for every `|r| ≤ r₀` the biharmonic lattice has a steady
crack with tip stretch `r`, all bond stretches at most `d_on`, and energy release
`latticeResistance k₀ m k_p w r`.

Not covered: larger `r / d_on`, where bonds behind the tip pass `d_on`.
-/
import LatticeFracture.Fracture.BiharmonicLattice
import LatticeFracture.WienerHopf.Existence

namespace LatticeFracture

open Set

section

variable {k₀ k₁ don m kp w : ℝ} {U U1 U2 : ℝ → ℝ}

/-- A harmonic steady crack whose bond stretches stay at or below `d_on` is a steady crack
of the biharmonic lattice. -/
theorem SteadyLatticeCrack.nonlinear_of_le (hdon : 0 ≤ don)
    (h : SteadyLatticeCrack k₀ m kp w U U1 U2) (hle : ∀ η, U (η + 1) - U η ≤ don) :
    SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2 where
  deriv := h.deriv
  deriv2 := h.deriv2
  cont1 := h.cont1
  free η hη := by
    have e := h.free η hη
    have h1 := hle η
    have h2 := hle (η - 1)
    rw [sub_add_cancel] at h2
    change m * w ^ 2 * U2 η = biharmonicForce k₀ k₁ don (U (η + 1) - U η)
      - biharmonicForce k₀ k₁ don (U η - U (η - 1))
    rw [biharmonicForce_lower h1, biharmonicForce_lower h2]
    linarith
  bonded η hη := by
    have e := h.bonded η hη
    have h1 := hle η
    have h2 := hle (η - 1)
    rw [sub_add_cancel] at h2
    change m * w ^ 2 * U2 η = biharmonicForce k₀ k₁ don (U (η + 1) - U η)
      - biharmonicForce k₀ k₁ don (U η - U (η - 1)) - kp * U η
    rw [biharmonicForce_lower h1, biharmonicForce_lower h2]
    linarith

end

section

variable {k m kp w r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}

/-- The velocity profile of a lattice crack solution is bounded. -/
theorem LatticeCrackSolution.velocity_bdd
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (η : ℝ) :
    |U1 η| ≤ |C| + |ε| + |A * ξ₁| := by
  have hδ := h.δ_pos
  rcases le_or_gt 0 η with hη | hη
  · have h1 := (h.ahead η hη).2
    have he : Real.exp (-δ * η) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : C * Real.exp (-δ * η) ≤ |C| * 1 :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans
        (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    linarith [abs_nonneg ε, abs_nonneg (A * ξ₁)]
  · have h1 := (h.behind η hη.le).2
    have he : Real.exp (δ * η) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : C * Real.exp (δ * η) ≤ |C| * 1 :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans
        (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    have h3 := wake_velocity_bdd ε A ξ₁ φ η
    have h4 : |U1 η| ≤ |U1 η - wakeU1 ε A ξ₁ φ η| + |wakeU1 ε A ξ₁ φ η| := by
      have := abs_add_le (U1 η - wakeU1 ε A ξ₁ φ η) (wakeU1 ε A ξ₁ φ η)
      rwa [sub_add_cancel] at this
    linarith

/-- Every bond stretch of a lattice crack solution is bounded by the velocity bound. -/
theorem LatticeCrackSolution.stretch_bdd
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (η : ℝ) :
    |U (η + 1) - U η| ≤ |C| + |ε| + |A * ξ₁| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (f := U) (f' := U1)
    (C := |C| + |ε| + |A * ξ₁|) (fun x _ => (h.crack.deriv x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs]; exact h.velocity_bdd x) convex_univ
    (mem_univ η) (mem_univ (η + 1))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  simpa using this

end

/-- **Biharmonic lattice: existence and exact resistance for small tip stretch.**  For the
bilinear lattice (`k₀` below `d_on`, any `k₁` above) at a speed between half the sound
speed and the sound speed of the `k₀` chain, there is `r₀ > 0` such that for every tip
stretch `|r| ≤ r₀` a steady crack exists, no bond is stretched beyond `d_on`, and the energy
release per bond is the explicit harmonic resistance. -/
theorem biharmonic_crack_exists {k₀ m kp w don : ℝ} (k₁ : ℝ) (hk : 0 < k₀)
    (hlo : k₀ / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k₀) (hkp : 0 < kp) (hdon : 0 < don) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, |r| ≤ r₀ →
      ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
        SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon.le) m kp w U U1 U2 ∧
        LatticeCrackSolution k₀ m kp w r ε c₀ A (freeWavenumber k₀ m w) φ C δ U U1 U2 ∧
        (∀ η, U (η + 1) - U η ≤ don) ∧
        (k₀ - m * w ^ 2) / 2 * ε ^ 2 = latticeResistance k₀ m kp w r := by
  obtain ⟨ε, c₀, A, φ, C, δ, U, U1, U2, sol⟩ := steady_crack_exists hk hlo hhi hkp 1
  set D : ℝ := |C| + |ε| + |A * freeWavenumber k₀ m w| with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨don / (D + 1), by positivity, fun r hr => ?_⟩
  have hs := sol.smul r
  rw [mul_one] at hs
  have hle : ∀ η, r * U (η + 1) - r * U η ≤ don := by
    intro η
    have h1 := sol.stretch_bdd η
    have h2 : r * U (η + 1) - r * U η ≤ |r| * D := by
      rw [← mul_sub]
      calc r * (U (η + 1) - U η) ≤ |r * (U (η + 1) - U η)| := le_abs_self _
        _ = |r| * |U (η + 1) - U η| := abs_mul _ _
        _ ≤ |r| * D := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 : |r| * D ≤ don / (D + 1) * D := mul_le_mul_of_nonneg_right hr hD0
    have h4 : don / (D + 1) * D ≤ don := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  exact ⟨_, _, _, _, _, _, _, _, _, hs.crack.nonlinear_of_le hdon.le hle, hs, hle,
    lattice_resistance_explicit hk hlo hhi hkp hs⟩

end LatticeFracture

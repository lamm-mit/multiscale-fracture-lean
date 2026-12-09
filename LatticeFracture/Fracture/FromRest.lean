/-
# The continuum crack started from rest

For the Cauchy–Born continuum of the harmonic chain with the energy criterion at the tip, the
problem "bar at rest under uniform strain `ε₀` on `x ≤ 0`, bonded on `x > 0`, released at
`t = 0`" has an explicit solution, Hellan's field: the crack leaves the rest state with its
final speed `v = c (G₀ - Γ)/(G₀ + Γ)` at once and keeps it.  So in this continuum the
solution from rest *is* the steady crack; there is no transient.

`harmonic_from_rest` collects the initial conditions (displacement and zero velocity at
`t = 0`), the boundary condition ahead of the tip, and the tip criterion at all later times.

Not proved: uniqueness of this solution of the initial value problem, and the corresponding
statement for the lattice or for the continuum with a snapping foundation, where the tip
zone has a length scale and a transient exists.
-/
import LatticeFracture.Fracture.Harmonic

namespace LatticeFracture

open Filter Topology

variable {ε₀ c v x : ℝ}

/-- Initial displacement of Hellan's field: uniform strain behind the edge, zero ahead. -/
theorem hellanField_initial (ε₀ c v x : ℝ) :
    hellanField ε₀ c v x 0 = if x ≤ 0 then ε₀ * x else 0 := by
  unfold hellanField
  simp only [mul_zero, neg_zero]
  split_ifs <;> rfl

/-- Initial velocity behind the edge: zero. -/
theorem hellanField_initial_velocity_left (hx : x < 0) :
    HasDerivAt (fun s => hellanField ε₀ c v x s) 0 0 :=
  hellanField_far_velocity (by simpa using hx)

/-- Initial velocity ahead of the edge: zero. -/
theorem hellanField_initial_velocity_right (hx : 0 < x) :
    HasDerivAt (fun s => hellanField ε₀ c v x s) 0 0 := by
  have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const _ _
  refine hd.congr_of_eventuallyEq ?_
  have hc1 : Continuous fun s : ℝ => -(c * s) := by fun_prop
  have hc2 : Continuous fun s : ℝ => v * s := by fun_prop
  have h1 : (fun s : ℝ => -(c * s)) 0 < x := by simpa using hx
  have h2 : (fun s : ℝ => v * s) 0 < x := by simpa using hx
  filter_upwards [(hc1.tendsto 0).eventually_lt_const h1,
    (hc2.tendsto 0).eventually_lt_const h2] with s hs1 hs2
  exact hellanField_ahead hs1 hs2

/-- **The harmonic continuum crack from rest.**  With `G₀ = E ε₀²/2 ≥ Γ` and
`v = c (G₀ - Γ)/(G₀ + Γ)`, Hellan's field starts at `t = 0` from the bar at rest (strain
`ε₀` on `x < 0`, zero on `x > 0`, zero velocity), keeps the bonded part `x ≥ v t` at rest
for all `t ≥ 0`, and its tip, at `x = v t`, satisfies the energy criterion `G(v) = Γ` with
`0 ≤ v < c`.  The crack runs at its steady speed from the first instant. -/
theorem harmonic_from_rest {ρ E Γ : ℝ} (hc : 0 < c) (hE : E = ρ * c ^ 2)
    (hG : 0 < E / 2 * ε₀ ^ 2) (hΓ : 0 < Γ) (hle : Γ ≤ E / 2 * ε₀ ^ 2)
    (hv : v = c * (E / 2 * ε₀ ^ 2 - Γ) / (E / 2 * ε₀ ^ 2 + Γ)) :
    (∀ x, hellanField ε₀ c v x 0 = if x ≤ 0 then ε₀ * x else 0) ∧
    (∀ x, x ≠ 0 → HasDerivAt (fun s => hellanField ε₀ c v x s) 0 0) ∧
    (∀ x t, 0 ≤ t → v * t ≤ x → hellanField ε₀ c v x t = 0) ∧
    0 ≤ v ∧ v < c ∧
    tipEnergyRelease ρ (fun ε => E / 2 * ε ^ 2) (fun ε => E * ε) v (tipStrain ε₀ c v) = Γ := by
  obtain ⟨h0, h1, h2⟩ := (harmonic_crack_speed hc hE hG hΓ).mpr ⟨hle, hv⟩
  refine ⟨hellanField_initial ε₀ c v, fun x hx => ?_, fun x t ht hxt => ?_, h0, h1, h2⟩
  · rcases lt_or_gt_of_ne hx with h | h
    · exact hellanField_initial_velocity_left h
    · exact hellanField_initial_velocity_right h
  · exact hellanField_bonded hc h0 ht hxt

end LatticeFracture

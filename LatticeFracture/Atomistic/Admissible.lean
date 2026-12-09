/-
# Admissible steady cracks are solutions of the snapping lattice

The steady-crack equations (`SteadyLatticeCrack`) prescribe which substrate springs act:
those of the atoms ahead of the tip.  In the lattice itself a substrate spring acts as long
as its stretch has never reached the snapping stretch `r` (snapping is irreversible).

A steady profile is *admissible* if the tip spring is exactly at stretch `r` and all springs
ahead of the tip are below it.  For an admissible profile the two rules coincide: the spring
of atom `x` is intact at time `t` iff `x - w t > 0` (`Admissible.intact_iff`), and so the
travelling wave `u_x(t) = U(x - w t)` solves Newton's equations of the snapping lattice
(`SteadyLatticeCrack.snapping_solution`).

The steady crack constructed in `WienerHopf/Existence` is proved admissible for weak pinning
(`WienerHopf/WeakAdmissible.steady_crack_admissible`); for general `k_p` this is not proved.
-/
import LatticeFracture.Atomistic.LatticeCrack

namespace LatticeFracture

/-- The substrate spring of an atom with displacement history `u` is intact at time `t` if
its stretch has stayed below `r` at all times up to `t`. -/
def Intact (r : ℝ) (u : ℝ → ℝ) (t : ℝ) : Prop := ∀ s, s ≤ t → |u s| < r

/-- A steady profile is admissible for the snapping stretch `r`: the tip spring is at
stretch `r`, the springs ahead of the tip are below it. -/
structure Admissible (r : ℝ) (U : ℝ → ℝ) : Prop where
  tip : |U 0| = r
  ahead : ∀ η, 0 < η → |U η| < r

variable {k m kp w r : ℝ} {U U1 U2 : ℝ → ℝ}

/-- For an admissible profile moving at speed `w > 0`, the spring of atom `x` is intact at
time `t` exactly while the atom is ahead of the tip. -/
theorem Admissible.intact_iff (ha : Admissible r U) (hw : 0 < w) (x t : ℝ) :
    Intact r (fun τ => U (x - w * τ)) t ↔ 0 < x - w * t := by
  constructor
  · intro hi
    by_contra hcon
    have hle : x / w ≤ t := by
      rw [div_le_iff₀ hw]; linarith
    have := hi (x / w) hle
    have e : x - w * (x / w) = 0 := by field_simp; ring
    beta_reduce at this
    rw [e, ha.tip] at this
    exact lt_irrefl _ this
  · intro hpos s hs
    have : 0 < x - w * s := by nlinarith
    exact ha.ahead _ this

open Classical in
/-- **An admissible steady crack solves the snapping lattice.**  The motion
`u_x(t) = U(x - w t)` satisfies Newton's equation of every atom, with the substrate spring
acting exactly as long as it has never been stretched to `r`. -/
theorem SteadyLatticeCrack.snapping_solution (h : SteadyLatticeCrack k m kp w U U1 U2)
    (ha : Admissible r U) (hw : 0 < w) (x t : ℝ) (hne : x - w * t ≠ 0) :
    HasDerivAt (fun τ => U (x - w * τ)) (-w * U1 (x - w * t)) t ∧
    HasDerivAt (fun τ => -w * U1 (x - w * τ)) (w ^ 2 * U2 (x - w * t)) t ∧
    m * (w ^ 2 * U2 (x - w * t))
      = k * (U (x + 1 - w * t) - 2 * U (x - w * t) + U (x - 1 - w * t))
        - (if Intact r (fun τ => U (x - w * τ)) t then kp else 0) * U (x - w * t) := by
  obtain ⟨h1, h2, h3⟩ := h.newton x t hne
  refine ⟨h1, h2, ?_⟩
  rw [h3]
  by_cases hp : 0 < x - w * t
  · rw [if_pos hp, if_pos ((ha.intact_iff hw x t).mpr hp)]
  · rw [if_neg hp, if_neg (fun hi => hp ((ha.intact_iff hw x t).mp hi))]

end LatticeFracture

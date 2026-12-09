/-
# Hellan's field on the lattice

Sampling Hellan's continuum solution at the lattice sites, `uₙ(t) = u(a n, t)`, gives a
motion of the chain that satisfies Newton's equations *exactly*, for *any* pair potential,
at every atom whose two neighbours lie in the same uniform region as the atom itself:
there the two adjacent bonds are stretched equally, so the net force vanishes, and the
atom moves with constant velocity.

The lattice equations are therefore violated only at the few atoms next to the unloading
front and next to the crack tip.  What the lattice does there (dispersion of the front,
radiation of lattice waves from the tip) is exactly the part of the atomistic problem
that the continuum solution idealises; see the README for what is and is not proved.
-/
import LatticeFracture.Fracture.Hellan
import LatticeFracture.Atomistic.Potential

namespace LatticeFracture

open Filter Topology

variable {ε₀ c v a t : ℝ} {n : ℤ}

/-- Far region: the two bonds of atom `n` carry the same force. -/
theorem hellan_netForce_far (P : PairPotential) (ha : 0 < a)
    (h : a * ((n + 1 : ℤ) : ℝ) ≤ -(c * t)) :
    P.force (hellanField ε₀ c v (a * ((n + 1 : ℤ) : ℝ)) t - hellanField ε₀ c v (a * (n : ℝ)) t)
      - P.force (hellanField ε₀ c v (a * (n : ℝ)) t
          - hellanField ε₀ c v (a * ((n - 1 : ℤ) : ℝ)) t) = 0 := by
  have h' : a * (n : ℝ) + a ≤ -(c * t) := by push_cast at h; linarith
  have hn : a * (n : ℝ) ≤ -(c * t) := by linarith
  have hm : a * ((n - 1 : ℤ) : ℝ) ≤ -(c * t) := by push_cast; linarith
  rw [hellanField_far h, hellanField_far hn, hellanField_far hm]
  have e : ε₀ * (a * ((n + 1 : ℤ) : ℝ)) - ε₀ * (a * (n : ℝ))
      = ε₀ * (a * (n : ℝ)) - ε₀ * (a * ((n - 1 : ℤ) : ℝ)) := by
    push_cast; ring
  rw [e, sub_self]

/-- Region between the unloading front and the tip: the two bonds of atom `n` carry the
same force. -/
theorem hellan_netForce_mid (P : PairPotential) (ha : 0 < a)
    (h₁ : -(c * t) < a * ((n - 1 : ℤ) : ℝ)) (h₂ : a * ((n + 1 : ℤ) : ℝ) ≤ v * t) :
    P.force (hellanField ε₀ c v (a * ((n + 1 : ℤ) : ℝ)) t - hellanField ε₀ c v (a * (n : ℝ)) t)
      - P.force (hellanField ε₀ c v (a * (n : ℝ)) t
          - hellanField ε₀ c v (a * ((n - 1 : ℤ) : ℝ)) t) = 0 := by
  have h₁' : -(c * t) < a * (n : ℝ) - a := by push_cast at h₁; linarith
  have h₂' : a * (n : ℝ) + a ≤ v * t := by push_cast at h₂; linarith
  have hp : -(c * t) < a * ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hn₁ : -(c * t) < a * (n : ℝ) := by linarith
  have hn₂ : a * (n : ℝ) ≤ v * t := by linarith
  have hm : a * ((n - 1 : ℤ) : ℝ) ≤ v * t := by push_cast; linarith
  rw [hellanField_mid hp h₂, hellanField_mid hn₁ hn₂, hellanField_mid h₁ hm]
  have e : tipStrain ε₀ c v * (a * ((n + 1 : ℤ) : ℝ) - v * t)
        - tipStrain ε₀ c v * (a * (n : ℝ) - v * t)
      = tipStrain ε₀ c v * (a * (n : ℝ) - v * t)
        - tipStrain ε₀ c v * (a * ((n - 1 : ℤ) : ℝ) - v * t) := by
    push_cast; ring
  rw [e, sub_self]

/-- **Newton's equation holds exactly behind the tip.**  For any pair potential and any
mass, an atom whose neighbours both lie strictly between the unloading front and the tip
has a velocity `w` near time `t` whose rate of change is the net bond force over the mass. -/
theorem hellan_newton_mid (P : PairPotential) (m : ℝ) (ha : 0 < a)
    (h₁ : -(c * t) < a * ((n - 1 : ℤ) : ℝ)) (h₂ : a * ((n + 1 : ℤ) : ℝ) < v * t) :
    ∃ w : ℝ → ℝ,
      (∀ᶠ s in 𝓝 t, HasDerivAt (fun r => hellanField ε₀ c v (a * (n : ℝ)) r) (w s) s) ∧
      HasDerivAt w
        ((P.force (hellanField ε₀ c v (a * ((n + 1 : ℤ) : ℝ)) t
              - hellanField ε₀ c v (a * (n : ℝ)) t)
            - P.force (hellanField ε₀ c v (a * (n : ℝ)) t
              - hellanField ε₀ c v (a * ((n - 1 : ℤ) : ℝ)) t)) / m) t := by
  have h₁' : -(c * t) < a * (n : ℝ) := by push_cast at h₁; linarith
  have h₂' : a * (n : ℝ) < v * t := by push_cast at h₂; linarith
  refine ⟨fun _ => -(v * tipStrain ε₀ c v), ?_, ?_⟩
  · have hc1 : Continuous fun s : ℝ => -(c * s) := by fun_prop
    have hc2 : Continuous fun s : ℝ => v * s := by fun_prop
    filter_upwards [(hc1.tendsto t).eventually_lt_const h₁',
      (hc2.tendsto t).eventually_const_lt h₂'] with s hs1 hs2
    exact hellanField_mid_velocity hs1 hs2
  · rw [hellan_netForce_mid P ha h₁ h₂.le, zero_div]
    exact hasDerivAt_const t _

/-- **Newton's equation holds exactly ahead of the unloading front.** -/
theorem hellan_newton_far (P : PairPotential) (m : ℝ) (ha : 0 < a)
    (h : a * ((n + 1 : ℤ) : ℝ) < -(c * t)) :
    ∃ w : ℝ → ℝ,
      (∀ᶠ s in 𝓝 t, HasDerivAt (fun r => hellanField ε₀ c v (a * (n : ℝ)) r) (w s) s) ∧
      HasDerivAt w
        ((P.force (hellanField ε₀ c v (a * ((n + 1 : ℤ) : ℝ)) t
              - hellanField ε₀ c v (a * (n : ℝ)) t)
            - P.force (hellanField ε₀ c v (a * (n : ℝ)) t
              - hellanField ε₀ c v (a * ((n - 1 : ℤ) : ℝ)) t)) / m) t := by
  have h' : a * (n : ℝ) < -(c * t) := by push_cast at h; linarith
  refine ⟨fun _ => 0, ?_, ?_⟩
  · have hc1 : Continuous fun s : ℝ => -(c * s) := by fun_prop
    filter_upwards [(hc1.tendsto t).eventually_const_lt h'] with s hs
    exact hellanField_far_velocity hs
  · rw [hellan_netForce_far P ha h.le, zero_div]
    exact hasDerivAt_const t _

end LatticeFracture

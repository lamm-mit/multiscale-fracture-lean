/-
# Supersonic crack from a self-consistent force

Bilinear chain: stiffness `k` for bond stretch below `d_on`, `k₁ < k` above, glue `k_p`
ahead of the tip, no viscosity, crack speed with `k₁ < m w² < k` (faster than the soft sound
speed, slower than the stiff one).

`supersonic_crack_of_self_consistent_force`: let `f` be a bounded force with compact support
and let `Y` be the forced solution of the supersonic tip problem for `f` (soft chain behind
the tip, stiff glued chain ahead).  **If `f` equals the correction force of the bilinear law
evaluated on `Re Y`** (self-consistency), then `Re Y` is a steady crack of the bilinear
lattice.

The hypothesis is the only thing not proved here: existence of a self-consistent force.  It
contains both the solvability of the linear problem between the tip and the point where the
bonds cross `d_on`, and the sign pattern of the bond strains (the correction force vanishes
far behind only if the wake bonds stay beyond `d_on`, and far ahead only if they stay
below).  The simulation at the book's parameters indicates that it holds.
-/
import LatticeFracture.WienerHopf.SuperBounds
import LatticeFracture.WienerHopf.ViscAssembly
import LatticeFracture.WienerHopf.BilinearForcing

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Without viscosity a steady viscous crack is a steady crack of the lattice. -/
theorem SteadyViscousCrack.toNonlinear {P : PairPotential} {m kp w : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : SteadyViscousCrack P m kp w 0 U U1 U2) : SteadyNonlinearCrack P m kp w U U1 U2 := by
  refine ⟨h.deriv, h.deriv2, h.cont1, fun η hη => ?_, fun η hη => ?_⟩
  · have := h.free η hη
    simpa [viscTension] using this
  · have := h.bonded η hη
    simpa [viscTension] using this

set_option maxHeartbeats 1000000 in
/-- **Supersonic crack from a self-consistent force.** -/
theorem supersonic_crack_of_self_consistent_force {m kp w k k₁ ζ₁ s Bt q0 don : ℝ}
    {Lp Lm : ℂ → ℂ} (W : SupWH k k₁ (m * w ^ 2) kp ζ₁ s Bt q0 Lp Lm) (hK : k₁ ≤ k)
    (hdon : 0 ≤ don) {f : ℝ → ℂ} {ℓ Mf : ℝ} (h : CForce f ℓ Mf) {S : Set ℝ} (hS : S.Finite)
    (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η)
    (hself : ∀ η : ℝ, f η = ((corrF (k - k₁) don (fun x =>
      (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re) η : ℝ) : ℂ)) :
    ∃ U2 : ℝ → ℝ, SteadyNonlinearCrack (biharmonic k k₁ don hdon) m kp w
      (fun η => (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f η).re)
      (fun η => (GY1c k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f η).re)
      U2 := by
  have M := W.tipSolver hK
  have e : k₁ + (k - k₁) = k := by ring
  have A := visc_assembly (m := m) (kp := kp) (w := w) (ν := 0) (k := k₁) (κ := k - k₁)
    (don := don) hdon W.hb.ne'
    (Uc := GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f)
    (U1c := GY1c k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f)
    (f := corrF (k - k₁) don (fun x =>
      (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re))
    hS (fun η => M.Yc_hasDerivAt h hS hc η) (M.Y1c_continuous h hS hc)
    (fun η hη h0 h1 h2 => (M.Y1c_hasDerivAt h hS hc hη h0 h1 h2).congr_deriv (by
      rw [← hself η, zero_mul]))
    (fun η => rfl)
  rw [e] at A
  exact ⟨_, A.toNonlinear⟩

end LatticeFracture

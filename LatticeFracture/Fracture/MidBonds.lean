/-
# Bonds one spacing right of the window

`AffSol.mid_bonds`: where the strain slope condition holds, the strain is non-increasing, so
the bonds whose left end lies between one and two spacings right of the crossing position are
stretched at most as much as the last window bond.
-/
import LatticeFracture.Fracture.EnergyAffine
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace LatticeFracture

open Set

/-- **Strain is non-increasing where the slope condition holds.** -/
theorem AffSol.mid_bonds {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1)
    (hpw : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0)
    (hw : U (ηs + 1 + 1) - U (ηs + 1) ≤ d) :
    ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U (s + 1) - U s ≤ d := by
  have hd : ∀ x, HasDerivAt (fun y => U (y + 1) - U y) (U1 (x + 1) - U1 x) x :=
    fun x => ((h.deriv (x + 1)).comp_add_const x 1).sub (h.deriv x)
  have anti : AntitoneOn (fun y => U (y + 1) - U y) (Icc (ηs + 1) (ηs + 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (ηs + 1) (ηs + 2))
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x).deriv]
        rw [interior_Icc] at hx
        exact hpw x hx.1.le hx.2.le)
  intro s h1 h2
  have := anti (left_mem_Icc.mpr (by linarith)) ⟨h1, h2⟩ h1
  beta_reduce at this
  linarith

end LatticeFracture

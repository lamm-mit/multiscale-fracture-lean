/-
# Admissibility from positivity of the transform ahead of the tip

For a steady lattice crack with tip stretch `U 0 = -r`, `r ≠ 0`: if the one-sided transform
of the profile ahead of the tip, normalised by the tip value, has nonnegative and integrable
real part on the real axis, the crack is admissible: every substrate spring ahead of the tip
is stretched strictly less than the tip spring.

The hypothesis is a property of the transform of the solution; it is not proved here for
the constructed solution.  See README, "What is NOT proved".
-/
import LatticeFracture.WienerHopf.PosDef
import LatticeFracture.WienerHopf.AdmissibleFar

namespace LatticeFracture

open Complex MeasureTheory Set

variable {k m kp w r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}

theorem LatticeCrackSolution.admissible_of_transform
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hr : r ≠ 0)
    (hpos : ∀ x : ℝ, 0 ≤ (lap (fun s => ((-r * U s : ℝ) : ℂ)) x).re)
    (hint : Integrable fun x : ℝ => (lap (fun s => ((-r * U s : ℝ) : ℂ)) x).re) :
    Admissible |r| U where
  tip := by rw [h.tip, abs_neg]
  ahead η hη := by
    have hc : Continuous fun s => -r * U s :=
      continuous_const.mul (continuous_iff_continuousAt.mpr fun s => (h.crack.deriv s).continuousAt)
    have hb : ∀ s, 0 ≤ s → |-r * U s| ≤ (|r| * C) * Real.exp (-δ * s) := fun s hs => by
      rw [abs_mul, abs_neg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.ahead s hs).1 (abs_nonneg r)
    have h0 : 0 < -r * U 0 := by
      rw [h.tip]
      have := mul_self_pos.mpr hr
      linarith
    have key := abs_lt_of_re_lap_nonneg (u := fun s => -r * U s) hc h.δ_pos hb hpos hint h0 η hη
    beta_reduce at key
    rw [h.tip, abs_mul, abs_neg] at key
    have hr' : 0 < |r| := abs_pos.mpr hr
    have e : -r * -r = |r| * |r| := by rw [abs_mul_abs_self]; ring
    rw [e] at key
    exact lt_of_mul_lt_mul_left key hr'.le

end LatticeFracture

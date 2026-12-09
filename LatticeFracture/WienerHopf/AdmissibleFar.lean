/-
# Admissibility can only fail on a bounded interval ahead of the tip

For any lattice crack solution with tip stretch `r ≠ 0`, the substrate springs far enough
ahead of the tip are below the snapping stretch: there is `η₀` with `|U η| < |r|` for all
`η > η₀` (`LatticeCrackSolution.admissible_far`).  So admissibility of the steady crack is a
statement about the bounded interval `(0, η₀]` only
(`LatticeCrackSolution.admissible_of_interval`).

Whether it holds on that interval is not proved.
-/
import LatticeFracture.WienerHopf.Existence
import LatticeFracture.Atomistic.Admissible

namespace LatticeFracture

variable {k m kp w r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}

/-- Far enough ahead of the tip every substrate spring is below the snapping stretch. -/
theorem LatticeCrackSolution.admissible_far
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hr : r ≠ 0) :
    ∃ η₀ : ℝ, 0 ≤ η₀ ∧ ∀ η, η₀ < η → |U η| < |r| := by
  have hδ := h.δ_pos
  have hr' : 0 < |r| := abs_pos.mpr hr
  set L : ℝ := Real.log ((|C| + 1) / |r|) with hL
  refine ⟨max 0 (L / δ), le_max_left _ _, fun η hη => ?_⟩
  have hη0 : 0 ≤ η := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hη)
  have hη1 : L / δ < η := lt_of_le_of_lt (le_max_right _ _) hη
  have h1 := (h.ahead η hη0).1
  have h2 : C * Real.exp (-δ * η) ≤ |C| * Real.exp (-δ * η) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)
  have h3 : (|C| + 1) * Real.exp (-δ * η) < |r| := by
    have hlt : L < δ * η := by
      rw [div_lt_iff₀ hδ] at hη1; linarith
    have hpos : 0 < (|C| + 1) / |r| := by positivity
    have he : Real.exp (-δ * η) < Real.exp (-L) := Real.exp_lt_exp.mpr (by linarith)
    have hLe : Real.exp (-L) = |r| / (|C| + 1) := by
      rw [Real.exp_neg, hL, Real.exp_log hpos, inv_div]
    rw [hLe] at he
    have hc1 : 0 < |C| + 1 := by positivity
    calc (|C| + 1) * Real.exp (-δ * η) < (|C| + 1) * (|r| / (|C| + 1)) :=
          mul_lt_mul_of_pos_left he hc1
      _ = |r| := by field_simp
  have h4 : |C| * Real.exp (-δ * η) ≤ (|C| + 1) * Real.exp (-δ * η) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  linarith

/-- **Admissibility is a condition on a bounded interval.**  If the springs on `(0, η₀]`
are below the snapping stretch, with `η₀` from `admissible_far`, the steady crack is
admissible. -/
theorem LatticeCrackSolution.admissible_of_interval
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {η₀ : ℝ}
    (hfar : ∀ η, η₀ < η → |U η| < |r|) (hnear : ∀ η, 0 < η → η ≤ η₀ → |U η| < |r|) :
    Admissible |r| U where
  tip := by rw [h.tip, abs_neg]
  ahead η hη := by
    rcases le_or_gt η η₀ with hle | hgt
    · exact hnear η hη hle
    · exact hfar η hgt

end LatticeFracture

/-
# The slope condition from a free-body cut

For `s` on the first stiff spacing `[ηs + 1, ηs + 2]` the strain slope `U1 (s + 1) - U1 s` is the
total force on the piece of chain between `s` and `s + 1`, divided by `b`
(`AffSol.slope_cut_identity`): the stiff bonds crossing the two cuts and the glue ahead of the tip.
The bonds crossing the left cut that belong to the window are only bounded from below
(`AffSol.slope_cut`); everything else is an integral of the displacement right of the window,
which may reach ahead of the tip.  No restriction on the position of the tip.
-/
import LatticeFracture.Fracture.StiffSlope

namespace LatticeFracture

open Set Filter Topology MeasureTheory

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- **Free-body identity**: the strain slope right of the window is the force on one spacing. -/
theorem AffSol.slope_cut_identity (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) {s : ℝ}
    (h1 : ηs + 1 ≤ s) :
    b * (U1 (s + 1) - U1 s) = ∫ x in s..(s + 1), stiffRhs k kp U x := by
  have hint : IntervalIntegrable (fun t => stiffRhs k kp U t / b) volume s (s + 1) :=
    (stiffRhs_integrable h.cont k kp s (s + 1)).div_const b
  have key := integral_eq_of_hasDerivAt_off_countable U1 (fun t => stiffRhs k kp U t / b)
    (a := s) (b := s + 1) h.count h.cont1.continuousOn
    (fun t ht => by
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
      have e1 := h.deriv2 t ht.2
      rw [rhsA_eq_stiffRhs k k₁ kp ηs d U (by linarith [ht.1.1])] at e1
      exact e1) hint
  rw [← key, intervalIntegral.integral_div]
  field_simp

/-- The force on one spacing in integrals of the displacement. -/
theorem stiffRhs_integral {D : ℝ → ℝ} (hc : Continuous D) (k kp s : ℝ) :
    ∫ x in s..(s + 1), stiffRhs k kp D x
      = k * ((∫ x in (s + 1)..(s + 2), D x) - 2 * (∫ x in s..(s + 1), D x)
          + ∫ x in (s - 1)..s, D x)
        - kp * ∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then D x else 0) := by
  have c1 : Continuous fun x : ℝ => D (x + 1) := by fun_prop
  have c2 : Continuous fun x : ℝ => D (x - 1) := by fun_prop
  have i3 : IntervalIntegrable (fun x => if x ∈ Ioi (0 : ℝ) then D x else 0) volume s (s + 1) :=
    intervalIntegrable_ite hc measurableSet_Ioi s (s + 1)
  have e1 : ∫ x in s..(s + 1), D (x + 1) = ∫ x in (s + 1)..(s + 2), D x := by
    rw [intervalIntegral.integral_comp_add_right (fun x => D x) 1]
    congr 1; ring
  have e2 : ∫ x in s..(s + 1), D (x - 1) = ∫ x in (s - 1)..s, D x := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => D x) 1]
    congr 1; ring
  have e3 : ∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then kp * D x else 0)
      = kp * ∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then D x else 0) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    split_ifs <;> ring
  have i4 : IntervalIntegrable (fun x => if x ∈ Ioi (0 : ℝ) then kp * D x else 0) volume s (s + 1) :=
    intervalIntegrable_ite (by fun_prop) measurableSet_Ioi s (s + 1)
  have hsplit : ∫ x in s..(s + 1), stiffRhs k kp D x
      = k * ((∫ x in s..(s + 1), D (x + 1)) - 2 * (∫ x in s..(s + 1), D x)
          + ∫ x in s..(s + 1), D (x - 1))
        - ∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then kp * D x else 0) := by
    unfold stiffRhs
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ => k * (D (x + 1) - 2 * D x + D (x - 1))).intervalIntegrable _ _)
      i4, intervalIntegral.integral_const_mul]
    have q1 : ∫ x in s..(s + 1), (D (x + 1) - 2 * D x + D (x - 1))
        = (∫ x in s..(s + 1), (D (x + 1) - 2 * D x)) + ∫ x in s..(s + 1), D (x - 1) :=
      intervalIntegral.integral_add
        ((c1.sub (continuous_const.mul hc)).intervalIntegrable _ _) (c2.intervalIntegrable _ _)
    have q2 : ∫ x in s..(s + 1), (D (x + 1) - 2 * D x)
        = (∫ x in s..(s + 1), D (x + 1)) - ∫ x in s..(s + 1), 2 * D x :=
      intervalIntegral.integral_sub (c1.intervalIntegrable _ _)
        ((continuous_const.mul hc).intervalIntegrable _ _)
    rw [q1, q2, intervalIntegral.integral_const_mul]
  rw [hsplit, e1, e2, e3]

/-- **The slope condition from the free-body cut.**  `wL` bounds the strain of the window bonds
from below. -/
theorem AffSol.slope_cut (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k) (hb : 0 < b)
    {s wL : ℝ} (h1 : ηs + 1 ≤ s) (h2 : s ≤ ηs + 2)
    (hw : ∀ t, ηs ≤ t → t ≤ ηs + 1 → wL ≤ U (t + 1) - U t)
    (hcond : k * ((∫ x in (s + 1)..(s + 2), U x) - 2 * (∫ x in s..(s + 1), U x)
          + (∫ x in (ηs + 1)..(ηs + 2), U x) - (ηs + 2 - s) * wL)
        - kp * (∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then U x else 0)) ≤ 0) :
    U1 (s + 1) - U1 s ≤ 0 := by
  have hc := h.cont
  have hc1 : Continuous fun x : ℝ => U (x + 1) := by fun_prop
  have key := h.slope_cut_identity hb.ne' h1
  rw [stiffRhs_integral hc] at key
  have ii : ∀ u v : ℝ, IntervalIntegrable U volume u v := fun u v => hc.intervalIntegrable u v
  have e1 : ∫ x in (s - 1)..s, U x
      = (∫ x in (s - 1)..(ηs + 1), U x) + ∫ x in (ηs + 1)..s, U x :=
    (intervalIntegral.integral_add_adjacent_intervals (ii _ _) (ii _ _)).symm
  have e2 : ∫ x in (ηs + 1)..(ηs + 2), U x
      = (∫ x in (ηs + 1)..s, U x) + ∫ x in s..(ηs + 2), U x :=
    (intervalIntegral.integral_add_adjacent_intervals (ii _ _) (ii _ _)).symm
  have w1 : ∫ x in (s - 1)..(ηs + 1), U x
      ≤ (∫ x in s..(ηs + 2), U x) - (ηs + 2 - s) * wL := by
    have hcw : Continuous fun x : ℝ => U (x + 1) - wL := hc1.sub continuous_const
    have m := intervalIntegral.integral_mono_on (μ := volume) (a := s - 1) (b := ηs + 1)
      (by linarith) (ii _ _) (hcw.intervalIntegrable _ _)
      (fun t ht => by
        have := hw t (by linarith [ht.1]) ht.2
        show U t ≤ U (t + 1) - wL
        linarith)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (by simp),
      intervalIntegral.integral_const,
      intervalIntegral.integral_comp_add_right (fun x => U x) 1] at m
    refine m.trans (le_of_eq ?_)
    rw [show s - 1 + 1 = s by ring, show ηs + 1 + 1 = ηs + 2 by ring]
    simp only [smul_eq_mul]
    ring
  have hle : b * (U1 (s + 1) - U1 s) ≤ 0 := by
    rw [key]
    have := mul_le_mul_of_nonneg_left w1 hk
    nlinarith [this]
  have := nonpos_of_mul_nonpos_right hle hb
  linarith

end LatticeFracture

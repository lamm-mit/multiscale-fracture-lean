/-
# Green's identity for the stiff chain right of the window

For a function `D` that solves the stiff chain (with glue ahead of the tip) right of `p`, and a
test function `ψ` vanishing to second order at `q`, the data `D(p), D'(p)` are given by the
moment of `D` over the spacing behind `p` with weight `ψ(s + 1)` and by integrals of `D` over
`[p, q + 1]`.  Applied to the difference between a solution and a multiple of the harmonic
crack, the integrals over `[p, q + 1]` are small.
-/
import LatticeFracture.Fracture.WindowOsc

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

/-- **Green's identity for the stiff chain** on `[p, q]`, test function vanishing to second
order at `q`. -/
theorem stiff_green {D D1 ψ ψ1 ψ2 : ℝ → ℝ} {E : Set ℝ} {k kp b p q : ℝ} (hpq : p ≤ q)
    (hb : b ≠ 0) (hD : ∀ x, HasDerivAt D (D1 x) x) (hD1 : Continuous D1) (hE : E.Countable)
    (hD2 : ∀ x, x ∉ E → p < x → HasDerivAt D1 (stiffRhs k kp D x / b) x)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : Continuous ψ2) (hq : ψ q = 0) (hq1 : ψ1 q = 0) :
    k * ∫ s in (p - 1)..p, ψ (s + 1) * D s
      = b * (D p * ψ1 p - D1 p * ψ p)
        + ((b * ∫ s in p..q, D s * ψ2 s) - (k * ∫ s in (p + 1)..(q + 1), ψ (s - 1) * D s)
          + (2 * k * ∫ s in p..q, ψ s * D s) - (k * ∫ s in p..(q - 1), ψ (s + 1) * D s)
          + ∫ s in p..q, ψ s * (if s ∈ Ioi (0 : ℝ) then kp * D s else 0)) := by
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).continuousAt
  have hgi : IntervalIntegrable (fun t => stiffRhs k kp D t / b) volume p q :=
    (stiffRhs_integrable hc k kp p q).div_const b
  have key := green_interval hpq hD hD1 hE (fun x hx h1 _ => hD2 x hx h1) hgi hψ hψ1 hψ2
  rw [hq, hq1] at key
  simp only [mul_zero, sub_zero, zero_sub] at key
  -- pieces
  have i1 : IntervalIntegrable (fun s => D s * ψ2 s) volume p q :=
    (hc.mul hψ2).intervalIntegrable _ _
  have c2 : Continuous fun s : ℝ => ψ s * (k * (D (s + 1) - 2 * D s + D (s - 1))) := by fun_prop
  have i3 : IntervalIntegrable (fun s => ψ s * (if s ∈ Ioi (0 : ℝ) then kp * D s else 0))
      volume p q :=
    (intervalIntegrable_ite (by fun_prop : Continuous fun x : ℝ => kp * D x)
      measurableSet_Ioi p q).continuousOn_mul hψc.continuousOn
  have e1 : ∫ s in p..q, ψ s * D (s + 1) = ∫ s in (p + 1)..(q + 1), ψ (s - 1) * D s := by
    have := intervalIntegral.integral_comp_add_right (a := p) (b := q)
      (fun s : ℝ => ψ (s - 1) * D s) 1
    simpa using this
  have e2 : ∫ s in p..q, ψ s * D (s - 1)
      = (∫ s in (p - 1)..p, ψ (s + 1) * D s) + ∫ s in p..(q - 1), ψ (s + 1) * D s := by
    have := intervalIntegral.integral_comp_sub_right (a := p) (b := q)
      (fun s : ℝ => ψ (s + 1) * D s) 1
    simp only [sub_add_cancel] at this
    rw [this]
    have cc : Continuous fun s : ℝ => ψ (s + 1) * D s := by fun_prop
    exact (intervalIntegral.integral_add_adjacent_intervals (cc.intervalIntegrable _ _)
      (cc.intervalIntegrable _ _)).symm
  have split : ∫ s in p..q, ψ s * stiffRhs k kp D s
      = k * (∫ s in p..q, ψ s * D (s + 1)) - 2 * k * (∫ s in p..q, ψ s * D s)
        + k * (∫ s in p..q, ψ s * D (s - 1))
        - ∫ s in p..q, ψ s * (if s ∈ Ioi (0 : ℝ) then kp * D s else 0) := by
    have ca : Continuous fun s : ℝ => ψ s * D (s + 1) := by fun_prop
    have cb : Continuous fun s : ℝ => ψ s * D s := by fun_prop
    have cd : Continuous fun s : ℝ => ψ s * D (s - 1) := by fun_prop
    have ia : IntervalIntegrable (fun s => k * (ψ s * D (s + 1))) volume p q :=
      (ca.const_mul k).intervalIntegrable _ _
    have ib : IntervalIntegrable (fun s => 2 * k * (ψ s * D s)) volume p q :=
      (cb.const_mul (2 * k)).intervalIntegrable _ _
    have id' : IntervalIntegrable (fun s => k * (ψ s * D (s - 1))) volume p q :=
      (cd.const_mul k).intervalIntegrable _ _
    have h1 : ∫ s in p..q, ψ s * stiffRhs k kp D s
        = ∫ s in p..q, ((k * (ψ s * D (s + 1)) - 2 * k * (ψ s * D s)
            + k * (ψ s * D (s - 1)))
            - ψ s * (if s ∈ Ioi (0 : ℝ) then kp * D s else 0)) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      show _ = _
      unfold stiffRhs
      ring
    rw [h1, intervalIntegral.integral_sub ((ia.sub ib).add id') i3,
      intervalIntegral.integral_add (ia.sub ib) id', intervalIntegral.integral_sub ia ib,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have kk : ∫ s in p..q, (D s * ψ2 s - ψ s * (stiffRhs k kp D s / b))
      = (∫ s in p..q, D s * ψ2 s) - (∫ s in p..q, ψ s * stiffRhs k kp D s) / b := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub i1]
    · refine intervalIntegral.integral_congr fun s _ => ?_
      show _ = _
      ring
    · exact ((stiffRhs_integrable hc k kp p q).continuousOn_mul hψc.continuousOn).div_const b
  rw [kk] at key
  have key2 : ∫ s in p..q, ψ s * stiffRhs k kp D s
      = b * (∫ s in p..q, D s * ψ2 s) + b * (D p * ψ1 p - D1 p * ψ p) := by
    field_simp at key
    linarith
  rw [split, e1, e2] at key2
  linarith

end LatticeFracture

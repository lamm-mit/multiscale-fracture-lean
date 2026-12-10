/-
# Size of the remainder right of the window, and positivity of window companions
-/
import LatticeFracture.Fracture.WindowElim

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

/-- **The remainder is small with the difference**: a uniform bound `δ` of `D` on `[p, q + 1]`
and bounds of the test function and its second derivative on `[p, q]`. -/
theorem greenRem_abs_le {k kp b p q δ M0 M2 : ℝ} {ψ ψ2 D : ℝ → ℝ} (hk : 0 ≤ k) (hkp : 0 ≤ kp)
    (hb : 0 ≤ b) (hpq : p + 1 ≤ q) (hM0 : 0 ≤ M0)
    (hD : ∀ x, p ≤ x → x ≤ q + 1 → |D x| ≤ δ)
    (h0 : ∀ x, p ≤ x → x ≤ q → |ψ x| ≤ M0) (h2 : ∀ x, p ≤ x → x ≤ q → |ψ2 x| ≤ M2) :
    |greenRem k kp b p q ψ ψ2 D| ≤ δ * (q - p) * (b * M2 + (4 * k + kp) * M0) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hD p le_rfl (by linarith))
  have hM2 : 0 ≤ M2 := (abs_nonneg _).trans (h2 p le_rfl (by linarith))
  have t1 : |∫ s in p..q, D s * ψ2 s| ≤ δ * M2 * |q - p| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hD x hx.1.le (by linarith [hx.2])) (h2 x hx.1.le hx.2) (abs_nonneg _) hδ
  have t2 : |∫ s in (p + 1)..(q + 1), ψ (s - 1) * D s| ≤ M0 * δ * |q + 1 - (p + 1)| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (h0 _ (by linarith [hx.1]) (by linarith [hx.2]))
      (hD x (by linarith [hx.1]) hx.2) (abs_nonneg _) hM0
  have t3 : |∫ s in p..q, ψ s * D s| ≤ M0 * δ * |q - p| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (h0 x hx.1.le hx.2) (hD x hx.1.le (by linarith [hx.2])) (abs_nonneg _) hM0
  have t4 : |∫ s in p..(q - 1), ψ (s + 1) * D s| ≤ M0 * δ * |q - 1 - p| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (h0 _ (by linarith [hx.1]) (by linarith [hx.2]))
      (hD x hx.1.le (by linarith [hx.2])) (abs_nonneg _) hM0
  have t5 : |∫ s in p..q, ψ s * (if s ∈ Ioi (0 : ℝ) then kp * D s else 0)|
      ≤ M0 * (kp * δ) * |q - p| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (h0 x hx.1.le hx.2) ?_ (abs_nonneg _) hM0
    split_ifs
    · rw [abs_mul, abs_of_nonneg hkp]
      exact mul_le_mul_of_nonneg_left (hD x hx.1.le (by linarith [hx.2])) hkp
    · simpa using mul_nonneg hkp hδ
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ q - p)] at t1 t3 t5
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ q + 1 - (p + 1))] at t2
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ q - 1 - p)] at t4
  have t4' : |∫ s in p..(q - 1), ψ (s + 1) * D s| ≤ M0 * δ * (q - p) :=
    t4.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM0 hδ))
  unfold greenRem
  have a1 := abs_le.mp t1
  have a2 := abs_le.mp t2
  have a3 := abs_le.mp t3
  have a4 := abs_le.mp t4'
  have a5 := abs_le.mp t5
  have b1 := mul_le_mul_of_nonneg_left a1.1 hb
  have b1' := mul_le_mul_of_nonneg_left a1.2 hb
  have b2 := mul_le_mul_of_nonneg_left a2.1 hk
  have b2' := mul_le_mul_of_nonneg_left a2.2 hk
  have b3 := mul_le_mul_of_nonneg_left a3.1 hk
  have b3' := mul_le_mul_of_nonneg_left a3.2 hk
  have b4 := mul_le_mul_of_nonneg_left a4.1 hk
  have b4' := mul_le_mul_of_nonneg_left a4.2 hk
  rw [abs_le]
  constructor <;> nlinarith [a5.1, a5.2]

/-- **A driven oscillator starting at rest stays on the side of its drive** for half a
period: `v'' + ω² v = f ≥ 0` on `[a, x]`, `v = v' = 0` at `a`, `ω (x - a) ≤ π` give
`v x ≥ 0`. -/
theorem osc_nonneg {v v1 v2 : ℝ → ℝ} {a x ω : ℝ} (hω : 0 < ω) (hax : a ≤ x)
    (hx : ω * (x - a) ≤ π)
    (hv : ∀ t, HasDerivAt v (v1 t) t) (hv1 : ∀ t, HasDerivAt v1 (v2 t) t)
    (hv0 : v a = 0) (hv10 : v1 a = 0)
    (hf : ∀ t, a ≤ t → t ≤ x → 0 ≤ v2 t + ω ^ 2 * v t) : 0 ≤ v x := by
  have hG : ∀ t, HasDerivAt (fun t => v1 t * sin (ω * (x - t)) + ω * v t * cos (ω * (x - t)))
      ((v2 t + ω ^ 2 * v t) * sin (ω * (x - t))) t := by
    intro t
    have h0 : HasDerivAt (fun s : ℝ => ω * (x - s)) (-ω) t := by
      simpa using ((hasDerivAt_id t).const_sub x).const_mul ω
    have hs : HasDerivAt (fun s : ℝ => sin (ω * (x - s))) (cos (ω * (x - t)) * -ω) t :=
      (hasDerivAt_sin _).comp t h0
    have hc : HasDerivAt (fun s : ℝ => cos (ω * (x - s))) (-sin (ω * (x - t)) * -ω) t :=
      (hasDerivAt_cos _).comp t h0
    have := ((hv1 t).mul hs).add (((hv t).const_mul ω).mul hc)
    convert this using 1
    ring
  have hmono : MonotoneOn
      (fun t => v1 t * sin (ω * (x - t)) + ω * v t * cos (ω * (x - t))) (Icc a x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a x)
      (fun t _ => (hG t).continuousAt.continuousWithinAt)
      (fun t _ => (hG t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hG t).deriv]
    refine mul_nonneg (hf t ht.1.le ht.2.le) (sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · exact mul_nonneg hω.le (by linarith [ht.2])
    · exact le_trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hω.le) hx
  have := hmono (left_mem_Icc.mpr hax) (right_mem_Icc.mpr hax) hax
  simp only [hv0, hv10, sub_self, mul_zero, sin_zero, cos_zero, mul_one, zero_mul, add_zero,
    zero_add] at this
  exact nonneg_of_mul_nonneg_right this hω

/-- **The window relation with one matched test function.**  If the companion `v` of `ψ`
satisfies `k v = b ψ` at the right end of the window, the slope of the difference there drops
out of `AffSol.window_pair`. -/
theorem AffSol.window_single {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) (hηs : ηs ≤ -1)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {ψ ψ1 ψ2 : ℝ → ℝ} {q : ℝ} (hq0 : ηs + 1 ≤ q)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : Continuous ψ2) (hq : ψ q = 0) (hq1 : ψ1 q = 0)
    {v v1 v2 : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v1 x) x) (hv1 : ∀ x, HasDerivAt v1 (v2 x) x)
    (hv2 : Continuous v2) (hv0 : v ηs = 0) (hv10 : v1 ηs = 0)
    (hode : ∀ s, ηs ≤ s → s ≤ ηs + 1 → b * v2 s + k * v s = b * ψ (s + 1))
    (hmatch : k * v (ηs + 1) = b * ψ (ηs + 1)) :
    k * ∫ s in ηs..(ηs + 1), v s * winDrive k k₁ d c U H s
      = b * (U (ηs + 1) - c * H (ηs + 1)) * (b * ψ1 (ηs + 1) - k * v1 (ηs + 1))
        + b * greenRem k kp b (ηs + 1) q ψ ψ2 (fun y => U y - c * H y) := by
  have e0 := h.window_pair hb hηs (c := c) hH hH1 hEH hH2 hq0 hψ hψ1 hψ2 hq hq1 hv hv1 hv2
    hv0 hv10 hode
  unfold winDrive
  linear_combination (-1 : ℝ) * e0 + b * (U1 (ηs + 1) - c * H1 (ηs + 1)) * hmatch

/-- **The remainder for a cubic test function**: the second difference of `ψ` equals `ψ''`, so
the bulk weight is `-(k - b) ψ''`, plus three edge terms and the glue term. -/
theorem greenRem_cubic {k kp b p q : ℝ} {ψ ψ2 D : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ2 : Continuous ψ2) (hD : Continuous D)
    (hcub : ∀ s, ψ (s + 1) - 2 * ψ s + ψ (s - 1) = ψ2 s) :
    greenRem k kp b p q ψ ψ2 D
      = -((k - b) * ∫ s in p..q, D s * ψ2 s) + (k * ∫ s in p..(p + 1), ψ (s - 1) * D s)
        + (k * ∫ s in (q - 1)..q, ψ (s + 1) * D s) - (k * ∫ s in q..(q + 1), ψ (s - 1) * D s)
        + ∫ s in p..q, ψ s * (if s ∈ Ioi (0 : ℝ) then kp * D s else 0) := by
  have cF : Continuous fun s => ψ (s - 1) * D s := by fun_prop
  have cG : Continuous fun s => ψ (s + 1) * D s := by fun_prop
  have iF : ∀ u w : ℝ, IntervalIntegrable (fun s => ψ (s - 1) * D s) volume u w :=
    fun u w => cF.intervalIntegrable u w
  have iG : ∀ u w : ℝ, IntervalIntegrable (fun s => ψ (s + 1) * D s) volume u w :=
    fun u w => cG.intervalIntegrable u w
  have i2 : IntervalIntegrable (fun s => D s * ψ2 s) volume p q :=
    (hD.mul hψ2).intervalIntegrable _ _
  have e1 : 2 * ∫ s in p..q, ψ s * D s
      = (∫ s in p..q, ψ (s + 1) * D s) + (∫ s in p..q, ψ (s - 1) * D s)
        - ∫ s in p..q, D s * ψ2 s := by
    rw [← intervalIntegral.integral_add (iG p q) (iF p q),
      ← intervalIntegral.integral_sub ((iG p q).add (iF p q)) i2,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show _ = _
    rw [← hcub s]
    ring
  have e2 := intervalIntegral.integral_add_adjacent_intervals (iG p (q - 1)) (iG (q - 1) q)
  have e3 := intervalIntegral.integral_add_adjacent_intervals (iF p (p + 1)) (iF (p + 1) q)
  have e4 := intervalIntegral.integral_add_adjacent_intervals (iF (p + 1) q) (iF q (q + 1))
  unfold greenRem
  linear_combination k * e1 - k * e2 - k * e3 + k * e4

end LatticeFracture

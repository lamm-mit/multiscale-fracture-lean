/-
# Slope of the strain on the stiff spacing from values of the displacement

Ahead of the switch bond all bonds are stiff, so the slope of the strain is an integral of the
second difference of the displacement (plus the glue ahead of the tip).  A function `D` that
solves the stiff equation of motion right of `a + 1` and is at most `δ` in size on
`[a, a + 4]` therefore has strain slope at most `(4k + kp) δ / b` on `[a + 1, a + 2]`.
Applied to the difference of a solution and a multiple of the harmonic crack this turns a
bound on values into the hypothesis of the comparison principle; no derivative of the force
response is needed.
-/
import LatticeFracture.Fracture.AffMonotone

namespace LatticeFracture

open Set Filter Topology MeasureTheory

/-- Force of the stiff chain with glue ahead of the tip. -/
noncomputable def stiffRhs (k kp : ℝ) (D : ℝ → ℝ) (x : ℝ) : ℝ :=
  k * (D (x + 1) - 2 * D x + D (x - 1)) - (if x ∈ Ioi (0 : ℝ) then kp * D x else 0)

theorem stiffRhs_integrable {D : ℝ → ℝ} (hc : Continuous D) (k kp u v : ℝ) :
    IntervalIntegrable (stiffRhs k kp D) volume u v := by
  have h1 : Continuous fun x : ℝ => k * (D (x + 1) - 2 * D x + D (x - 1)) := by fun_prop
  have h2 : Continuous fun x : ℝ => kp * D x := by fun_prop
  exact (h1.intervalIntegrable u v).sub (intervalIntegrable_ite h2 measurableSet_Ioi u v)

/-- **Strain slope from values.** -/
theorem stiff_slope_le {D D1 : ℝ → ℝ} {E : Set ℝ} {k kp b a δ : ℝ} (hk : 0 ≤ k) (hkp : 0 ≤ kp)
    (hb : 0 < b) (hD : ∀ x, HasDerivAt D (D1 x) x) (hD1 : Continuous D1) (hE : E.Countable)
    (hD2 : ∀ x, x ∉ E → a + 1 < x → HasDerivAt D1 (stiffRhs k kp D x / b) x)
    (hδ : ∀ x, a ≤ x → x ≤ a + 4 → |D x| ≤ δ) {η : ℝ} (h1 : a + 1 ≤ η) (h2 : η ≤ a + 2) :
    |D1 (η + 1) - D1 η| ≤ (4 * k + kp) * δ / b := by
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hint : IntervalIntegrable (fun t => stiffRhs k kp D t / b) volume η (η + 1) :=
    (stiffRhs_integrable hc k kp η (η + 1)).div_const b
  have key := integral_eq_of_hasDerivAt_off_countable D1 (fun t => stiffRhs k kp D t / b)
    (a := η) (b := η + 1) hE hD1.continuousOn
    (fun t ht => by
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
      exact hD2 t ht.2 (by linarith [ht.1.1])) hint
  rw [← key]
  have hbd : ∀ t ∈ Set.uIoc η (η + 1), ‖stiffRhs k kp D t / b‖ ≤ (4 * k + kp) * δ / b := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have a1 := abs_le.mp (hδ (t + 1) (by linarith [ht.1]) (by linarith [ht.2]))
    have a2 := abs_le.mp (hδ t (by linarith [ht.1]) (by linarith [ht.2]))
    have a3 := abs_le.mp (hδ (t - 1) (by linarith [ht.1]) (by linarith [ht.2]))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hb]
    refine div_le_div_of_nonneg_right ?_ hb.le
    unfold stiffRhs
    rw [abs_le]
    split_ifs
    · constructor <;> nlinarith [mul_le_mul_of_nonneg_left a1.1 hk, mul_le_mul_of_nonneg_left a1.2 hk,
        mul_le_mul_of_nonneg_left a2.1 hk, mul_le_mul_of_nonneg_left a2.2 hk,
        mul_le_mul_of_nonneg_left a3.1 hk, mul_le_mul_of_nonneg_left a3.2 hk,
        mul_le_mul_of_nonneg_left a2.1 hkp, mul_le_mul_of_nonneg_left a2.2 hkp]
    · have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ t (by linarith [ht.1]) (by linarith [ht.2]))
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left a1.1 hk, mul_le_mul_of_nonneg_left a1.2 hk,
        mul_le_mul_of_nonneg_left a2.1 hk, mul_le_mul_of_nonneg_left a2.2 hk,
        mul_le_mul_of_nonneg_left a3.1 hk, mul_le_mul_of_nonneg_left a3.2 hk,
        mul_nonneg hkp hδ0]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at this
  simpa using this

theorem stiffRhs_sub_mul (k kp c : ℝ) (U H : ℝ → ℝ) (x : ℝ) :
    stiffRhs k kp (fun y => U y - c * H y) x = stiffRhs k kp U x - c * stiffRhs k kp H x := by
  unfold stiffRhs
  split_ifs <;> ring

theorem rhsA_eq_stiffRhs (k k₁ kp ηs d : ℝ) (U : ℝ → ℝ) {x : ℝ} (hx : ηs + 1 < x) :
    rhsA k k₁ kp ηs d U x = stiffRhs k kp U x := by
  unfold rhsA rhsS kapS stiffRhs
  simp only [if_pos (by linarith : ηs ≤ x), if_pos (by linarith : ηs ≤ x - 1)]
  by_cases h0 : 0 < x
  · rw [if_pos h0, if_pos (show x ∈ Ioi (0 : ℝ) from h0)]; ring
  · rw [if_neg h0, if_neg (show x ∉ Ioi (0 : ℝ) from h0)]; ring

/-- **Strain slope of a solution on the stiff spacing ahead of the switch bond**, compared
with a multiple of a reference solution `H` of the stiff chain. -/
theorem AffSol.stiff_slope {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k) (hkp : 0 ≤ kp) (hb : 0 < b)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c δ : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs + 1 < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    (hδ : ∀ x, ηs ≤ x → x ≤ ηs + 4 → |U x - c * H x| ≤ δ) {η : ℝ} (h1 : ηs + 1 ≤ η)
    (h2 : η ≤ ηs + 2) :
    |(U1 (η + 1) - U1 η) - c * (H1 (η + 1) - H1 η)| ≤ (4 * k + kp) * δ / b := by
  have key := stiff_slope_le (D := fun y => U y - c * H y) (D1 := fun y => U1 y - c * H1 y)
    (E := E ∪ EH) hk hkp hb (fun x => (h.deriv x).sub ((hH x).const_mul c))
    (h.cont1.sub (continuous_const.mul hH1)) (h.count.union hEH)
    (fun x hx hax => by
      rw [stiffRhs_sub_mul]
      have e1 := h.deriv2 x (fun hh => hx (Or.inl hh))
      rw [rhsA_eq_stiffRhs k k₁ kp ηs d U hax] at e1
      have e2 := (hH2 x (fun hh => hx (Or.inr hh)) hax).const_mul c
      convert e1.sub e2 using 1
      ring) hδ h1 h2
  convert key using 2
  ring

end LatticeFracture

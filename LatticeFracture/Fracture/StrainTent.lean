/-
# The strain behind the tip as a tent average of the bond forces

For a solution of the affine problem and `η ≤ -1` (no glue),
`b e(η) = tent(bond force)(η) + (b - k₁) ε - (k - k₁) d`, and the constant equals `kp m` with
`m = ∫₀^∞ U` by the momentum balance.  The slope form is `AffSol.slope_integral`; here it is
integrated from `-∞`.
-/
import LatticeFracture.Fracture.AffMonotone
import LatticeFracture.Fracture.TentContraction

namespace LatticeFracture

open Set Filter Topology MeasureTheory

/-- The tent average as a second difference of the second primitive. -/
theorem tent_eq_second_diff {f : ℝ → ℝ} (hf : ∀ u v : ℝ, IntervalIntegrable f volume u v)
    (η : ℝ) :
    tent f η = (∫ x in (0 : ℝ)..(η + 1), ∫ s in (0 : ℝ)..x, f s)
      - 2 * (∫ x in (0 : ℝ)..η, ∫ s in (0 : ℝ)..x, f s)
      + ∫ x in (0 : ℝ)..(η - 1), ∫ s in (0 : ℝ)..x, f s := by
  have hP : Continuous fun x : ℝ => ∫ s in (0 : ℝ)..x, f s :=
    intervalIntegral.continuous_primitive hf 0
  have iP : ∀ u v : ℝ, IntervalIntegrable (fun x : ℝ => ∫ s in (0 : ℝ)..x, f s) volume u v :=
    fun u v => hP.intervalIntegrable u v
  have hP1 : Continuous fun x : ℝ => ∫ s in (0 : ℝ)..(x - 1), f s :=
    hP.comp (continuous_id.sub continuous_const)
  have e1 : tent f η = (∫ x in η..(η + 1), ∫ s in (0 : ℝ)..x, f s)
      - ∫ x in η..(η + 1), ∫ s in (0 : ℝ)..(x - 1), f s := by
    unfold tent
    rw [← intervalIntegral.integral_sub (iP _ _) (hP1.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    exact (intervalIntegral.integral_interval_sub_left (hf 0 x) (hf 0 (x - 1))).symm
  have e2 : ∫ x in η..(η + 1), ∫ s in (0 : ℝ)..(x - 1), f s
      = ∫ x in (η - 1)..η, ∫ s in (0 : ℝ)..x, f s := by
    have := intervalIntegral.integral_comp_sub_right (a := η) (b := η + 1)
      (fun x => ∫ s in (0 : ℝ)..x, f s) 1
    simpa using this
  have e3 := intervalIntegral.integral_interval_sub_left (iP 0 (η + 1)) (iP 0 η)
  have e4 := intervalIntegral.integral_interval_sub_left (iP 0 η) (iP 0 (η - 1))
  rw [e1, e2]
  linarith

/-- The derivative of the tent average: difference of the two cell integrals. -/
theorem tent_hasDerivAt {f : ℝ → ℝ} (hf : ∀ u v : ℝ, IntervalIntegrable f volume u v) (η : ℝ) :
    HasDerivAt (tent f) ((∫ s in η..(η + 1), f s) - ∫ s in (η - 1)..η, f s) η := by
  have hP : Continuous fun x : ℝ => ∫ s in (0 : ℝ)..x, f s :=
    intervalIntegral.continuous_primitive hf 0
  have hQ : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ∫ x in (0 : ℝ)..y, ∫ s in (0 : ℝ)..x, f s)
      (∫ s in (0 : ℝ)..x, f s) x := fun x => (hP.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h1 := (hQ (η + 1)).comp_add_const η 1
  have h2 := (hQ (η - 1)).comp_sub_const η 1
  have h3 := (h1.sub ((hQ η).const_mul 2)).add h2
  have e : tent f = fun y => (∫ x in (0 : ℝ)..(y + 1), ∫ s in (0 : ℝ)..x, f s)
      - 2 * (∫ x in (0 : ℝ)..y, ∫ s in (0 : ℝ)..x, f s)
      + ∫ x in (0 : ℝ)..(y - 1), ∫ s in (0 : ℝ)..x, f s := funext (tent_eq_second_diff hf)
  rw [e]
  convert h3 using 1
  have e3 := intervalIntegral.integral_interval_sub_left (hf 0 (η + 1)) (hf 0 η)
  have e4 := intervalIntegral.integral_interval_sub_left (hf 0 η) (hf 0 (η - 1))
  linarith

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- Far behind the switch bond the tent average of the bond force tends to the force of the
wake strain. -/
theorem AffSol.tent_bond_tendsto (h : AffSol k k₁ kp b ηs d ε E U U1) :
    Tendsto (tent (affBond k k₁ ηs d U)) atBot (𝓝 (k₁ * ε + (k - k₁) * d)) := by
  have hc := h.cont
  have hg : Continuous fun s : ℝ => k₁ * (U (s + 1) - U s) + (k - k₁) * d := by fun_prop
  rw [Metric.tendsto_nhds]
  intro tol htol
  have hpos : 0 < tol / (|k₁| + 1) := div_pos htol (by positivity)
  obtain ⟨N, hN⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp h.bote) _ hpos)
  refine eventually_atBot.mpr ⟨min N ηs - 2, fun η hη => ?_⟩
  have hη1 : η + 1 ≤ N := by linarith [min_le_left N ηs]
  have hη2 : η + 1 < ηs := by linarith [min_le_right N ηs]
  have e1 : tent (affBond k k₁ ηs d U) η
      = tent (fun s : ℝ => k₁ * (U (s + 1) - U s) + (k - k₁) * d) η := by
    unfold tent
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    show affBond k k₁ ηs d U s = _
    unfold affBond
    rw [if_neg (by simp only [mem_Ici, not_le]; linarith [hs.2, hx.2]), add_zero]
  have e2 : tent (fun s : ℝ => k₁ * (U (s + 1) - U s) + (k - k₁) * d) η
        - (k₁ * ε + (k - k₁) * d)
      = tent (fun s : ℝ => (k₁ * (U (s + 1) - U s) + (k - k₁) * d)
          - (k₁ * ε + (k - k₁) * d)) η := by
    rw [tent_sub hg continuous_const, tent_const]
  rw [Real.dist_eq, e1, e2]
  have hb : |tent (fun s : ℝ => (k₁ * (U (s + 1) - U s) + (k - k₁) * d)
      - (k₁ * ε + (k - k₁) * d)) η| ≤ |k₁| * (tol / (|k₁| + 1)) := by
    refine tent_abs_le fun s _ hs2 => ?_
    have := hN s (by linarith)
    rw [Real.dist_eq] at this
    have e : (k₁ * (U (s + 1) - U s) + (k - k₁) * d) - (k₁ * ε + (k - k₁) * d)
        = k₁ * ((U (s + 1) - U s) - ε) := by ring
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left this.le (abs_nonneg _)
  refine lt_of_le_of_lt hb ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [abs_nonneg k₁]

/-- **The strain as a tent average of the bond forces**, behind the tip. -/
theorem AffSol.strain_tent (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) {η : ℝ}
    (hη : η ≤ -1) :
    b * (U (η + 1) - U η)
      = tent (affBond k k₁ ηs d U) η + ((b - k₁) * ε - (k - k₁) * d) := by
  have hf := h.affBond_integrable
  set Φ : ℝ → ℝ := fun y => b * (U (y + 1) - U y) - tent (affBond k k₁ ηs d U) y with hΦ
  have hder : ∀ y, y ≤ -1 → HasDerivAt Φ 0 y := by
    intro y hy
    have h1 := (((h.deriv (y + 1)).comp_add_const y 1).sub (h.deriv y)).const_mul b
    have h2 := h1.sub (tent_hasDerivAt hf y)
    convert h2 using 1
    have e := h.slope_integral hb hy
    rw [intervalIntegral.integral_sub (hf _ _)
      (by simpa using (hf y (y + 1)).comp_add_right 1)] at e
    have e2 : ∫ s in (y - 1)..y, affBond k k₁ ηs d U (s + 1)
        = ∫ s in y..(y + 1), affBond k k₁ ηs d U s := by
      have := intervalIntegral.integral_comp_add_right (a := y - 1) (b := y)
        (affBond k k₁ ηs d U) 1
      simpa using this
    rw [e2] at e
    linarith
  have hconst : ∀ x, x ≤ η → Φ η = Φ x := by
    intro x hx
    have := constant_of_has_deriv_right_zero (f := Φ) (a := x) (b := η)
      (fun y hy => (hder y (by linarith [hy.2])).continuousAt.continuousWithinAt)
      (fun y hy => (hder y (by linarith [hy.2])).hasDerivWithinAt)
    exact this η (right_mem_Icc.mpr hx)
  have hlim : Tendsto Φ atBot (𝓝 (b * ε - (k₁ * ε + (k - k₁) * d))) :=
    (h.bote.const_mul b).sub h.tent_bond_tendsto
  have hlim2 : Tendsto Φ atBot (𝓝 (Φ η)) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot η).mono fun x hx => hconst x hx)
  have := tendsto_nhds_unique hlim2 hlim
  simp only [hΦ] at this
  linarith

/-- The same with the constant from the momentum balance: `kp m`, `m = ∫₀^∞ U`. -/
theorem AffSol.strain_tent_m (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) {m : ℝ}
    (hm : Tendsto (fun x => ∫ t in (0 : ℝ)..x, U t) atTop (𝓝 m)) {η : ℝ} (hη : η ≤ -1) :
    b * (U (η + 1) - U η) = tent (affBond k k₁ ηs d U) η + kp * m := by
  have := h.strain_tent hb hη
  have e := h.momentum_eq hb hm
  linarith

end LatticeFracture

/-
# Uniqueness for the steady crack with a fixed crossing bond, by energy

The linear problem of the supersonic crack: bonds `(η, η + 1)` with `η ≥ ηs` have stiffness
`k`, bonds with `η < ηs` have stiffness `k₁ < k`, atoms ahead of the tip (`η > 0`) are held by
the glue `k_p`, and the profile moves at a speed that is supersonic for the soft chain
(`k₁ < b = m w²`).  A solution that decays ahead of the tip and has a constant strain far
behind it (`FixedSol`) satisfies the energy balance (`FixedSol.energy`)

  `(b - k₁) ε² + (k - k₁) e(ηs)² + k_p U(0)² = 0`,

three sinks of one sign: the wake, the softening bond and the glue.  So all three vanish.
Then the second derivative has no jump, the derivative of the solution is again a solution,
and the balance applies to every derivative: all derivatives vanish at the tip.  Since
`U'' = (lattice operator) U / b`, the even derivatives are bounded by `Mⁿ sup |U|`, and
Taylor's formula gives `U ≡ 0` (`FixedSol.eq_zero`).  No smallness is needed.
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace LatticeFracture

open Set Filter Topology MeasureTheory

/-- Stiffness of the bond `(η, η + 1)`. -/
noncomputable def kapS (k k₁ ηs η : ℝ) : ℝ := if ηs ≤ η then k else k₁

/-- Force on the atom at `η`. -/
noncomputable def rhsS (k k₁ kp ηs : ℝ) (U : ℝ → ℝ) (η : ℝ) : ℝ :=
  kapS k k₁ ηs η * (U (η + 1) - U η) - kapS k k₁ ηs (η - 1) * (U η - U (η - 1))
    - kp * (if 0 < η then U η else 0)

/-- A solution of the linear problem with crossing bond `ηs`: decay ahead of the tip, strain
`ε` far behind it.  The equation of motion holds off a countable set `E` that contains the
tip and the two atoms of the crossing bond. -/
structure FixedSol (k k₁ kp b ηs ε : ℝ) (E : Set ℝ) (U U1 : ℝ → ℝ) : Prop where
  deriv : ∀ η, HasDerivAt U (U1 η) η
  cont1 : Continuous U1
  count : E.Countable
  sub : ({ηs, ηs + 1, 0} : Set ℝ) ⊆ E
  deriv2 : ∀ η, η ∉ E → HasDerivAt U1 (rhsS k k₁ kp ηs U η / b) η
  top0 : Tendsto U atTop (𝓝 0)
  top1 : Tendsto U1 atTop (𝓝 0)
  bot1 : Tendsto U1 atBot (𝓝 ε)
  bote : Tendsto (fun η => U (η + 1) - U η) atBot (𝓝 ε)

theorem hasDerivAt_comp_max {φ : ℝ → ℝ} {φ' a x : ℝ} (hx : x ≠ a) (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun y => φ (max y a)) (if a < x then φ' else 0) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_neg (not_lt.mpr h.le)]
    refine (hasDerivAt_const x (φ a)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    have hy' : y < a := hy
    show φ (max y a) = φ a
    rw [max_eq_right hy'.le]
  · rw [if_pos h]
    refine hφ.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    have hy' : a < y := hy
    show φ (max y a) = φ y
    rw [max_eq_left hy'.le]

theorem hasDerivAt_sq_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => f y ^ 2) (2 * f x * f') x := by
  have := hf.mul hf
  exact (this.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp [pow_two])).congr_deriv (by ring)

theorem tendsto_slab_atTop {H h : ℝ → ℝ} {L : ℝ} (hH : ∀ x, HasDerivAt H (h x) x)
    (hL : Tendsto h atTop (𝓝 L)) : Tendsto (fun η => H η - H (η - 1)) atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hL ε hε)
  refine eventually_atTop.mpr ⟨N + 1, fun η hη => ?_⟩
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope H h (by linarith : η - 1 < η)
    (fun x _ => (hH x).continuousAt.continuousWithinAt) (fun x _ => hH x)
  have e : H η - H (η - 1) = h c := by
    rw [hc']; field_simp; ring
  rw [e]
  exact hN c (by linarith [hc.1])

theorem tendsto_slab_atBot {H h : ℝ → ℝ} {L : ℝ} (hH : ∀ x, HasDerivAt H (h x) x)
    (hL : Tendsto h atBot (𝓝 L)) : Tendsto (fun η => H η - H (η - 1)) atBot (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hL ε hε)
  refine eventually_atBot.mpr ⟨N, fun η hη => ?_⟩
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope H h (by linarith : η - 1 < η)
    (fun x _ => (hH x).continuousAt.continuousWithinAt) (fun x _ => hH x)
  have e : H η - H (η - 1) = h c := by
    rw [hc']; field_simp; ring
  rw [e]
  exact hN c (by linarith [hc.2])

/-- The conserved energy flux, made continuous by subtracting its jumps. -/
noncomputable def Jfun (k k₁ kp b ηs : ℝ) (U U1 H : ℝ → ℝ) (η : ℝ) : ℝ :=
  b / 2 * U1 η ^ 2 - k₁ * (H η - H (η - 1))
    - (k - k₁) * (H (max η ηs) - H (max (η - 1) ηs))
    + k₁ / 2 * (U (η + 1) - U η) ^ 2
    + (k - k₁) / 2 * ((U (max η ηs + 1) - U (max η ηs)) ^ 2 - (U (ηs + 1) - U ηs) ^ 2)
    + kp / 2 * (U (max η 0) ^ 2 - U 0 ^ 2)

section

variable {k k₁ kp b ηs ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

theorem FixedSol.cont (h : FixedSol k k₁ kp b ηs ε E U U1) : Continuous U :=
  continuous_iff_continuousAt.mpr fun s => (h.deriv s).continuousAt

theorem FixedSol.strain_deriv (h : FixedSol k k₁ kp b ηs ε E U U1) (z : ℝ) :
    HasDerivAt (fun z => U (z + 1) - U z) (U1 (z + 1) - U1 z) z :=
  (HasDerivAt.comp_add_const z 1 (h.deriv (z + 1))).sub (h.deriv z)

/-- **Energy balance.** -/
theorem FixedSol.energy_eq (h : FixedSol k k₁ kp b ηs ε E U U1) (hb : b ≠ 0) :
    (b - k₁) * ε ^ 2 + (k - k₁) * (U (ηs + 1) - U ηs) ^ 2 + kp * U 0 ^ 2 = 0 := by
  have hUc := h.cont
  have hU1c := h.cont1
  set hh : ℝ → ℝ := fun t => (U (t + 1) - U t) * U1 (t + 1) with hhdef
  have hhc : Continuous hh := by fun_prop
  set H : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, hh t with hHdef
  have hH : ∀ x, HasDerivAt H (hh x) x := fun x => (hhc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  set J := Jfun k k₁ kp b ηs U U1 H with hJdef
  have hJc : Continuous J := by
    rw [hJdef]; unfold Jfun; fun_prop
  -- derivative zero off the three points
  have hJd : ∀ η, η ∉ E → HasDerivAt J 0 η := by
    intro η hηE
    have hη : η ∉ ({ηs, ηs + 1, 0} : Set ℝ) := fun hm => hηE (h.sub hm)
    have hne : η ≠ ηs := fun e => hη (by simp [e])
    have hne' : η - 1 ≠ ηs := fun e => hη (by
      have : η = ηs + 1 := by linarith
      simp [this])
    have hne0 : η ≠ 0 := fun e => hη (by simp [e])
    have d1 := (hasDerivAt_sq_fun (h.deriv2 η hηE)).const_mul (b / 2)
    have d2 := ((hH η).sub (HasDerivAt.comp_sub_const η 1 (hH (η - 1)))).const_mul k₁
    have d3 := ((hasDerivAt_comp_max hne (hH η)).sub
      (HasDerivAt.comp_sub_const η 1 (hasDerivAt_comp_max hne' (hH (η - 1))))).const_mul (k - k₁)
    have d4 := (hasDerivAt_sq_fun (h.strain_deriv η)).const_mul (k₁ / 2)
    have d5 := ((hasDerivAt_comp_max hne (hasDerivAt_sq_fun (h.strain_deriv η))).sub_const
      ((U (ηs + 1) - U ηs) ^ 2)).const_mul ((k - k₁) / 2)
    have d6 := ((hasDerivAt_comp_max hne0 (hasDerivAt_sq_fun (h.deriv η))).sub_const
      (U 0 ^ 2)).const_mul (kp / 2)
    have tot := ((((d1.sub d2).sub d3).add d4).add d5).add d6
    refine (tot.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_deriv ?_
    have a1 : (ηs ≤ η) = (ηs < η) :=
      propext ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hne), le_of_lt⟩
    have a2 : (ηs ≤ η - 1) = (ηs < η - 1) :=
      propext ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hne'), le_of_lt⟩
    simp only [rhsS, kapS, a1, a2, sub_add_cancel, hhdef]
    split_ifs <;> field_simp <;> ring
  have hcount := h.count
  have hconst : ∀ η, J η = J 0 := by
    intro η
    have := integral_eq_of_hasDerivAt_off_countable J (fun _ => (0 : ℝ)) (a := 0) (b := η)
      hcount hJc.continuousOn (fun x hx => hJd x hx.2) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    linarith
  -- limits
  have tE : Tendsto (fun η => U (η + 1) - U η) atTop (𝓝 (0 - 0)) :=
    (h.top0.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub h.top0
  have th : Tendsto hh atTop (𝓝 ((0 - 0) * 0)) :=
    tE.mul (h.top1.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id))
  have tH := tendsto_slab_atTop hH th
  have limTop : Tendsto J atTop (𝓝 (b / 2 * 0 ^ 2 - k₁ * ((0 - 0) * 0)
      - (k - k₁) * ((0 - 0) * 0) + k₁ / 2 * (0 - 0) ^ 2
      + (k - k₁) / 2 * ((0 - 0) ^ 2 - (U (ηs + 1) - U ηs) ^ 2)
      + kp / 2 * (0 ^ 2 - U 0 ^ 2))) := by
    have base := ((((((h.top1.pow 2).const_mul (b / 2)).sub (tH.const_mul k₁)).sub
      (tH.const_mul (k - k₁))).add ((tE.pow 2).const_mul (k₁ / 2))).add
      (((tE.pow 2).sub_const ((U (ηs + 1) - U ηs) ^ 2)).const_mul ((k - k₁) / 2))).add
      (((h.top0.pow 2).sub_const (U 0 ^ 2)).const_mul (kp / 2))
    refine base.congr' ?_
    filter_upwards [eventually_ge_atTop (max ηs 0 + 1)] with η hη
    have h1 : ηs ≤ η - 1 := by linarith [le_max_left ηs 0]
    have h2 : (0 : ℝ) ≤ η := by linarith [le_max_right ηs 0]
    rw [hJdef]
    simp only [Jfun, max_eq_left (by linarith : ηs ≤ η), max_eq_left h1, max_eq_left h2]
  have bE := h.bote
  have bh : Tendsto hh atBot (𝓝 (ε * ε)) :=
    bE.mul (h.bot1.comp (tendsto_atBot_add_const_right atBot 1 tendsto_id))
  have bH := tendsto_slab_atBot hH bh
  have limBot : Tendsto J atBot (𝓝 (b / 2 * ε ^ 2 - k₁ * (ε * ε) + k₁ / 2 * ε ^ 2)) := by
    have base := (((h.bot1.pow 2).const_mul (b / 2)).sub (bH.const_mul k₁)).add
      ((bE.pow 2).const_mul (k₁ / 2))
    refine base.congr' ?_
    filter_upwards [eventually_le_atBot (min ηs 0)] with η hη
    have h1 : η ≤ ηs := hη.trans (min_le_left _ _)
    have h2 : η ≤ 0 := hη.trans (min_le_right _ _)
    rw [hJdef]
    simp only [Jfun, max_eq_right h1, max_eq_right (by linarith : η - 1 ≤ ηs), max_eq_right h2]
    ring
  have hJfun : J = fun _ => J 0 := funext hconst
  rw [hJfun] at limTop limBot
  have eT := tendsto_nhds_unique tendsto_const_nhds limTop
  have eB := tendsto_nhds_unique tendsto_const_nhds limBot
  rw [eB] at eT
  linear_combination 2 * eT

/-- The three sinks vanish. -/
theorem FixedSol.energy (h : FixedSol k k₁ kp b ηs ε E U U1) (hkp : 0 < kp) (hk : k₁ < k)
    (hb : k₁ < b) (hb0 : b ≠ 0) : U 0 = 0 ∧ U (ηs + 1) = U ηs ∧ ε = 0 := by
  have e := h.energy_eq hb0
  have p1 : 0 ≤ (b - k₁) * ε ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have p2 : 0 ≤ (k - k₁) * (U (ηs + 1) - U ηs) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have p3 : 0 ≤ kp * U 0 ^ 2 := mul_nonneg hkp.le (sq_nonneg _)
  have z1 : (b - k₁) * ε ^ 2 = 0 := by linarith
  have z2 : (k - k₁) * (U (ηs + 1) - U ηs) ^ 2 = 0 := by linarith
  have z3 : kp * U 0 ^ 2 = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rcases mul_eq_zero.mp z3 with h' | h'
    · exact absurd h' hkp.ne'
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h'
  · rcases mul_eq_zero.mp z2 with h' | h'
    · exact absurd h' (by linarith : k - k₁ ≠ 0)
    · exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h')
  · rcases mul_eq_zero.mp z1 with h' | h'
    · exact absurd h' (by linarith : b - k₁ ≠ 0)
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h'

/-- Without jumps the force is a continuous expression of the profile. -/
theorem rhsS_eq_max (h0 : U 0 = 0) (hs : U (ηs + 1) = U ηs) (η : ℝ) :
    rhsS k k₁ kp ηs U η = k₁ * (U (η + 1) - 2 * U η + U (η - 1))
      + (k - k₁) * ((U (max η ηs + 1) - U (max η ηs))
          - (U (max (η - 1) ηs + 1) - U (max (η - 1) ηs)))
      - kp * U (max η 0) := by
  have m1 : U (max η ηs + 1) - U (max η ηs) = if ηs ≤ η then U (η + 1) - U η else 0 := by
    split_ifs with c
    · rw [max_eq_left c]
    · rw [max_eq_right (le_of_not_ge c), hs, sub_self]
  have m2 : U (max (η - 1) ηs + 1) - U (max (η - 1) ηs)
      = if ηs ≤ η - 1 then U η - U (η - 1) else 0 := by
    split_ifs with c
    · rw [max_eq_left c, sub_add_cancel]
    · rw [max_eq_right (le_of_not_ge c), hs, sub_self]
  have m3 : U (max η 0) = if 0 < η then U η else 0 := by
    split_ifs with c
    · rw [max_eq_left c.le]
    · rw [max_eq_right (not_lt.mp c), h0]
  rw [m1, m2, m3]
  unfold rhsS kapS
  split_ifs <;> ring

/-- **The derivative of a solution is a solution.** -/
theorem FixedSol.deriv_sol (h : FixedSol k k₁ kp b ηs ε E U U1) (h0 : U 0 = 0)
    (hs : U (ηs + 1) = U ηs) :
    FixedSol k k₁ kp b ηs 0 E U1 (fun η => rhsS k k₁ kp ηs U η / b) := by
  have hUc := h.cont
  have hU1c := h.cont1
  have hfun : (fun η => rhsS k k₁ kp ηs U η / b) = fun η =>
      (k₁ * (U (η + 1) - 2 * U η + U (η - 1))
      + (k - k₁) * ((U (max η ηs + 1) - U (max η ηs))
          - (U (max (η - 1) ηs + 1) - U (max (η - 1) ηs)))
      - kp * U (max η 0)) / b := funext fun η => by rw [rhsS_eq_max h0 hs]
  have hgc : Continuous (fun η => rhsS k k₁ kp ηs U η / b) := by
    rw [hfun]; fun_prop
  have hcount := h.count
  have hint : ∀ y, U1 y = U1 0 + ∫ t in (0 : ℝ)..y, rhsS k k₁ kp ηs U t / b := by
    intro y
    have := integral_eq_of_hasDerivAt_off_countable U1 (fun t => rhsS k k₁ kp ηs U t / b)
      (a := 0) (b := y) hcount hU1c.continuousOn (fun x hx => h.deriv2 x hx.2)
      (hgc.intervalIntegrable _ _)
    linarith
  have hd : ∀ η, HasDerivAt U1 (rhsS k k₁ kp ηs U η / b) η := by
    intro η
    have := ((hgc.integral_hasStrictDerivAt 0 η).hasDerivAt).const_add (U1 0)
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun y => hint y)
  refine ⟨hd, hgc, h.count, h.sub, ?_, h.top1, ?_, ?_, ?_⟩
  · intro η hηE
    have hη : η ∉ ({ηs, ηs + 1, 0} : Set ℝ) := fun hm => hηE (h.sub hm)
    have hne : η ≠ ηs := fun e => hη (by simp [e])
    have hne' : η - 1 ≠ ηs := fun e => hη (by
      have : η = ηs + 1 := by linarith
      simp [this])
    have hne0 : η ≠ 0 := fun e => hη (by simp [e])
    have p1 := (((HasDerivAt.comp_add_const η 1 (h.deriv (η + 1))).sub ((h.deriv η).const_mul 2)).add
      (HasDerivAt.comp_sub_const η 1 (h.deriv (η - 1)))).const_mul k₁
    have p2 := ((hasDerivAt_comp_max hne (h.strain_deriv η)).sub
      (HasDerivAt.comp_sub_const η 1 (hasDerivAt_comp_max hne' (h.strain_deriv (η - 1))))).const_mul
      (k - k₁)
    have p3 := (hasDerivAt_comp_max hne0 (h.deriv η)).const_mul kp
    have tot := ((p1.add p2).sub p3).div_const b
    rw [hfun]
    refine (tot.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_deriv ?_
    have a1 : (ηs ≤ η) = (ηs < η) :=
      propext ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hne), le_of_lt⟩
    have a2 : (ηs ≤ η - 1) = (ηs < η - 1) :=
      propext ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hne'), le_of_lt⟩
    simp only [rhsS, kapS, a1, a2, sub_add_cancel]
    split_ifs <;> ring
  · -- force tends to zero ahead
    have t1 := h.top0.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    have t2 : Tendsto (fun η => U (η - 1)) atTop (𝓝 0) :=
      h.top0.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    have base := (((t1.sub h.top0).const_mul k).sub ((h.top0.sub t2).const_mul k)).sub
      (h.top0.const_mul kp) |>.div_const b
    have e0 : (k * (0 - 0) - k * (0 - 0) - kp * 0) / b = (0 : ℝ) := by simp
    rw [e0] at base
    refine base.congr' ?_
    filter_upwards [eventually_ge_atTop (max ηs 0 + 2)] with η hη
    have h1 : ηs ≤ η - 1 := by linarith [le_max_left ηs 0]
    have h2 : (0 : ℝ) < η := by linarith [le_max_right ηs 0]
    simp only [rhsS, kapS, ite_true, h1, (by linarith : ηs ≤ η), h2,
      Function.comp, id]
  · have t2 : Tendsto (fun η => U η - U (η - 1)) atBot (𝓝 ε) := by
      have := h.bote.comp (tendsto_atBot_add_const_right atBot (-1) tendsto_id)
      refine this.congr fun η => ?_
      simp [Function.comp, sub_eq_add_neg]
    have base := (((h.bote.const_mul k₁).sub (t2.const_mul k₁)).sub
      (tendsto_const_nhds (x := kp * 0))).div_const b
    have e0 : (k₁ * ε - k₁ * ε - kp * 0) / b = (0 : ℝ) := by simp
    rw [e0] at base
    refine base.congr' ?_
    filter_upwards [eventually_lt_atBot (min ηs 0)] with η hη
    have h1 : ¬ ηs ≤ η := not_le.mpr (hη.trans_le (min_le_left _ _))
    have h2 : ¬ (0 : ℝ) < η := not_lt.mpr (hη.trans_le (min_le_right _ _)).le
    have h3 : ¬ ηs ≤ η - 1 := by
      have := hη.trans_le (min_le_left _ _)
      exact not_le.mpr (by linarith)
    simp only [rhsS, kapS, ite_false, h1, h2, h3]
  · have := (h.bot1.comp (tendsto_atBot_add_const_right atBot 1 tendsto_id)).sub h.bot1
    simpa using this

end

/-! ### All derivatives -/

/-- The derivatives of the profile. -/
noncomputable def iterU (k k₁ kp b ηs : ℝ) (U U1 : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => U
  | 1 => U1
  | (n + 2) => fun η => rhsS k k₁ kp ηs (iterU k k₁ kp b ηs U U1 n) η / b

section

variable {k k₁ kp b ηs ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

theorem iterU_sol (h : FixedSol k k₁ kp b ηs ε E U U1) (hkp : 0 < kp) (hk : k₁ < k)
    (hb : k₁ < b) (hb0 : b ≠ 0) : ∀ n : ℕ, ∃ ε' : ℝ, FixedSol k k₁ kp b ηs ε' E
      (iterU k k₁ kp b ηs U U1 n) (iterU k k₁ kp b ηs U U1 (n + 1)) := by
  intro n
  induction n with
  | zero => exact ⟨ε, h⟩
  | succ n ih =>
    obtain ⟨ε', hn⟩ := ih
    obtain ⟨z0, zs, -⟩ := hn.energy hkp hk hb hb0
    exact ⟨0, hn.deriv_sol z0 zs⟩

theorem rhsS_abs_le (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k) (hkp : 0 ≤ kp) {V : ℝ → ℝ} {B : ℝ}
    (hB : ∀ η, |V η| ≤ B) (η : ℝ) : |rhsS k k₁ kp ηs V η| ≤ (4 * k + kp) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hκ : ∀ x, 0 ≤ kapS k k₁ ηs x ∧ kapS k k₁ ηs x ≤ k := by
    intro x; unfold kapS; split_ifs <;> constructor <;> linarith
  have he : ∀ x y, |V x - V y| ≤ 2 * B := fun x y => by
    have := abs_sub (V x) (V y)
    linarith [hB x, hB y]
  have t1 : |kapS k k₁ ηs η * (V (η + 1) - V η)| ≤ k * (2 * B) := by
    rw [abs_mul, abs_of_nonneg (hκ η).1]
    exact mul_le_mul (hκ η).2 (he _ _) (abs_nonneg _) (by linarith)
  have t2 : |kapS k k₁ ηs (η - 1) * (V η - V (η - 1))| ≤ k * (2 * B) := by
    rw [abs_mul, abs_of_nonneg (hκ (η - 1)).1]
    exact mul_le_mul (hκ (η - 1)).2 (he _ _) (abs_nonneg _) (by linarith)
  have t3 : |kp * (if 0 < η then V η else 0)| ≤ kp * B := by
    rw [abs_mul, abs_of_nonneg hkp]
    refine mul_le_mul_of_nonneg_left ?_ hkp
    split_ifs
    · exact hB η
    · simpa using hB0
  unfold rhsS
  have := abs_sub (kapS k k₁ ηs η * (V (η + 1) - V η) - kapS k k₁ ηs (η - 1) * (V η - V (η - 1)))
    (kp * (if 0 < η then V η else 0))
  have := abs_sub (kapS k k₁ ηs η * (V (η + 1) - V η)) (kapS k k₁ ηs (η - 1) * (V η - V (η - 1)))
  linarith

theorem abs_le_pow_succ_nonneg {g g' : ℝ → ℝ} {c : ℝ} {n : ℕ} (h0 : g 0 = 0)
    (hd : ∀ t, HasDerivAt g (g' t) t) (hb : ∀ t, |g' t| ≤ c * |t| ^ n / n.factorial) {t : ℝ}
    (ht : 0 ≤ t) : |g t| ≤ c * t ^ (n + 1) / (n + 1).factorial := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (f' := g') (a := 0)
    (b := t) (B := fun x => c * x ^ (n + 1) / (n + 1).factorial)
    (B' := fun x => c * x ^ n / n.factorial)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) (by simp [h0])
    (fun x => by
      have := ((hasDerivAt_pow (n + 1) x).const_mul c).div_const ((n + 1).factorial : ℝ)
      refine this.congr_deriv ?_
      have hf : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [hf]
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp)
    (fun x hx => by
      have := hb x
      rwa [abs_of_nonneg hx.1] at this)
  have := key (right_mem_Icc.mpr ht)
  rwa [Real.norm_eq_abs] at this

theorem abs_le_pow_succ {g g' : ℝ → ℝ} {c : ℝ} {n : ℕ} (h0 : g 0 = 0)
    (hd : ∀ t, HasDerivAt g (g' t) t) (hb : ∀ t, |g' t| ≤ c * |t| ^ n / n.factorial) (t : ℝ) :
    |g t| ≤ c * |t| ^ (n + 1) / (n + 1).factorial := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact abs_le_pow_succ_nonneg h0 hd hb ht
  · have hd2 : ∀ x, HasDerivAt (fun x => g (-x)) (-g' (-x)) x := fun x => by
      have := HasDerivAt.comp x (hd (-x)) (hasDerivAt_neg x)
      exact this.congr_deriv (by ring)
    have := abs_le_pow_succ_nonneg (g := fun x => g (-x)) (g' := fun x => -g' (-x)) (c := c)
      (n := n) (by simp [h0]) hd2 (fun x => by
        have := hb (-x)
        rw [abs_neg] at this
        rw [abs_neg]
        exact this) (neg_nonneg.mpr ht)
    rw [neg_neg] at this
    rwa [abs_of_nonpos ht]

/-- **Uniqueness.**  A bounded solution of the linear problem with a fixed crossing bond
vanishes identically, at every speed that is supersonic for the soft chain. -/
theorem FixedSol.eq_zero (h : FixedSol k k₁ kp b ηs ε E U U1) (hkp : 0 < kp) (hk₁ : 0 ≤ k₁)
    (hk : k₁ < k) (hb : k₁ < b) {B : ℝ} (hB : ∀ η, |U η| ≤ B) (η : ℝ) : U η = 0 := by
  have hb0 : 0 < b := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set M : ℝ := (4 * k + kp) / b with hM
  have hM0 : 0 ≤ M := by rw [hM]; exact div_nonneg (by linarith) hb0.le
  set W := iterU k k₁ kp b ηs U U1 with hW
  have hsol := iterU_sol h hkp hk hb hb0.ne'
  have hzero : ∀ n, W n 0 = 0 := fun n => by
    obtain ⟨ε', hn⟩ := hsol n
    exact (hn.energy hkp hk hb hb0.ne').1
  have hder : ∀ n t, HasDerivAt (W n) (W (n + 1) t) t := fun n t => by
    obtain ⟨ε', hn⟩ := hsol n
    exact hn.deriv t
  have hbd : ∀ n : ℕ, ∀ t, |W (2 * n) t| ≤ M ^ n * B := by
    intro n
    induction n with
    | zero =>
      intro t
      show |U t| ≤ M ^ 0 * B
      simpa using hB t
    | succ n ih =>
      intro t
      have e : W (2 * (n + 1)) t = rhsS k k₁ kp ηs (W (2 * n)) t / b := rfl
      rw [e, abs_div, abs_of_pos hb0]
      have := rhsS_abs_le (ηs := ηs) hk₁ hk.le hkp.le ih t
      calc |rhsS k k₁ kp ηs (W (2 * n)) t| / b ≤ (4 * k + kp) * (M ^ n * B) / b :=
            div_le_div_of_nonneg_right this hb0.le
        _ = M ^ (n + 1) * B := by rw [hM]; ring
  have hQ : ∀ m i : ℕ, ∀ t, |W (2 * i) t|
      ≤ M ^ (i + m) * B * |t| ^ (2 * m) / (2 * m).factorial := by
    intro m
    induction m with
    | zero => intro i t; simpa using hbd i t
    | succ m ih =>
      intro i t
      have s0 : ∀ t, |W (2 * i + 2) t|
          ≤ M ^ (i + (m + 1)) * B * |t| ^ (2 * m) / (2 * m).factorial := fun t => by
        have := ih (i + 1) t
        have e : i + 1 + m = i + (m + 1) := by omega
        rwa [e] at this
      have s1 := abs_le_pow_succ (hzero (2 * i + 1)) (hder (2 * i + 1)) s0
      have s2 := abs_le_pow_succ (hzero (2 * i)) (hder (2 * i)) s1
      exact s2 t
  have hall : ∀ m : ℕ, |U η| ≤ B * ((M * η ^ 2) ^ m / m.factorial) := by
    intro m
    have h1 := hQ m 0 η
    have e1 : |η| ^ (2 * m) = (η ^ 2) ^ m := by rw [pow_mul, sq_abs]
    have hfac : (m.factorial : ℝ) ≤ (2 * m).factorial := by
      exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m)
    have hmpos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hnum : 0 ≤ M ^ m * B * (η ^ 2) ^ m := by positivity
    calc |U η| ≤ M ^ (0 + m) * B * |η| ^ (2 * m) / (2 * m).factorial := h1
      _ = M ^ m * B * (η ^ 2) ^ m / (2 * m).factorial := by rw [zero_add, e1]
      _ ≤ M ^ m * B * (η ^ 2) ^ m / m.factorial :=
          div_le_div_of_nonneg_left hnum hmpos hfac
      _ = B * ((M * η ^ 2) ^ m / m.factorial) := by rw [mul_pow]; ring
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (M * η ^ 2)).const_mul B
  rw [mul_zero] at hlim
  have := ge_of_tendsto' hlim hall
  exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))

end

end LatticeFracture

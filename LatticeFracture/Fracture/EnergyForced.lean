/-
# Energy balance of the linear problem with a force

`ForcedSol`: the linear problem with crossing bond `ηs` (as `FixedSol`) with an extra force
`g` on the atoms.  If `g` vanishes outside `[A, B]`,

  `(b - k₁) ε² + (k - k₁) e(ηs)² + k_p U(0)² = -2 ∫_A^B g U'`

(`ForcedSol.energy_eq`).  The difference of the solutions of the affine problem for two
crossing bonds `a < c` is such a solution, with a force supported on `[a, c + 1]`
(`AffSol.sub_forced`); this is the tool for the continuity of the solution in the crossing
bond.
-/
import LatticeFracture.Fracture.EnergyAffine

namespace LatticeFracture

open Set Filter Topology MeasureTheory

/-- A solution of the linear problem with crossing bond `ηs` and a force `g`. -/
structure ForcedSol (k k₁ kp b ηs ε : ℝ) (E : Set ℝ) (g U U1 : ℝ → ℝ) : Prop where
  deriv : ∀ η, HasDerivAt U (U1 η) η
  cont1 : Continuous U1
  count : E.Countable
  sub : ({ηs, ηs + 1, 0} : Set ℝ) ⊆ E
  deriv2 : ∀ η, η ∉ E → HasDerivAt U1 ((rhsS k k₁ kp ηs U η + g η) / b) η
  top0 : Tendsto U atTop (𝓝 0)
  top1 : Tendsto U1 atTop (𝓝 0)
  bot1 : Tendsto U1 atBot (𝓝 ε)
  bote : Tendsto (fun η => U (η + 1) - U η) atBot (𝓝 ε)

section

variable {k k₁ kp b ηs ε : ℝ} {E : Set ℝ} {g U U1 : ℝ → ℝ}

theorem ForcedSol.cont (h : ForcedSol k k₁ kp b ηs ε E g U U1) : Continuous U :=
  continuous_iff_continuousAt.mpr fun s => (h.deriv s).continuousAt

theorem ForcedSol.strain_deriv (h : ForcedSol k k₁ kp b ηs ε E g U U1) (z : ℝ) :
    HasDerivAt (fun z => U (z + 1) - U z) (U1 (z + 1) - U1 z) z :=
  (HasDerivAt.comp_add_const z 1 (h.deriv (z + 1))).sub (h.deriv z)

/-- **Energy balance.** -/
theorem ForcedSol.energy_eq (h : ForcedSol k k₁ kp b ηs ε E g U U1) (hb : b ≠ 0) {A B : ℝ}
    (hg0 : ∀ η, η ≤ A ∨ B ≤ η → g η = 0)
    (hgi : ∀ x y : ℝ, IntervalIntegrable (fun t => g t * U1 t) volume x y) :
    (b - k₁) * ε ^ 2 + (k - k₁) * (U (ηs + 1) - U ηs) ^ 2 + kp * U 0 ^ 2
      = -2 * ∫ t in A..B, g t * U1 t := by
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
  have hJd : ∀ η, η ∉ E → HasDerivAt J (g η * U1 η) η := by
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
  have hdiff : ∀ x y : ℝ, J y - J x = ∫ t in x..y, g t * U1 t := by
    intro x y
    have := integral_eq_of_hasDerivAt_off_countable J (fun t => g t * U1 t) (a := x) (b := y)
      hcount hJc.continuousOn (fun t ht => hJd t ht.2) (hgi x y)
    linarith
  have hzero1 : ∀ x : ℝ, x ≤ A → ∫ t in x..A, g t * U1 t = 0 := by
    intro x hx
    have : ∀ t ∈ Set.uIcc x A, g t * U1 t = (fun _ => (0 : ℝ)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      simp [hg0 t (Or.inl ht.2)]
    rw [intervalIntegral.integral_congr this]; simp
  have hzero2 : ∀ y : ℝ, B ≤ y → ∫ t in B..y, g t * U1 t = 0 := by
    intro y hy
    have : ∀ t ∈ Set.uIcc B y, g t * U1 t = (fun _ => (0 : ℝ)) t := by
      intro t ht
      rw [Set.uIcc_of_le hy] at ht
      simp [hg0 t (Or.inr ht.1)]
    rw [intervalIntegral.integral_congr this]; simp
  have hup : ∀ y : ℝ, B ≤ y → J y = J B := by
    intro y hy
    have := hdiff B y
    rw [hzero2 y hy] at this
    linarith
  have hdown : ∀ x : ℝ, x ≤ A → J x = J A := by
    intro x hx
    have := hdiff x A
    rw [hzero1 x hx] at this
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
  have eT := tendsto_nhds_unique limTop ((tendsto_const_nhds (x := J B)).congr'
    (eventually_atTop.mpr ⟨B, fun y hy => (hup y hy).symm⟩))
  have eB := tendsto_nhds_unique limBot ((tendsto_const_nhds (x := J A)).congr'
    (eventually_atBot.mpr ⟨A, fun x hx => (hdown x hx).symm⟩))
  have hAB := hdiff A B
  linear_combination -2 * eT + 2 * eB - 2 * hAB

end

/-- First part of the force felt by the difference of two solutions: the bonds `(η, η + 1)`
with `a < η < c`, acting on the atom `η`. -/
noncomputable def dF1 (d a c : ℝ) (V : ℝ → ℝ) (η : ℝ) : ℝ :=
  if a < η ∧ η < c then V (η + 1) - V η - d else 0

/-- Second part: the same bonds acting on the atom `η + 1`. -/
noncomputable def dF2 (d a c : ℝ) (V : ℝ → ℝ) (η : ℝ) : ℝ :=
  if a < η - 1 ∧ η - 1 < c then V η - V (η - 1) - d else 0

/-- Force felt by the difference of the solutions for the crossing bonds `a ≤ c`. -/
noncomputable def diffForce (k k₁ d a c : ℝ) (V : ℝ → ℝ) (η : ℝ) : ℝ :=
  (k - k₁) * (dF1 d a c V η - dF2 d a c V η)

/-- **The difference of the solutions for two crossing bonds** solves the linear problem for
the first crossing bond with the force `diffForce`. -/
theorem AffSol.sub_forced {k k₁ kp b a c d ε ε' : ℝ} {E E' : Set ℝ} {U U1 V V1 : ℝ → ℝ}
    (hU : AffSol k k₁ kp b a d ε E U U1) (hV : AffSol k k₁ kp b c d ε' E' V V1) (hac : a ≤ c) :
    ForcedSol k k₁ kp b a (ε - ε') (E ∪ E') (diffForce k k₁ d a c V)
      (fun η => U η - V η) (fun η => U1 η - V1 η) where
  deriv η := (hU.deriv η).sub (hV.deriv η)
  cont1 := hU.cont1.sub hV.cont1
  count := hU.count.union hV.count
  sub := hU.sub.trans Set.subset_union_left
  deriv2 η hη := by
    have h1 := hU.deriv2 η (fun hm => hη (Or.inl hm))
    have h2 := hV.deriv2 η (fun hm => hη (Or.inr hm))
    refine (h1.sub h2).congr_deriv ?_
    have hηc : η ≠ c := fun e => hη (Or.inr (hV.sub (by simp [e])))
    have hηc1 : η - 1 ≠ c := fun e => hη (Or.inr (hV.sub (by
      have : η = c + 1 := by linarith
      simp [this])))
    have hηa : η ≠ a := fun e => hη (Or.inl (hU.sub (by simp [e])))
    have hηa1 : η - 1 ≠ a := fun e => hη (Or.inl (hU.sub (by
      have : η = a + 1 := by linarith
      simp [this])))
    have e1 : (c ≤ η) = ¬ (η < c) := propext not_lt.symm
    have e2 : (c ≤ η - 1) = ¬ (η - 1 < c) := propext not_lt.symm
    have e3 : (a ≤ η) = (a < η) :=
      propext ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hηa), le_of_lt⟩
    have e4 : (a ≤ η - 1) = (a < η - 1) :=
      propext ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hηa1), le_of_lt⟩
    have hglue : (if 0 < η then U η - V η else 0)
        = (if 0 < η then U η else 0) - (if 0 < η then V η else 0) := by split_ifs <;> ring
    unfold rhsA rhsS diffForce dF1 dF2 kapS
    simp only [e1, e2, e3, e4, sub_add_cancel, hglue]
    by_cases h1 : a < η <;> by_cases h2 : η < c <;> by_cases h3 : a < η - 1 <;>
      by_cases h4 : η - 1 < c <;>
      simp only [h1, h2, h3, h4, if_true, if_false, and_true, and_false, true_and, false_and,
        not_true_eq_false, not_false_eq_true] <;>
      first
        | (exfalso; linarith)
        | (exfalso; apply hηa; linarith)
        | (exfalso; apply hηa1; linarith)
        | (field_simp; ring)
  top0 := by simpa using hU.top0.sub hV.top0
  top1 := by simpa using hU.top1.sub hV.top1
  bot1 := hU.bot1.sub hV.bot1
  bote := (hU.bote.sub hV.bote).congr fun η => by ring

theorem intervalIntegrable_ite {f : ℝ → ℝ} (hf : Continuous f) {s : Set ℝ} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] (x y : ℝ) :
    IntervalIntegrable (fun t => if t ∈ s then f t else 0) volume x y := by
  have e : (fun t => if t ∈ s then f t else 0) = Set.indicator s f := by
    funext t; simp [Set.indicator]
  rw [e, intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp (hf.intervalIntegrable x y)).indicator hs

/-- **Closeness of the crossing strains** of the solutions for two nearby crossing bonds
`a ≤ c`: with a bound `M` for the difference of the slopes on `[a, c + 1]` and a bound `N`
for the distance of the strain of the second solution from `d` on `[a, c]`,

  `(e_U(a) - e_V(a))² ≤ 4 N M (c - a)`. -/
theorem AffSol.crossing_close {k k₁ kp b a c d ε ε' : ℝ} {E E' : Set ℝ} {U U1 V V1 : ℝ → ℝ}
    (hU : AffSol k k₁ kp b a d ε E U U1) (hV : AffSol k k₁ kp b c d ε' E' V V1) (hac : a ≤ c)
    (hk : k₁ < k) (hb : k₁ < b) (hkp : 0 ≤ kp) (hb0 : b ≠ 0) {M N : ℝ}
    (hM : ∀ t, a ≤ t → t ≤ c + 1 → |U1 t - V1 t| ≤ M)
    (hN : ∀ t, a ≤ t → t ≤ c → |V (t + 1) - V t - d| ≤ N) :
    ((U (a + 1) - U a) - (V (a + 1) - V a)) ^ 2 ≤ 4 * N * M * (c - a) := by
  have F := hU.sub_forced hV hac
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun s => (hV.deriv s).continuousAt
  have hD1c : Continuous fun t => U1 t - V1 t := hU.cont1.sub hV.cont1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a le_rfl (by linarith))
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN a le_rfl hac)
  -- integrability of the two parts
  have i1 : ∀ x y : ℝ, IntervalIntegrable (fun t => dF1 d a c V t * (U1 t - V1 t)) volume x y := by
    intro x y
    have hf : Continuous fun t => V (t + 1) - V t - d := by fun_prop
    have := intervalIntegrable_ite hf (s := Set.Ioo a c) measurableSet_Ioo x y
    exact (this.mul_continuousOn hD1c.continuousOn).congr (fun t _ => by simp [dF1, Set.mem_Ioo])
  have i2 : ∀ x y : ℝ, IntervalIntegrable (fun t => dF2 d a c V t * (U1 t - V1 t)) volume x y := by
    intro x y
    have hf : Continuous fun t => V t - V (t - 1) - d := by fun_prop
    have hs : MeasurableSet ((fun t : ℝ => t - 1) ⁻¹' Set.Ioo a c) :=
      measurableSet_Ioo.preimage (measurable_id.sub_const 1)
    haveI : DecidablePred (· ∈ (fun t : ℝ => t - 1) ⁻¹' Set.Ioo a c) := Classical.decPred _
    have := intervalIntegrable_ite hf hs x y
    refine (this.mul_continuousOn hD1c.continuousOn).congr (fun t _ => ?_)
    simp only [dF2, Set.mem_preimage, Set.mem_Ioo]
  have hgi : ∀ x y : ℝ, IntervalIntegrable
      (fun t => diffForce k k₁ d a c V t * (U1 t - V1 t)) volume x y := by
    intro x y
    refine (((i1 x y).sub (i2 x y)).const_mul (k - k₁)).congr (fun t _ => ?_)
    simp only [diffForce, Pi.sub_apply]; ring
  have hg0 : ∀ η, η ≤ a ∨ c + 1 ≤ η → diffForce k k₁ d a c V η = 0 := by
    intro η hη
    unfold diffForce dF1 dF2
    rcases hη with h | h
    · rw [if_neg (fun hh => by linarith [hh.1]), if_neg (fun hh => by linarith [hh.1])]; ring
    · rw [if_neg (fun hh => by linarith [hh.2]), if_neg (fun hh => by linarith [hh.2])]; ring
  have en := F.energy_eq hb0 hg0 hgi
  -- the two integrals
  have b1 : |∫ t in a..(c + 1), dF1 d a c V t * (U1 t - V1 t)| ≤ N * M * (c - a) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (i1 a c) (i1 c (c + 1))
    have hz : ∫ t in c..(c + 1), dF1 d a c V t * (U1 t - V1 t) = 0 := by
      have : ∀ t ∈ Set.uIcc c (c + 1), dF1 d a c V t * (U1 t - V1 t) = (fun _ => (0 : ℝ)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        simp only [dF1]
        rw [if_neg (fun hh => by linarith [hh.2, ht.1])]; ring
      rw [intervalIntegral.integral_congr this]; simp
    rw [← hsplit, hz, add_zero]
    have hb' := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := c)
      (f := fun t => dF1 d a c V t * (U1 t - V1 t)) (C := N * M) (fun t ht => by
        rw [Set.uIoc_of_le hac] at ht
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |dF1 d a c V t| ≤ N := by
          unfold dF1
          split_ifs with hh
          · exact hN t hh.1.le hh.2.le
          · simpa using hN0
        exact mul_le_mul h1 (hM t ht.1.le (by linarith [ht.2])) (abs_nonneg _) hN0)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hac)] at hb'
    exact hb'
  have b2 : |∫ t in a..(c + 1), dF2 d a c V t * (U1 t - V1 t)| ≤ N * M * (c - a) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (i2 a (a + 1))
      (i2 (a + 1) (c + 1))
    have hz : ∫ t in a..(a + 1), dF2 d a c V t * (U1 t - V1 t) = 0 := by
      have : ∀ t ∈ Set.uIcc a (a + 1), dF2 d a c V t * (U1 t - V1 t) = (fun _ => (0 : ℝ)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        simp only [dF2]
        rw [if_neg (fun hh => by linarith [hh.1, ht.2])]; ring
      rw [intervalIntegral.integral_congr this]; simp
    rw [← hsplit, hz, zero_add]
    have hb' := intervalIntegral.norm_integral_le_of_norm_le_const (a := a + 1) (b := c + 1)
      (f := fun t => dF2 d a c V t * (U1 t - V1 t)) (C := N * M) (fun t ht => by
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |dF2 d a c V t| ≤ N := by
          unfold dF2
          split_ifs with hh
          · have := hN (t - 1) hh.1.le hh.2.le
            rwa [sub_add_cancel] at this
          · simpa using hN0
        exact mul_le_mul h1 (hM t (by linarith [ht.1]) ht.2) (abs_nonneg _) hN0)
    rw [Real.norm_eq_abs, show c + 1 - (a + 1) = c - a by ring,
      abs_of_nonneg (sub_nonneg.mpr hac)] at hb'
    exact hb'
  have hint : ∫ t in a..(c + 1), diffForce k k₁ d a c V t * (U1 t - V1 t)
      = (k - k₁) * ((∫ t in a..(c + 1), dF1 d a c V t * (U1 t - V1 t))
        - ∫ t in a..(c + 1), dF2 d a c V t * (U1 t - V1 t)) := by
    rw [← intervalIntegral.integral_sub (i1 a (c + 1)) (i2 a (c + 1)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [diffForce]; ring
  rw [hint] at en
  have hκ : 0 < k - k₁ := by linarith
  have p1 : 0 ≤ (b - k₁) * (ε - ε') ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have p3 : 0 ≤ kp * (U 0 - V 0) ^ 2 := mul_nonneg hkp (sq_nonneg _)
  have a1 := abs_le.mp b1
  have a2 := abs_le.mp b2
  have key : (k - k₁) * ((U (a + 1) - V (a + 1)) - (U a - V a)) ^ 2
      ≤ (k - k₁) * (4 * N * M * (c - a)) := by
    nlinarith [mul_nonneg hκ.le (by linarith [a1.1] :
      (0 : ℝ) ≤ N * M * (c - a) + ∫ t in a..(c + 1), dF1 d a c V t * (U1 t - V1 t)),
      mul_nonneg hκ.le (by linarith [a2.2] :
      (0 : ℝ) ≤ N * M * (c - a) - ∫ t in a..(c + 1), dF2 d a c V t * (U1 t - V1 t))]
  have := le_of_mul_le_mul_left key hκ
  calc ((U (a + 1) - U a) - (V (a + 1) - V a)) ^ 2
      = ((U (a + 1) - V (a + 1)) - (U a - V a)) ^ 2 := by ring
    _ ≤ 4 * N * M * (c - a) := this

end LatticeFracture

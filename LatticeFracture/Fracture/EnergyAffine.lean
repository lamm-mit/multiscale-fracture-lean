/-
# Energy and momentum balance of the crack problem with a fixed crossing bond

The linear problem of `Fracture/EnergyUnique` with the offset of the bilinear law: bonds
`(η, η + 1)` with `η ≥ ηs` carry the force `k e`, bonds with `η < ηs` the force
`k₁ e + (k - k₁) d` (the large-stretch branch of the bilinear law with onset `d`).  For a
solution that decays ahead of the tip and has the strain `ε` far behind (`AffSol`), for
**every** position `ηs` of the crossing bond, whether or not the strain at `ηs` equals `d`:

* `AffSol.energy_eq`:  `(b - k₁) ε² + (k - k₁) (e(ηs) - d)² + k_p U(0)² = (k - k₁) d²`;
* `AffSol.momentum_eq`: `(b - k₁) ε = (k - k₁) d + k_p ∫₀^∞ U`.

With the glue force of the harmonic tip, `∫₀^∞ U = -m₀ r`, the two balances confine the
tip stretch `r = -U(0)` and the crossing strain `e(ηs)` to one ellipse; the crack
(`e(ηs) = d`) is its leftmost point, which gives the breaking stretch as a function of the
speed alone.
-/
import LatticeFracture.Fracture.EnergyUnique

namespace LatticeFracture

open Set Filter Topology MeasureTheory

/-- Force on the atom at `η`, with the offset `(k - k₁) d` on the soft bonds. -/
noncomputable def rhsA (k k₁ kp ηs d : ℝ) (U : ℝ → ℝ) (η : ℝ) : ℝ :=
  rhsS k k₁ kp ηs U η
    + (k - k₁) * d * ((if ηs ≤ η then 0 else 1) - (if ηs ≤ η - 1 then 0 else 1))

/-- A solution of the affine problem with crossing bond `ηs`. -/
structure AffSol (k k₁ kp b ηs d ε : ℝ) (E : Set ℝ) (U U1 : ℝ → ℝ) : Prop where
  deriv : ∀ η, HasDerivAt U (U1 η) η
  cont1 : Continuous U1
  count : E.Countable
  sub : ({ηs, ηs + 1, 0} : Set ℝ) ⊆ E
  deriv2 : ∀ η, η ∉ E → HasDerivAt U1 (rhsA k k₁ kp ηs d U η / b) η
  top0 : Tendsto U atTop (𝓝 0)
  top1 : Tendsto U1 atTop (𝓝 0)
  bot1 : Tendsto U1 atBot (𝓝 ε)
  bote : Tendsto (fun η => U (η + 1) - U η) atBot (𝓝 ε)

theorem hasDerivAt_comp_min {φ : ℝ → ℝ} {φ' a x : ℝ} (hx : x ≠ a) (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun y => φ (min y a)) (if a < x then 0 else φ') x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_neg (not_lt.mpr h.le)]
    refine hφ.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    have hy' : y < a := hy
    show φ (min y a) = φ y
    rw [min_eq_left hy'.le]
  · rw [if_pos h]
    refine (hasDerivAt_const x (φ a)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    have hy' : a < y := hy
    show φ (min y a) = φ a
    rw [min_eq_right hy'.le]

/-- The energy flux of the affine problem, made continuous. -/
noncomputable def JfunA (k k₁ kp b ηs d : ℝ) (U U1 H : ℝ → ℝ) (η : ℝ) : ℝ :=
  Jfun k k₁ kp b ηs U U1 H η
    - (k - k₁) * d * (U (min η ηs + 1) - U (min (η - 1) ηs + 1))
    + (k - k₁) * d * ((U (min η ηs + 1) - U (min η ηs)) - (U (ηs + 1) - U ηs))

section

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

theorem AffSol.cont (h : AffSol k k₁ kp b ηs d ε E U U1) : Continuous U :=
  continuous_iff_continuousAt.mpr fun s => (h.deriv s).continuousAt

theorem AffSol.strain_deriv (h : AffSol k k₁ kp b ηs d ε E U U1) (z : ℝ) :
    HasDerivAt (fun z => U (z + 1) - U z) (U1 (z + 1) - U1 z) z :=
  (HasDerivAt.comp_add_const z 1 (h.deriv (z + 1))).sub (h.deriv z)

/-- **Energy balance for every crossing position.** -/
theorem AffSol.energy_eq (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) :
    (b - k₁) * ε ^ 2 + (k - k₁) * (U (ηs + 1) - U ηs - d) ^ 2 + kp * U 0 ^ 2
      = (k - k₁) * d ^ 2 := by
  have hUc := h.cont
  have hU1c := h.cont1
  set hh : ℝ → ℝ := fun t => (U (t + 1) - U t) * U1 (t + 1) with hhdef
  have hhc : Continuous hh := by fun_prop
  set H : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, hh t with hHdef
  have hH : ∀ x, HasDerivAt H (hh x) x := fun x => (hhc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  set J := JfunA k k₁ kp b ηs d U U1 H with hJdef
  have hJc : Continuous J := by
    rw [hJdef]; unfold JfunA Jfun; fun_prop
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
    have sh : ∀ z, HasDerivAt (fun z => U (z + 1)) (U1 (z + 1)) z := fun z =>
      HasDerivAt.comp_add_const z 1 (h.deriv (z + 1))
    have d7 := ((hasDerivAt_comp_min hne (sh η)).sub
      (HasDerivAt.comp_sub_const η 1 (hasDerivAt_comp_min hne' (sh (η - 1))))).const_mul
      ((k - k₁) * d)
    have d8 := ((hasDerivAt_comp_min hne (h.strain_deriv η)).sub_const
      (U (ηs + 1) - U ηs)).const_mul ((k - k₁) * d)
    have tot := (((((((d1.sub d2).sub d3).add d4).add d5).add d6).sub d7).add d8)
    refine (tot.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_deriv ?_
    have a1 : (ηs ≤ η) = (ηs < η) :=
      propext ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hne), le_of_lt⟩
    have a2 : (ηs ≤ η - 1) = (ηs < η - 1) :=
      propext ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hne'), le_of_lt⟩
    simp only [rhsA, rhsS, kapS, a1, a2, sub_add_cancel, hhdef]
    split_ifs <;> field_simp <;> ring
  have hconst : ∀ η, J η = J 0 := by
    intro η
    have := integral_eq_of_hasDerivAt_off_countable J (fun _ => (0 : ℝ)) (a := 0) (b := η)
      h.count hJc.continuousOn (fun x hx => hJd x hx.2) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    linarith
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
    simp only [JfunA, Jfun, max_eq_left (by linarith : ηs ≤ η), max_eq_left h1, max_eq_left h2,
      min_eq_right (by linarith : ηs ≤ η), min_eq_right h1]
    ring
  have bE := h.bote
  have bh : Tendsto hh atBot (𝓝 (ε * ε)) :=
    bE.mul (h.bot1.comp (tendsto_atBot_add_const_right atBot 1 tendsto_id))
  have bH := tendsto_slab_atBot hH bh
  have limBot : Tendsto J atBot (𝓝 (b / 2 * ε ^ 2 - k₁ * (ε * ε) + k₁ / 2 * ε ^ 2
      - (k - k₁) * d * ε + (k - k₁) * d * (ε - (U (ηs + 1) - U ηs)))) := by
    have base := (((((h.bot1.pow 2).const_mul (b / 2)).sub (bH.const_mul k₁)).add
      ((bE.pow 2).const_mul (k₁ / 2))).sub (bE.const_mul ((k - k₁) * d))).add
      ((bE.sub_const (U (ηs + 1) - U ηs)).const_mul ((k - k₁) * d))
    refine base.congr' ?_
    filter_upwards [eventually_le_atBot (min ηs 0)] with η hη
    have h1 : η ≤ ηs := hη.trans (min_le_left _ _)
    have h2 : η ≤ 0 := hη.trans (min_le_right _ _)
    rw [hJdef]
    simp only [JfunA, Jfun, max_eq_right h1, max_eq_right (by linarith : η - 1 ≤ ηs),
      max_eq_right h2, min_eq_left h1, min_eq_left (by linarith : η - 1 ≤ ηs), sub_add_cancel]
    ring
  have hJfun : J = fun _ => J 0 := funext hconst
  rw [hJfun] at limTop limBot
  have eT := tendsto_nhds_unique tendsto_const_nhds limTop
  have eB := tendsto_nhds_unique tendsto_const_nhds limBot
  rw [eB] at eT
  linear_combination 2 * eT

/-- **Momentum balance for every crossing position.**  `m` is the integral of the profile
ahead of the tip. -/
theorem AffSol.momentum_eq (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) {m : ℝ}
    (hm : Tendsto (fun x => ∫ t in (0 : ℝ)..x, U t) atTop (𝓝 m)) :
    (b - k₁) * ε = (k - k₁) * d + kp * m := by
  have hUc := h.cont
  have hU1c := h.cont1
  set A : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, U t with hAdef
  have hA : ∀ x, HasDerivAt A (U x) x := fun x => (hUc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hG : ∀ z, HasDerivAt (fun z => A (z + 1) - A z) (U (z + 1) - U z) z := fun z =>
    (HasDerivAt.comp_add_const z 1 (hA (z + 1))).sub (hA z)
  set M : ℝ → ℝ := fun η => b * U1 η - k₁ * ((A (η + 1) - A η) - (A (η - 1 + 1) - A (η - 1)))
    - (k - k₁) * ((A (max η ηs + 1) - A (max η ηs))
        - (A (max (η - 1) ηs + 1) - A (max (η - 1) ηs)))
    - (k - k₁) * d * (min η ηs - min (η - 1) ηs) + kp * A (max η 0) with hMdef
  have hMc : Continuous M := by
    rw [hMdef]; fun_prop
  have hMd : ∀ η, η ∉ E → HasDerivAt M 0 η := by
    intro η hηE
    have hη : η ∉ ({ηs, ηs + 1, 0} : Set ℝ) := fun hm => hηE (h.sub hm)
    have hne : η ≠ ηs := fun e => hη (by simp [e])
    have hne' : η - 1 ≠ ηs := fun e => hη (by
      have : η = ηs + 1 := by linarith
      simp [this])
    have hne0 : η ≠ 0 := fun e => hη (by simp [e])
    have d1 := (h.deriv2 η hηE).const_mul b
    have d2 := ((hG η).sub (HasDerivAt.comp_sub_const η 1 (hG (η - 1)))).const_mul k₁
    have d3 := ((hasDerivAt_comp_max hne (hG η)).sub
      (HasDerivAt.comp_sub_const η 1 (hasDerivAt_comp_max hne' (hG (η - 1))))).const_mul (k - k₁)
    have d4 := ((hasDerivAt_comp_min hne (hasDerivAt_id η)).sub
      (HasDerivAt.comp_sub_const η 1 (hasDerivAt_comp_min hne' (hasDerivAt_id (η - 1))))).const_mul
      ((k - k₁) * d)
    have d5 := (hasDerivAt_comp_max hne0 (hA η)).const_mul kp
    have tot := (((d1.sub d2).sub d3).sub d4).add d5
    refine (tot.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_deriv ?_
    have a1 : (ηs ≤ η) = (ηs < η) :=
      propext ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hne), le_of_lt⟩
    have a2 : (ηs ≤ η - 1) = (ηs < η - 1) :=
      propext ⟨fun hle => lt_of_le_of_ne hle (Ne.symm hne'), le_of_lt⟩
    simp only [rhsA, rhsS, kapS, a1, a2, sub_add_cancel]
    split_ifs <;> field_simp <;> ring
  have hconst : ∀ η, M η = M 0 := by
    intro η
    have := integral_eq_of_hasDerivAt_off_countable M (fun _ => (0 : ℝ)) (a := 0) (b := η)
      h.count hMc.continuousOn (fun x hx => hMd x hx.2) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    linarith
  -- limits
  have tA := tendsto_slab_atTop hA h.top0
  have tA1 : Tendsto (fun η => A (η + 1) - A η) atTop (𝓝 0) := by
    have := tA.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    refine this.congr fun η => ?_
    simp [Function.comp]
  have limTop : Tendsto M atTop (𝓝 (b * 0 - k₁ * (0 - 0) - (k - k₁) * (0 - 0) + kp * m)) := by
    have base := ((((h.top1.const_mul b).sub ((tA1.sub tA).const_mul k₁)).sub
      ((tA1.sub tA).const_mul (k - k₁)))).add (hm.const_mul kp)
    refine base.congr' ?_
    filter_upwards [eventually_ge_atTop (max ηs 0 + 1)] with η hη
    have h1 : ηs ≤ η - 1 := by linarith [le_max_left ηs 0]
    have h2 : (0 : ℝ) ≤ η := by linarith [le_max_right ηs 0]
    simp only [hMdef, max_eq_left (by linarith : ηs ≤ η), max_eq_left h1, max_eq_left h2,
      min_eq_right (by linarith : ηs ≤ η), min_eq_right h1, sub_add_cancel]
    ring
  have bG := tendsto_slab_atBot hG h.bote
  have hA0 : A 0 = 0 := by simp [hAdef]
  have limBot : Tendsto M atBot (𝓝 (b * ε - k₁ * ε - (k - k₁) * d)) := by
    have base := (((h.bot1.const_mul b).sub (bG.const_mul k₁))).sub
      (tendsto_const_nhds (x := (k - k₁) * d))
    refine base.congr' ?_
    filter_upwards [eventually_le_atBot (min ηs 0)] with η hη
    have h1 : η ≤ ηs := hη.trans (min_le_left _ _)
    have h2 : η ≤ 0 := hη.trans (min_le_right _ _)
    simp only [hMdef, max_eq_right h1, max_eq_right (by linarith : η - 1 ≤ ηs),
      max_eq_right h2, min_eq_left h1, min_eq_left (by linarith : η - 1 ≤ ηs), hA0]
    ring
  have hMfun : M = fun _ => M 0 := funext hconst
  rw [hMfun] at limTop limBot
  have eT := tendsto_nhds_unique tendsto_const_nhds limTop
  have eB := tendsto_nhds_unique tendsto_const_nhds limBot
  rw [eB] at eT
  linear_combination eT

end

end LatticeFracture

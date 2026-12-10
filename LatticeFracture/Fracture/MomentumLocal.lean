/-
# The momentum balance in local form

The momentum flux through a point `x ≥ 0` right of the crossing bond,

  `b U'(x) - k (∫_x^{x+1} U - ∫_{x-1}^x U) + k_p ∫_0^x U`,

does not depend on `x`; for a solution of the affine problem it equals `(b - k₁) ε - (k - k₁) d`
(`AffSol.momentum_local`).  The same flux of any solution of the stiff equation is constant
(`stiff_momFlux_const`).  Hence the far strain `ε` is fixed by the multiple `c` of the harmonic
crack up to a functional of the rest `D = U - c H` on `[-1, 2]` alone
(`AffSol.momentum_rest`): no integral of the rest over the half-line ahead of the tip is needed.
This relation fixes the sign of `ε`, which the energy ellipse cannot do.
-/
import LatticeFracture.Fracture.EnergyAffine
import LatticeFracture.Fracture.StiffSlope

namespace LatticeFracture

open Set Filter Topology MeasureTheory

/-- The momentum flux through the point `x`. -/
noncomputable def momFlux (k kp b : ℝ) (U U1 : ℝ → ℝ) (x : ℝ) : ℝ :=
  b * U1 x - k * ((∫ t in x..(x + 1), U t) - ∫ t in (x - 1)..x, U t) + kp * ∫ t in (0 : ℝ)..x, U t

theorem prim_sub {U : ℝ → ℝ} (hU : Continuous U) (u v : ℝ) :
    (∫ t in (0 : ℝ)..v, U t) - (∫ t in (0 : ℝ)..u, U t) = ∫ t in u..v, U t :=
  intervalIntegral.integral_interval_sub_left (hU.intervalIntegrable _ _)
    (hU.intervalIntegrable _ _)

theorem momFlux_eq_prim (k kp b : ℝ) {U : ℝ → ℝ} (U1 : ℝ → ℝ) (hU : Continuous U) (x : ℝ) :
    momFlux k kp b U U1 x = b * U1 x
      - k * (((∫ t in (0 : ℝ)..(x + 1), U t) - ∫ t in (0 : ℝ)..x, U t)
        - ((∫ t in (0 : ℝ)..x, U t) - ∫ t in (0 : ℝ)..(x - 1), U t))
      + kp * ∫ t in (0 : ℝ)..x, U t := by
  unfold momFlux
  rw [prim_sub hU, prim_sub hU]

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- **Local momentum balance.**  Right of the crossing bond and of the tip the momentum flux
equals `(b - k₁) ε - (k - k₁) d`. -/
theorem AffSol.momentum_local (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) {x : ℝ}
    (hx0 : 0 ≤ x) (hxs : ηs + 1 ≤ x) :
    (b - k₁) * ε - (k - k₁) * d = momFlux k kp b U U1 x := by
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
  rw [hMfun] at limBot
  have eB := tendsto_nhds_unique tendsto_const_nhds limBot
  have hx := hconst x
  rw [eB] at hx
  rw [momFlux_eq_prim k kp b U1 hUc x]
  have e : M x = b * U1 x - k * ((A (x + 1) - A x) - (A x - A (x - 1))) + kp * A x := by
    simp only [hMdef, max_eq_left (by linarith : ηs ≤ x), max_eq_left (by linarith : ηs ≤ x - 1),
      max_eq_left hx0, min_eq_right (by linarith : ηs ≤ x),
      min_eq_right (by linarith : ηs ≤ x - 1), sub_add_cancel]
    ring
  rw [e] at hx
  linarith

/-- **The momentum flux of a solution of the stiff equation is constant** ahead of the tip. -/
theorem stiff_momFlux_const {k kp b x₀ : ℝ} (hb : b ≠ 0) {H H1 : ℝ → ℝ} {EH : Set ℝ}
    (hH : ∀ x, HasDerivAt H (H1 x) x) (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → x₀ < x → HasDerivAt H1 (stiffRhs k kp H x / b) x) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxs : x₀ ≤ x) (hy0 : 0 ≤ y) (hys : x₀ ≤ y) :
    momFlux k kp b H H1 x = momFlux k kp b H H1 y := by
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  set A : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, H t with hAdef
  have hA : ∀ x, HasDerivAt A (H x) x := fun x => (hHc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  have hG : ∀ z, HasDerivAt (fun z => A (z + 1) - A z) (H (z + 1) - H z) z := fun z =>
    (HasDerivAt.comp_add_const z 1 (hA (z + 1))).sub (hA z)
  set M : ℝ → ℝ := fun η => b * H1 η - k * ((A (η + 1) - A η) - (A (η - 1 + 1) - A (η - 1)))
    + kp * A η with hMdef
  have hMc : Continuous M := by
    rw [hMdef]; fun_prop
  have hMd : ∀ η, η ∉ EH → 0 < η → x₀ < η → HasDerivAt M 0 η := by
    intro η hηE hη0 hηs
    have d1 := (hH2 η hηE hηs).const_mul b
    have d2 := ((hG η).sub (HasDerivAt.comp_sub_const η 1 (hG (η - 1)))).const_mul k
    have d5 := (hA η).const_mul kp
    have tot := (d1.sub d2).add d5
    refine (tot.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_deriv ?_
    have hm : η ∈ Ioi (0 : ℝ) := hη0
    simp only [stiffRhs, if_pos hm, sub_add_cancel]
    field_simp
    ring
  have hM : M x = M y := by
    have := integral_eq_of_hasDerivAt_off_countable M (fun _ => (0 : ℝ)) (a := x) (b := y)
      hEH hMc.continuousOn (fun z hz => hMd z hz.2
        (lt_of_le_of_lt (le_min hx0 hy0) hz.1.1) (lt_of_le_of_lt (le_min hxs hys) hz.1.1))
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    linarith
  rw [momFlux_eq_prim k kp b H1 hHc x, momFlux_eq_prim k kp b H1 hHc y]
  simp only [hMdef, sub_add_cancel] at hM
  exact hM

/-- **The far strain from the multiple of the harmonic crack, with a local rest.**  If the
momentum flux of `H` on `[0, 1]` is `μ` and `|U - c H| ≤ δ wt` on `[-1, 2]`, then
`(b - k₁) ε = (k - k₁) d + c μ` up to `δ` times an explicit functional of the weight. -/
theorem AffSol.momentum_rest (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : 0 < b) (hk : 0 ≤ k)
    (hkp : 0 ≤ kp) (hηs : ηs ≤ -1) {H H1 : ℝ → ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) {μ c δ : ℝ} {wt : ℝ → ℝ} (hwt : Continuous wt)
    (hμ : ∀ x, 0 ≤ x → x ≤ 1 → momFlux k kp b H H1 x = μ)
    (hD : ∀ t, -1 ≤ t → t ≤ 2 → |U t - c * H t| ≤ δ * wt t) :
    |(b - k₁) * ε - (k - k₁) * d - c * μ|
      ≤ δ * (b * (wt 1 + wt 0)
        + k * (∫ x in (0 : ℝ)..1, ∫ t in (x - 1)..(x + 1), wt t)
        + kp * ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..x, wt t) := by
  have hUc := h.cont
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ → ℝ, D = fun t => U t - c * H t := ⟨_, rfl⟩
  have hDc : Continuous D := by rw [hDdef]; fun_prop
  have hDb : ∀ t, -1 ≤ t → t ≤ 2 → |D t| ≤ δ * wt t := fun t h1 h2 => by
    rw [hDdef]; exact hD t h1 h2
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → ℝ, A = fun x => ∫ t in (0 : ℝ)..x, D t := ⟨_, rfl⟩
  have hA : ∀ x, HasDerivAt A (D x) x := fun x => by
    rw [hAdef]; exact (hDc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ → ℝ, W = fun x => ∫ t in (0 : ℝ)..x, wt t := ⟨_, rfl⟩
  have hW : ∀ x, HasDerivAt W (wt x) x := fun x => by
    rw [hWdef]; exact (hwt.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hWc : Continuous W := continuous_iff_continuousAt.mpr fun s => (hW s).continuousAt
  -- the pointwise identity
  have hpt : ∀ x, 0 ≤ x → x ≤ 1 → (b - k₁) * ε - (k - k₁) * d - c * μ
      = b * (U1 x - c * H1 x) - k * ((A (x + 1) - A x) - (A x - A (x - 1))) + kp * A x := by
    intro x hx0 hx1
    have e1 := h.momentum_local hb.ne' hx0 (by linarith)
    have e2 := hμ x hx0 hx1
    rw [momFlux_eq_prim k kp b U1 hUc x] at e1
    rw [momFlux_eq_prim k kp b H1 hHc x] at e2
    have lin : ∀ z : ℝ, A z = (∫ t in (0 : ℝ)..z, U t) - c * ∫ t in (0 : ℝ)..z, H t := by
      intro z
      rw [hAdef, hDdef]
      simp only
      rw [intervalIntegral.integral_sub (hUc.intervalIntegrable _ _)
        ((hHc.const_mul c).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    rw [lin (x + 1), lin x, lin (x - 1), e1, ← e2]
    ring
  -- average over `[0, 1]`
  have hd1 : ∀ x, HasDerivAt (fun x => U x - c * H x) (U1 x - c * H1 x) x := fun x =>
    (h.deriv x).sub ((hH x).const_mul c)
  have hcont1 : Continuous fun x => U1 x - c * H1 x := by
    have := h.cont1; fun_prop
  have hint1 : ∫ x in (0 : ℝ)..1, (U1 x - c * H1 x) = D 1 - D 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd1 x)
      (hcont1.intervalIntegrable _ _), hDdef]
  have hF2c : Continuous fun x => (A (x + 1) - A x) - (A x - A (x - 1)) := by fun_prop
  have havg : (b - k₁) * ε - (k - k₁) * d - c * μ
      = b * (D 1 - D 0) - k * (∫ x in (0 : ℝ)..1, ((A (x + 1) - A x) - (A x - A (x - 1))))
        + kp * ∫ x in (0 : ℝ)..1, A x := by
    have hI : ∫ x in (0 : ℝ)..1, ((b - k₁) * ε - (k - k₁) * d - c * μ)
        = ∫ x in (0 : ℝ)..1, (b * (U1 x - c * H1 x)
          - k * ((A (x + 1) - A x) - (A x - A (x - 1))) + kp * A x) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        exact hpt x hx.1 hx.2
    rw [intervalIntegral.integral_const] at hI
    have i1 : IntervalIntegrable (fun x => b * (U1 x - c * H1 x)) volume 0 1 :=
      (hcont1.const_mul b).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => k * ((A (x + 1) - A x) - (A x - A (x - 1))))
        volume 0 1 := (hF2c.const_mul k).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun x => kp * A x) volume 0 1 :=
      (hAc.const_mul kp).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint1] at hI
    simpa using hI
  -- bounds
  have hslab : ∀ u v : ℝ, -1 ≤ u → u ≤ v → v ≤ 2 → |A v - A u| ≤ δ * (W v - W u) := by
    intro u v hu huv hv
    have e1 : A v - A u = ∫ t in u..v, D t := by rw [hAdef]; exact prim_sub hDc u v
    have e2 : δ * (W v - W u) = ∫ t in u..v, δ * wt t := by
      rw [hWdef, intervalIntegral.integral_const_mul]
      simp only
      rw [prim_sub hwt u v]
    rw [e1, e2, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le huv (Eventually.of_forall fun t ht => ?_)
      ((hwt.const_mul δ).intervalIntegrable _ _)
    rw [Real.norm_eq_abs]
    exact hDb t (by linarith [ht.1]) (by linarith [ht.2])
  have hb1 := hDb 1 (by norm_num) (by norm_num)
  have hb0 := hDb 0 (by norm_num) (by norm_num)
  have hB2 : |∫ x in (0 : ℝ)..1, ((A (x + 1) - A x) - (A x - A (x - 1)))|
      ≤ ∫ x in (0 : ℝ)..1, δ * (W (x + 1) - W (x - 1)) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall fun x hx => ?_)
      ((by fun_prop : Continuous fun x => δ * (W (x + 1) - W (x - 1))).intervalIntegrable _ _)
    rw [Real.norm_eq_abs]
    have a1 := hslab x (x + 1) (by linarith [hx.1]) (by linarith) (by linarith [hx.2])
    have a2 := hslab (x - 1) x (by linarith [hx.1]) (by linarith) (by linarith [hx.2])
    have := abs_sub ((A (x + 1) - A x)) ((A x - A (x - 1)))
    linarith
  have hB3 : |∫ x in (0 : ℝ)..1, A x| ≤ ∫ x in (0 : ℝ)..1, δ * W x := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall fun x hx => ?_) ((hWc.const_mul δ).intervalIntegrable _ _)
    rw [Real.norm_eq_abs]
    have a1 := hslab 0 x (by norm_num) hx.1.le (by linarith [hx.2])
    have hA0 : A 0 = 0 := by rw [hAdef]; simp
    have hW0 : W 0 = 0 := by rw [hWdef]; simp
    rw [hA0, hW0] at a1
    simpa using a1
  have eW2 : ∫ x in (0 : ℝ)..1, δ * (W (x + 1) - W (x - 1))
      = δ * ∫ x in (0 : ℝ)..1, ∫ t in (x - 1)..(x + 1), wt t := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hWdef]
    exact prim_sub hwt (x - 1) (x + 1)
  have eW3 : ∫ x in (0 : ℝ)..1, δ * W x = δ * ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..x, wt t := by
    rw [intervalIntegral.integral_const_mul, hWdef]
  rw [eW2] at hB2
  rw [eW3] at hB3
  rw [havg]
  obtain ⟨I2, hI2⟩ : ∃ I2 : ℝ, I2 = ∫ x in (0 : ℝ)..1, ((A (x + 1) - A x) - (A x - A (x - 1))) :=
    ⟨_, rfl⟩
  obtain ⟨I3, hI3⟩ : ∃ I3 : ℝ, I3 = ∫ x in (0 : ℝ)..1, A x := ⟨_, rfl⟩
  obtain ⟨J2, hJ2⟩ : ∃ J2 : ℝ, J2 = ∫ x in (0 : ℝ)..1, ∫ t in (x - 1)..(x + 1), wt t := ⟨_, rfl⟩
  obtain ⟨J3, hJ3⟩ : ∃ J3 : ℝ, J3 = ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..x, wt t := ⟨_, rfl⟩
  rw [← hI2, ← hJ2] at hB2
  rw [← hI3, ← hJ3] at hB3
  rw [← hI2, ← hI3, ← hJ2, ← hJ3]
  rw [abs_le] at hb1 hb0 hB2 hB3 ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hB2.1 hk, mul_le_mul_of_nonneg_left hB2.2 hk,
    mul_le_mul_of_nonneg_left hB3.1 hkp, mul_le_mul_of_nonneg_left hB3.2 hkp,
    mul_le_mul_of_nonneg_left hb1.1 hb.le, mul_le_mul_of_nonneg_left hb1.2 hb.le,
    mul_le_mul_of_nonneg_left hb0.1 hb.le, mul_le_mul_of_nonneg_left hb0.2 hb.le]

/-- **Value of the momentum flux** of a solution of the stiff equation that decays ahead of the
tip: `k_p ∫₀^∞ H`. -/
theorem stiff_momFlux_eq_of_tendsto {k kp b : ℝ} (hb : b ≠ 0) {H H1 : ℝ → ℝ} {EH : Set ℝ}
    (hH : ∀ x, HasDerivAt H (H1 x) x) (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → 0 < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    (t0 : Tendsto H atTop (𝓝 0)) (t1 : Tendsto H1 atTop (𝓝 0)) {m : ℝ}
    (hm : Tendsto (fun x => ∫ t in (0 : ℝ)..x, H t) atTop (𝓝 m)) {x : ℝ} (hx : 0 ≤ x) :
    momFlux k kp b H H1 x = kp * m := by
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → ℝ, A = fun x => ∫ t in (0 : ℝ)..x, H t := ⟨_, rfl⟩
  have hA : ∀ x, HasDerivAt A (H x) x := fun x => by
    rw [hAdef]; exact (hHc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have tA := tendsto_slab_atTop hA t0
  have tA1 : Tendsto (fun η => A (η + 1) - A η) atTop (𝓝 0) := by
    have := tA.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    refine this.congr fun η => ?_
    simp [Function.comp]
  have hm' : Tendsto A atTop (𝓝 m) := by rw [hAdef]; exact hm
  have lim : Tendsto (fun y => b * H1 y - k * ((A (y + 1) - A y) - (A y - A (y - 1))) + kp * A y)
      atTop (𝓝 (b * 0 - k * (0 - 0) + kp * m)) :=
    ((t1.const_mul b).sub ((tA1.sub tA).const_mul k)).add (hm'.const_mul kp)
  have hev : (fun y => b * H1 y - k * ((A (y + 1) - A y) - (A y - A (y - 1))) + kp * A y)
      =ᶠ[atTop] fun _ => momFlux k kp b H H1 x := by
    filter_upwards [eventually_ge_atTop x] with y hy
    rw [stiff_momFlux_const hb hH hH1 hEH hH2 hx hx (hx.trans hy) (hx.trans hy),
      momFlux_eq_prim k kp b H1 hHc y, hAdef]
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) lim
  linarith

/-- The same with a uniform bound `δ` of the rest on `[-1, 2]`. -/
theorem AffSol.momentum_rest_const {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : 0 < b) (hk : 0 ≤ k)
    (hkp : 0 ≤ kp) (hηs : ηs ≤ -1) {H H1 : ℝ → ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) {μ c δ : ℝ}
    (hμ : ∀ x, 0 ≤ x → x ≤ 1 → momFlux k kp b H H1 x = μ)
    (hD : ∀ t, -1 ≤ t → t ≤ 2 → |U t - c * H t| ≤ δ) :
    |(b - k₁) * ε - (k - k₁) * d - c * μ| ≤ δ * (2 * b + 2 * k + kp / 2) := by
  have key := h.momentum_rest hb hk hkp hηs hH hH1 (wt := fun _ => (1 : ℝ)) continuous_const hμ
    (fun t h1 h2 => by simpa using hD t h1 h2)
  have e1 : ∫ x in (0 : ℝ)..1, ∫ _t in (x - 1)..(x + 1), (1 : ℝ) = 2 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    norm_num
  have e2 : ∫ x in (0 : ℝ)..1, ∫ _t in (0 : ℝ)..x, (1 : ℝ) = 1 / 2 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rw [integral_id]
    norm_num
  rw [e1, e2] at key
  refine key.trans (le_of_eq ?_)
  ring

end LatticeFracture

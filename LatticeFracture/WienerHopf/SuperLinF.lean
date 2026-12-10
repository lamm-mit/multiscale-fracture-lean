/-
# The force of the bilinear law for a fixed crossing point

If the bonds of a profile are below `d_on` from the bond `ηs` on and beyond `d_on` behind it,
the correction force of the bilinear law is affine in the profile: `linF κ d ηs u`.  It is
supported in `[ηm, 1]` with `ηm = min ηs (-1)`, it only sees the profile on `[ηm - 1, 2]`, and it is
a compact forcing.

`supersonic_crack_of_linear_force`: a force that reproduces itself through `linF`, together
with the sign pattern of the bond strains of the resulting profile, gives a supersonic crack.
-/
import LatticeFracture.WienerHopf.SuperCrack

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The correction force when the bonds `η ≥ ηs` are stiff and the bonds `η < ηs` are soft
with offset `d`. -/
noncomputable def linF (κ d ηs : ℝ) (u : ℝ → ℝ) (η : ℝ) : ℝ :=
  κ * ((if ηs ≤ η then u (η + 1) - u η else d) - (if ηs ≤ η + -1 then u η - u (η + -1) else d)
    - ((if 0 < η + 1 then u (η + 1) else 0) - 2 * (if 0 < η then u η else 0)
        + (if 0 < η + -1 then u (η + -1) else 0)))

/-- With the sign pattern of the bonds the bilinear correction is the affine one. -/
theorem corrF_eq_linF {κ don ηs : ℝ} {u : ℝ → ℝ}
    (hahead : ∀ x, ηs ≤ x → u (x + 1) - u x ≤ don)
    (hbehind : ∀ x, x < ηs → don ≤ u (x + 1) - u x) (η : ℝ) :
    corrF κ don u η = linF κ don ηs u η := by
  have e : η + -1 + 1 = η := by ring
  have m1 : min (u (η + 1) - u η) don = if ηs ≤ η then u (η + 1) - u η else don := by
    split_ifs with hc
    · exact min_eq_left (hahead η hc)
    · exact min_eq_right (hbehind η (not_le.mp hc))
  have m2 : min (u η - u (η + -1)) don = if ηs ≤ η + -1 then u η - u (η + -1) else don := by
    split_ifs with hc
    · have := hahead (η + -1) hc
      rw [e] at this
      exact min_eq_left this
    · have := hbehind (η + -1) (not_le.mp hc)
      rw [e] at this
      exact min_eq_right this
  unfold corrF linF
  rw [m1, m2]

theorem linF_supp {κ d ηs ηm : ℝ} (hηs : ηm ≤ -1 ∧ ηm ≤ ηs ∧ ηs ≤ 0) (u : ℝ → ℝ) {η : ℝ}
    (h : η < ηm ∨ 1 < η) : linF κ d ηs u η = 0 := by
  obtain ⟨h1, h2, h3⟩ := hηs
  unfold linF
  rcases h with h | h
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by linarith)]
    ring
  · rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith), if_pos (by linarith),
      if_pos (by linarith)]
    ring

theorem linF_sub (κ d d' ηs : ℝ) (u v : ℝ → ℝ) (η : ℝ) :
    linF κ d ηs u η - linF κ d' ηs v η = linF κ (d - d') ηs (fun x => u x - v x) η := by
  unfold linF
  split_ifs <;> ring

theorem linF_congr {κ d ηs ηm : ℝ} (hηs : ηm ≤ -1 ∧ ηm ≤ ηs ∧ ηs ≤ 0) {u v : ℝ → ℝ}
    (h : ∀ x, ηm - 1 ≤ x → x ≤ 2 → u x = v x) (η : ℝ) :
    linF κ d ηs u η = linF κ d ηs v η := by
  by_cases hc : η < ηm ∨ 1 < η
  · rw [linF_supp hηs u hc, linF_supp hηs v hc]
  · rw [not_or, not_lt, not_lt] at hc
    unfold linF
    rw [h (η + 1) (by linarith) (by linarith), h η (by linarith) (by linarith),
      h (η + -1) (by linarith) (by linarith)]

theorem linF_le {κ d ηs B : ℝ} (hκ : 0 ≤ κ) {u : ℝ → ℝ} (h : ∀ x, |u x| ≤ B) (η : ℝ) :
    |linF κ d ηs u η| ≤ κ * (8 * B + 2 * |d|) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
  obtain ⟨p1, q1⟩ := abs_le.mp (h (η + 1))
  obtain ⟨p2, q2⟩ := abs_le.mp (h η)
  obtain ⟨p3, q3⟩ := abs_le.mp (h (η + -1))
  obtain ⟨pd, qd⟩ := abs_le.mp (le_refl |d|)
  have a1 : |if ηs ≤ η then u (η + 1) - u η else d| ≤ 2 * B + |d| := by
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · linarith
  have a2 : |if ηs ≤ η + -1 then u η - u (η + -1) else d| ≤ 2 * B + |d| := by
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · linarith
  have a3 : |if 0 < η + 1 then u (η + 1) else 0| ≤ B := by
    split_ifs
    · exact h _
    · simpa using hB
  have a4 : |if 0 < η then u η else 0| ≤ B := by
    split_ifs
    · exact h _
    · simpa using hB
  have a5 : |if 0 < η + -1 then u (η + -1) else 0| ≤ B := by
    split_ifs
    · exact h _
    · simpa using hB
  obtain ⟨r1, s1⟩ := abs_le.mp a1
  obtain ⟨r2, s2⟩ := abs_le.mp a2
  obtain ⟨r3, s3⟩ := abs_le.mp a3
  obtain ⟨r4, s4⟩ := abs_le.mp a4
  obtain ⟨r5, s5⟩ := abs_le.mp a5
  unfold linF
  rw [abs_mul, abs_of_nonneg hκ]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  rw [abs_le]; constructor <;> linarith

theorem linF_measurable (κ d ηs : ℝ) {u : ℝ → ℝ} (hu : Continuous u) :
    Measurable (linF κ d ηs u) := by
  have h0 : Measurable u := hu.measurable
  have h1 : Measurable fun η : ℝ => u (η + 1) := h0.comp (measurable_id.add_const 1)
  have h2 : Measurable fun η : ℝ => u (η + -1) := h0.comp (measurable_id.add_const (-1))
  have s0 : MeasurableSet {η : ℝ | 0 < η} := measurableSet_lt measurable_const measurable_id
  have s1 : MeasurableSet {η : ℝ | 0 < η + 1} :=
    measurableSet_lt measurable_const (measurable_id.add_const 1)
  have s2 : MeasurableSet {η : ℝ | 0 < η + -1} :=
    measurableSet_lt measurable_const (measurable_id.add_const (-1))
  have t0 : MeasurableSet {η : ℝ | ηs ≤ η} := measurableSet_le measurable_const measurable_id
  have t2 : MeasurableSet {η : ℝ | ηs ≤ η + -1} :=
    measurableSet_le measurable_const (measurable_id.add_const (-1))
  unfold linF
  refine Measurable.const_mul ?_ κ
  refine Measurable.sub (Measurable.sub (Measurable.ite t0 (h1.sub h0) measurable_const)
    (Measurable.ite t2 (h0.sub h2) measurable_const)) ?_
  exact ((Measurable.ite s1 h1 measurable_const).sub
    ((Measurable.ite s0 h0 measurable_const).const_mul 2)).add
    (Measurable.ite s2 h2 measurable_const)

theorem continuousAt_ite_le {g : ℝ → ℝ} {a d η : ℝ} (hg : ContinuousAt g η) (hη : η ≠ a) :
    ContinuousAt (fun y => if a ≤ y then g y else d) η := by
  rcases lt_or_gt_of_ne hη with h | h
  · have hev : (fun y => if a ≤ y then g y else d) =ᶠ[𝓝 η] fun _ => d := by
      filter_upwards [gt_mem_nhds h] with y hy
      rw [if_neg (not_le.mpr hy)]
    exact continuousAt_const.congr hev.symm
  · have hev : (fun y => if a ≤ y then g y else d) =ᶠ[𝓝 η] g := by
      filter_upwards [lt_mem_nhds h] with y hy
      rw [if_pos hy.le]
    exact hg.congr hev.symm

theorem linF_continuousAt (κ d ηs : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {η : ℝ}
    (hη : η ∉ ({ηs, ηs + 1, -1, 0, 1} : Set ℝ)) : ContinuousAt (linF κ d ηs u) η := by
  have hs0 : η ≠ ηs := fun h => hη (by simp [h])
  have hs1 : η + -1 ≠ ηs := fun h => hη (by
    have : η = ηs + 1 := by linarith
    simp [this])
  have h1 : η + 1 ≠ 0 := fun h => hη (by
    have : η = -1 := by linarith
    simp [this])
  have h0 : η ≠ 0 := fun h => hη (by simp [h])
  have h2 : η + -1 ≠ 0 := fun h => hη (by
    have : η = 1 := by linarith
    simp [this])
  have c0 : ContinuousAt u η := hu.continuousAt
  have c1 : ContinuousAt (fun y : ℝ => u (y + 1)) η :=
    (hu.comp (continuous_id.add continuous_const)).continuousAt
  have c2 : ContinuousAt (fun y : ℝ => u (y + -1)) η :=
    (hu.comp (continuous_id.add continuous_const)).continuousAt
  have p0 : ContinuousAt (fun y : ℝ => if 0 < y then u y else 0) η := continuousAt_pos_part hu h0
  have p1 : ContinuousAt (fun y : ℝ => if 0 < y + 1 then u (y + 1) else 0) η :=
    ContinuousAt.comp (g := fun z : ℝ => if 0 < z then u z else 0) (f := fun y : ℝ => y + 1)
      (continuousAt_pos_part hu h1) (continuous_id.add continuous_const).continuousAt
  have p2 : ContinuousAt (fun y : ℝ => if 0 < y + -1 then u (y + -1) else 0) η :=
    ContinuousAt.comp (g := fun z : ℝ => if 0 < z then u z else 0) (f := fun y : ℝ => y + -1)
      (continuousAt_pos_part hu h2) (continuous_id.add continuous_const).continuousAt
  have q0 : ContinuousAt (fun y : ℝ => if ηs ≤ y then u (y + 1) - u y else d) η :=
    continuousAt_ite_le (c1.sub c0) hs0
  have q2 : ContinuousAt (fun y : ℝ => if ηs ≤ y + -1 then u y - u (y + -1) else d) η := by
    have hg : ContinuousAt (fun z : ℝ => u (z + 1) - u z) (η + -1) :=
      ((hu.comp (continuous_id.add continuous_const)).sub hu).continuousAt
    have := ContinuousAt.comp (g := fun z : ℝ => if ηs ≤ z then u (z + 1) - u z else d)
      (f := fun y : ℝ => y + -1) (continuousAt_ite_le hg hs1)
      (continuous_id.add continuous_const).continuousAt
    refine this.congr (Eventually.of_forall fun y => ?_)
    have e : y + -1 + 1 = y := by ring
    simp only [Function.comp, e]
  unfold linF
  exact continuousAt_const.mul ((q0.sub q2).sub ((p1.sub (continuousAt_const.mul p0)).add p2))

theorem linF_finite (ηs : ℝ) : ({ηs, ηs + 1, -1, 0, 1} : Set ℝ).Finite := by simp

/-- The affine force is a compact forcing. -/
theorem linF_cforce {κ d ηs ηm B : ℝ} (hκ : 0 ≤ κ) (hηs : ηm ≤ -1 ∧ ηm ≤ ηs ∧ ηs ≤ 0)
    {u : ℝ → ℝ} (hu : Continuous u) (h : ∀ x, |u x| ≤ B) :
    CForce (fun η => ((linF κ d ηs u η : ℝ) : ℂ)) (-ηm) (κ * (8 * B + 2 * |d|)) := by
  refine ⟨by linarith [hηs.1], Complex.measurable_ofReal.comp (linF_measurable κ d ηs hu), fun t => ?_,
    fun t ht => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact linF_le hκ h t
  · have : t < ηm ∨ 1 < t := by
      rcases lt_abs.mp ht with h1 | h1
      · right; linarith [hηs.1]
      · left; linarith
    show ((linF κ d ηs u t : ℝ) : ℂ) = 0
    rw [linF_supp hηs u this, ofReal_zero]

/-- **Supersonic crack from a linear self-consistent force and the sign pattern.** -/
theorem supersonic_crack_of_linear_force {m kp w k k₁ ζ₁ s Bt q0 don ηs : ℝ}
    {Lp Lm : ℂ → ℂ} (W : SupWH k k₁ (m * w ^ 2) kp ζ₁ s Bt q0 Lp Lm) (hK : k₁ ≤ k)
    (hdon : 0 ≤ don) {f : ℝ → ℂ} {ℓ Mf : ℝ} (h : CForce f ℓ Mf) {S : Set ℝ} (hS : S.Finite)
    (hc : ∀ η : ℝ, η ∉ S → ContinuousAt f η)
    (hself : ∀ η : ℝ, f η = ((linF (k - k₁) don ηs (fun x =>
      (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re) η : ℝ) : ℂ))
    (hahead : ∀ x, ηs ≤ x →
      (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f (x + 1)).re
        - (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re ≤ don)
    (hbehind : ∀ x, x < ηs → don ≤
      (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f (x + 1)).re
        - (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re) :
    ∃ U2 : ℝ → ℝ, SteadyNonlinearCrack (biharmonic k k₁ don hdon) m kp w
      (fun η => (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f η).re)
      (fun η => (GY1c k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f η).re)
      U2 :=
  supersonic_crack_of_self_consistent_force W hK hdon h hS hc fun η => by
    rw [hself η, corrF_eq_linF (u := fun x =>
      (GYc k₁ (m * w ^ 2) kp 0 (k - k₁) s (supP k₁ (m * w ^ 2) ζ₁ Lp Lm) f x).re) hahead hbehind]

end LatticeFracture

/-
# The nonlinear correction of the bilinear force law as a compact forcing

`corrF κ d_on u` is `κ [ D min(Δu, d_on) - Δ₂ u₊ ]`: the part of the bilinear bond force that
is not in the mixed linear chain.  It is Lipschitz in the sup norm with constant `8 κ`,
continuous off `{-1, 0, 1}`, and its cut-off to `[-L, L]` is a compact forcing.
-/
import LatticeFracture.WienerHopf.ViscAssembly
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The correction of the bilinear force law. -/
noncomputable def corrF (κ don : ℝ) (u : ℝ → ℝ) (η : ℝ) : ℝ :=
  κ * (min (u (η + 1) - u η) don - min (u η - u (η + -1)) don
    - ((if 0 < η + 1 then u (η + 1) else 0) - 2 * (if 0 < η then u η else 0)
        + (if 0 < η + -1 then u (η + -1) else 0)))

/-- Its cut-off to `[-L, L]`, complex valued. -/
noncomputable def cutF (κ don L : ℝ) (u : ℝ → ℝ) (η : ℝ) : ℂ :=
  if |η| ≤ L then ((corrF κ don u η : ℝ) : ℂ) else 0

theorem abs_min_sub_min_le (a a' d : ℝ) : |min a d - min a' d| ≤ |a - a'| := by
  have := abs_min_sub_min_le_max a d a' d
  simpa using this

theorem abs_ite_sub_le (p : Prop) [Decidable p] (a a' : ℝ) :
    |(if p then a else 0) - (if p then a' else 0)| ≤ |a - a'| := by
  split_ifs
  · exact le_rfl
  · simp

theorem corrF_sub_le {κ don B : ℝ} (hκ : 0 ≤ κ) {u v : ℝ → ℝ} (h : ∀ x, |u x - v x| ≤ B)
    (η : ℝ) : |corrF κ don u η - corrF κ don v η| ≤ 8 * κ * B := by
  have m1 := (abs_min_sub_min_le (u (η + 1) - u η) (v (η + 1) - v η) don)
  have m2 := (abs_min_sub_min_le (u η - u (η + -1)) (v η - v (η + -1)) don)
  have i1 := (abs_ite_sub_le (0 < η + 1) (u (η + 1)) (v (η + 1))).trans (h _)
  have i2 := (abs_ite_sub_le (0 < η) (u η) (v η)).trans (h _)
  have i3 := (abs_ite_sub_le (0 < η + -1) (u (η + -1)) (v (η + -1))).trans (h _)
  have b1 := abs_le.mp (h (η + 1))
  have b2 := abs_le.mp (h η)
  have b3 := abs_le.mp (h (η + -1))
  have m1' : |min (u (η + 1) - u η) don - min (v (η + 1) - v η) don| ≤ 2 * B :=
    m1.trans (by rw [abs_le]; constructor <;> linarith)
  have m2' : |min (u η - u (η + -1)) don - min (v η - v (η + -1)) don| ≤ 2 * B :=
    m2.trans (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨p1, q1⟩ := abs_le.mp m1'
  obtain ⟨p2, q2⟩ := abs_le.mp m2'
  obtain ⟨p3, q3⟩ := abs_le.mp i1
  obtain ⟨p4, q4⟩ := abs_le.mp i2
  obtain ⟨p5, q5⟩ := abs_le.mp i3
  unfold corrF
  rw [← mul_sub, abs_mul, abs_of_nonneg hκ]
  have hin : |min (u (η + 1) - u η) don - min (u η - u (η + -1)) don
        - ((if 0 < η + 1 then u (η + 1) else 0) - 2 * (if 0 < η then u η else 0)
          + (if 0 < η + -1 then u (η + -1) else 0))
      - (min (v (η + 1) - v η) don - min (v η - v (η + -1)) don
        - ((if 0 < η + 1 then v (η + 1) else 0) - 2 * (if 0 < η then v η else 0)
          + (if 0 < η + -1 then v (η + -1) else 0)))| ≤ 8 * B := by
    rw [abs_le]; constructor <;> linarith
  calc κ * _ ≤ κ * (8 * B) := mul_le_mul_of_nonneg_left hin hκ
    _ = 8 * κ * B := by ring

theorem corrF_zero {κ don : ℝ} (hdon : 0 ≤ don) (η : ℝ) : corrF κ don (fun _ => 0) η = 0 := by
  unfold corrF
  simp [min_eq_left hdon]

theorem corrF_le {κ don B : ℝ} (hκ : 0 ≤ κ) (hdon : 0 ≤ don) {u : ℝ → ℝ} (h : ∀ x, |u x| ≤ B)
    (η : ℝ) : |corrF κ don u η| ≤ 8 * κ * B := by
  have := corrF_sub_le (don := don) hκ (u := u) (v := fun _ => 0) (B := B)
    (fun x => by simpa using h x) η
  rwa [corrF_zero hdon, sub_zero] at this

theorem corrF_measurable (κ don : ℝ) {u : ℝ → ℝ} (hu : Continuous u) :
    Measurable (corrF κ don u) := by
  have h0 : Measurable u := hu.measurable
  have h1 : Measurable fun η : ℝ => u (η + 1) := h0.comp (measurable_id.add_const 1)
  have h2 : Measurable fun η : ℝ => u (η + -1) := h0.comp (measurable_id.add_const (-1))
  have s0 : MeasurableSet {η : ℝ | 0 < η} := measurableSet_lt measurable_const measurable_id
  have s1 : MeasurableSet {η : ℝ | 0 < η + 1} :=
    measurableSet_lt measurable_const (measurable_id.add_const 1)
  have s2 : MeasurableSet {η : ℝ | 0 < η + -1} :=
    measurableSet_lt measurable_const (measurable_id.add_const (-1))
  unfold corrF
  refine Measurable.const_mul ?_ κ
  refine Measurable.sub (Measurable.sub ((h1.sub h0).min measurable_const)
    ((h0.sub h2).min measurable_const)) ?_
  exact ((Measurable.ite s1 h1 measurable_const).sub
    ((Measurable.ite s0 h0 measurable_const).const_mul 2)).add
    (Measurable.ite s2 h2 measurable_const)

theorem corrF_continuousAt (κ don : ℝ) {u : ℝ → ℝ} (hu : Continuous u) {η : ℝ} (h0 : η ≠ 0)
    (h1 : η + 1 ≠ 0) (h2 : η + -1 ≠ 0) : ContinuousAt (corrF κ don u) η := by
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
  unfold corrF
  exact continuousAt_const.mul ((((c1.sub c0).min continuousAt_const).sub
    ((c0.sub c2).min continuousAt_const)).sub ((p1.sub (continuousAt_const.mul p0)).add p2))

theorem cutF_sub_le {κ don L B : ℝ} (hκ : 0 ≤ κ) {u v : ℝ → ℝ} (h : ∀ x, |u x - v x| ≤ B)
    (η : ℝ) : ‖cutF κ don L u η - cutF κ don L v η‖ ≤ 8 * κ * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
  unfold cutF
  split_ifs
  · rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact corrF_sub_le hκ h η
  · simp only [sub_zero, norm_zero]; positivity

theorem cutF_congr {κ don L : ℝ} {u v : ℝ → ℝ} (h : ∀ x, |x| ≤ L + 1 → u x = v x) :
    cutF κ don L u = cutF κ don L v := by
  funext η
  unfold cutF
  split_ifs with hη
  · have a1 : |η + 1| ≤ L + 1 := (abs_add_le η 1).trans (by simp; linarith)
    have a2 : |η + -1| ≤ L + 1 := (abs_add_le η (-1)).trans (by simp; linarith)
    have a0 : |η| ≤ L + 1 := by linarith
    unfold corrF
    rw [h _ a1, h _ a2, h _ a0]
  · rfl

/-- The cut-off correction is a compact forcing. -/
theorem cutF_cforce {κ don L B : ℝ} (hκ : 0 ≤ κ) (hdon : 0 ≤ don) (hL : 0 ≤ L) {u : ℝ → ℝ}
    (hu : Continuous u) (h : ∀ x, |u x| ≤ B) : CForce (cutF κ don L u) L (8 * κ * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
  refine ⟨hL, ?_, fun t => ?_, fun t ht => ?_⟩
  · have s : MeasurableSet {η : ℝ | |η| ≤ L} :=
      measurableSet_le continuous_abs.measurable measurable_const
    exact Measurable.ite s (Complex.measurable_ofReal.comp (corrF_measurable κ don hu))
      measurable_const
  · unfold cutF
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact corrF_le hκ hdon h t
    · rw [norm_zero]; positivity
  · unfold cutF
    rw [if_neg (not_le.mpr ht)]

/-- The cut-off correction is continuous off `{-L, L, -1, 0, 1}`. -/
theorem cutF_continuousAt {κ don L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ} (hu : Continuous u) {η : ℝ}
    (hη : η ∉ ({-L, L, -1, 0, 1} : Set ℝ)) : ContinuousAt (cutF κ don L u) η := by
  have hmL : η ≠ -L := fun h => hη (by simp [h])
  have hpL : η ≠ L := fun h => hη (by simp [h])
  have h1 : η + 1 ≠ 0 := fun h => hη (by
    have : η = -1 := by linarith
    simp [this])
  have h0 : η ≠ 0 := fun h => hη (by simp [h])
  have h2 : η + -1 ≠ 0 := fun h => hη (by
    have : η = 1 := by linarith
    simp [this])
  have hne : |η| ≠ L := by
    intro h
    rcases (abs_eq hL).mp h with h | h
    · exact hpL h
    · exact hmL h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : cutF κ don L u =ᶠ[𝓝 η] fun y => ((corrF κ don u y : ℝ) : ℂ) := by
      have ho : IsOpen {y : ℝ | |y| < L} := isOpen_lt continuous_abs continuous_const
      filter_upwards [ho.mem_nhds hlt] with y hy
      unfold cutF
      rw [if_pos (le_of_lt hy)]
    exact (Complex.continuous_ofReal.continuousAt.comp
      (corrF_continuousAt κ don hu h0 h1 h2)).congr hev.symm
  · have hev : cutF κ don L u =ᶠ[𝓝 η] fun _ => (0 : ℂ) := by
      have ho : IsOpen {y : ℝ | L < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [ho.mem_nhds hgt] with y hy
      unfold cutF
      rw [if_neg (not_le.mpr hy)]
    exact continuousAt_const.congr hev.symm

theorem cutF_finite (L : ℝ) : ({-L, L, -1, 0, 1} : Set ℝ).Finite := by simp

end LatticeFracture

/-
The supersonic crack for every speed of an interval, from the union of adjacent boxes of
periods (`Range/Bm4` … `Range/Bp7`): periods `1 / w` from `1070491863757/10^12` to `1070588199757/10^12`,
which contains all speeds from `934066/10^6` to `934150/10^6`, that is Mach `1.86813` to
`1.86830` with respect to the sound speed `1/2` of the stretched (soft) chain.
-/
import LatticeFracture.Range.Bm4.Box
import LatticeFracture.Range.Bm3.Box
import LatticeFracture.Range.Bm2.Box
import LatticeFracture.Range.Bm1.Box
import LatticeFracture.Range.B0.Box
import LatticeFracture.Range.Bp1.Box
import LatticeFracture.Range.Bp2.Box
import LatticeFracture.Range.Bp3.Box
import LatticeFracture.Range.Bp4.Box
import LatticeFracture.Range.Bp5.Box
import LatticeFracture.Range.Bp6.Box
import LatticeFracture.Range.Bp7.Box

namespace LatticeFracture.Range

open LatticeFracture

/-- The crack for every speed whose period lies in the union of the boxes. -/
theorem crack_of_period (w : ℝ) (hw : 0 < w) (h1 : (1070491863757 : ℝ) / 10 ^ 12 ≤ 1 / w)
    (h2 : 1 / w ≤ (1070588199757 : ℝ) / 10 ^ 12) :
    ∃ (U U1 U2 : ℝ → ℝ) (ηs : ℝ),
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) w U U1 U2
      ∧ -18736 / 10 ^ 4 < ηs ∧ ηs < -18721 / 10 ^ 4
      ∧ (∀ η, ηs < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < ηs → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ -65048 / 10 ^ 5 < U 0 ∧ U 0 < -64971 / 10 ^ 5 := by
  by_cases c1 : 1 / w ≤ (1070499891757 : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := Bm4.crack_T w hw h1 c1
    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩
  push_neg at c1
  by_cases c2 : 1 / w ≤ (1070507919757 : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := Bm3.crack_T w hw c1.le c2
    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩
  push_neg at c2
  by_cases c3 : 1 / w ≤ (1070515947757 : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := Bm2.crack_T w hw c2.le c3
    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩
  push_neg at c3
  by_cases c4 : 1 / w ≤ (1070523975757 : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := Bm1.crack_T w hw c3.le c4
    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩
  push_neg at c4
  by_cases c5 : 1 / w ≤ (1070532003757 : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := B0.crack_T w hw c4.le c5
    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩
  push_neg at c5
  by_cases c6 : 1 / w ≤ (1070540031757 : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := Bp1.crack_T w hw c5.le c6
    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩
  push_neg at c6
  by_cases c7 : 1 / w ≤ (1070548059757 : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := Bp2.crack_T w hw c6.le c7
    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩
  push_neg at c7
  by_cases c8 : 1 / w ≤ (1070556087757 : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := Bp3.crack_T w hw c7.le c8
    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩
  push_neg at c8
  by_cases c9 : 1 / w ≤ (1070564115757 : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := Bp4.crack_T w hw c8.le c9
    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩
  push_neg at c9
  by_cases c10 : 1 / w ≤ (1070572143757 : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := Bp5.crack_T w hw c9.le c10
    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩
  push_neg at c10
  by_cases c11 : 1 / w ≤ (1070580171757 : ℝ) / 10 ^ 12
  · obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := Bp6.crack_T w hw c10.le c11
    exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
      by linarith only [t1], by linarith only [t2]⟩
  push_neg at c11
  obtain ⟨U, U1, U2, ηs, cr, a, b, s1, s2, d, t1, t2⟩ := Bp7.crack_T w hw c11.le h2
  exact ⟨U, U1, U2, ηs, cr, by linarith only [a], by linarith only [b], s1, s2, d,
    by linarith only [t1], by linarith only [t2]⟩

/-- **A steady supersonic crack exists at every speed from `0.934066` to `0.934150`**
(Mach `1.86813` to `1.86830`). -/
theorem supersonic_crack_exists_interval (w : ℝ) (h1 : 934066 / 10 ^ 6 ≤ w)
    (h2 : w ≤ 934150 / 10 ^ 6) :
    ∃ (U U1 U2 : ℝ → ℝ) (ηs : ℝ),
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) w U U1 U2
      ∧ -18736 / 10 ^ 4 < ηs ∧ ηs < -18721 / 10 ^ 4
      ∧ (∀ η, ηs < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < ηs → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ -65048 / 10 ^ 5 < U 0 ∧ U 0 < -64971 / 10 ^ 5 := by
  have hw : 0 < w := lt_of_lt_of_le (by norm_num) h1
  refine crack_of_period w hw ?_ ?_
  · rw [le_div_iff₀ hw]; linarith only [h2]
  · rw [div_le_iff₀ hw]; linarith only [h1]

/-- **The breaking stretch varies across the interval.**  At the slow end `934066/10^6` there is
a steady crack whose tip glue bond breaks at a stretch above `0.6504`, and at the fast end
`934150/10^6` one whose tip glue bond breaks at a stretch below `0.64979`. -/
theorem supersonic_breaking_stretch_ends :
    (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (934066 / 10 ^ 6)
        U U1 U2 ∧ U 0 < -65040 / 10 ^ 5)
    ∧ (∃ U U1 U2 : ℝ → ℝ,
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (934150 / 10 ^ 6)
        U U1 U2 ∧ -64979 / 10 ^ 5 < U 0) := by
  constructor
  · obtain ⟨U, U1, U2, -, cr, -, -, -, -, -, -, t2⟩ :=
      Bp7.crack_T (934066 / 10 ^ 6) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨U, U1, U2, cr, t2⟩
  · obtain ⟨U, U1, U2, -, cr, -, -, -, -, -, t1, -⟩ :=
      Bm4.crack_T (934150 / 10 ^ 6) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨U, U1, U2, cr, t1⟩

end LatticeFracture.Range

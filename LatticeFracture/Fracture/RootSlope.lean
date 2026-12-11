/-
# The strain slope on the first stiff spacing, from bond strains

The slope condition of `AffSol.pattern_of_root` (strain non-increasing towards the tip on
`[ηs + 1, ηs + 2]`) from bounds of the bond strains: by `AffSol.slope_integral` the slope at
`s ≥ ηs + 1` (`s ≤ -1`) is `k/b` times the mean strain of the bonds on `[s, s + 1]` minus that
of the bonds on `[s - 1, s]`.  The second interval contains bonds of the window, which only
need a lower bound; the other bonds are close to a multiple `r E` of a known profile.
-/
import LatticeFracture.Fracture.AffMonotone

namespace LatticeFracture

open Set Filter Topology MeasureTheory

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- The strain slope right of the window as a difference of mean strains. -/
theorem AffSol.slope_strain (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) {s : ℝ}
    (h1 : ηs + 1 ≤ s) (h2 : s ≤ -1) :
    b * (U1 s - U1 (s + 1))
      = k * ∫ t in (s - 1)..s, ((U (t + 1) - U t) - (U (t + 1 + 1) - U (t + 1))) := by
  rw [h.slope_integral hb h2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith)] at ht
  have a1 : t ∈ Ici ηs := by show ηs ≤ t; linarith [ht.1]
  have a2 : t + 1 ∈ Ici ηs := by show ηs ≤ t + 1; linarith [ht.1]
  show affBond k k₁ ηs d U t - affBond k k₁ ηs d U (t + 1) = _
  unfold affBond
  rw [if_pos a1, if_pos a2]
  ring

/-- **The slope condition from bond strains.**  `wL` bounds the strain of the window bonds
from below, the bonds right of the window are within `δ` of `r E`. -/
theorem AffSol.slope_nonpos (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 < k) (hb : 0 < b)
    {s wL r δ : ℝ} {Ef : ℝ → ℝ} (hE : Continuous Ef) (h1 : ηs + 1 ≤ s) (h2 : s ≤ ηs + 2)
    (h3 : s ≤ -1)
    (hw : ∀ t, ηs ≤ t → t ≤ ηs + 1 → wL ≤ U (t + 1) - U t)
    (hr : ∀ t, ηs + 1 ≤ t → t ≤ ηs + 3 → |U (t + 1) - U t - r * Ef t| ≤ δ)
    (hcond : 0 ≤ (ηs + 2 - s) * wL
      + r * ((∫ t in (ηs + 1)..s, Ef t) - ∫ t in s..(s + 1), Ef t) - δ * (s - ηs)) :
    U1 (s + 1) - U1 s ≤ 0 := by
  have hc := h.cont
  have hc1 : Continuous fun t : ℝ => U (t + 1) - U t := by fun_prop
  have hc2 : Continuous fun t : ℝ => U (t + 1 + 1) - U (t + 1) := by fun_prop
  have key := h.slope_strain hb.ne' h1 h3
  have e0 : ∫ t in (s - 1)..s, ((U (t + 1) - U t) - (U (t + 1 + 1) - U (t + 1)))
      = (∫ t in (s - 1)..s, (U (t + 1) - U t)) - ∫ t in s..(s + 1), (U (t + 1) - U t) := by
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    congr 1
    have := intervalIntegral.integral_comp_add_right (a := s - 1) (b := s)
      (fun t => U (t + 1) - U t) 1
    simp only [sub_add_cancel] at this
    exact this
  have e1 : ∫ t in (s - 1)..s, (U (t + 1) - U t)
      = (∫ t in (s - 1)..(ηs + 1), (U (t + 1) - U t)) + ∫ t in (ηs + 1)..s, (U (t + 1) - U t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable _ _)
      (hc1.intervalIntegrable _ _)).symm
  -- the window part
  have w1 : (ηs + 2 - s) * wL ≤ ∫ t in (s - 1)..(ηs + 1), (U (t + 1) - U t) := by
    have hcw : Continuous fun _ : ℝ => wL := continuous_const
    have := intervalIntegral.integral_mono_on (μ := volume) (a := s - 1) (b := ηs + 1)
      (by linarith) (hcw.intervalIntegrable _ _) (hc1.intervalIntegrable _ _)
      (fun t ht => hw t (by linarith [ht.1]) ht.2)
    rw [intervalIntegral.integral_const] at this
    refine le_trans (le_of_eq ?_) this
    simp only [smul_eq_mul]; ring
  -- the bonds right of the window
  have hrE : Continuous fun t : ℝ => r * Ef t := continuous_const.mul hE
  have hcδ : Continuous fun _ : ℝ => δ := continuous_const
  have hlo : Continuous fun t : ℝ => r * Ef t - δ := hrE.sub hcδ
  have hup : Continuous fun t : ℝ => r * Ef t + δ := hrE.add hcδ
  have w2 : r * (∫ t in (ηs + 1)..s, Ef t) - δ * (s - ηs - 1)
      ≤ ∫ t in (ηs + 1)..s, (U (t + 1) - U t) := by
    have := intervalIntegral.integral_mono_on (μ := volume) (a := ηs + 1) (b := s) h1
      (hlo.intervalIntegrable _ _) (hc1.intervalIntegrable _ _)
      (fun t ht => by
        have := (abs_le.mp (hr t ht.1 (by linarith [ht.2]))).1
        show r * Ef t - δ ≤ U (t + 1) - U t
        linarith)
    have e : ∫ t in (ηs + 1)..s, (r * Ef t - δ)
        = r * (∫ t in (ηs + 1)..s, Ef t) - δ * (s - ηs - 1) := by
      rw [intervalIntegral.integral_sub (hrE.intervalIntegrable _ _) (hcδ.intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul]; ring
    rw [e] at this
    exact this
  have w3 : ∫ t in s..(s + 1), (U (t + 1) - U t)
      ≤ r * (∫ t in s..(s + 1), Ef t) + δ := by
    have := intervalIntegral.integral_mono_on (μ := volume) (a := s) (b := s + 1) (by linarith)
      (hc1.intervalIntegrable _ _) (hup.intervalIntegrable _ _)
      (fun t ht => by
        have := (abs_le.mp (hr t (by linarith [ht.1]) (by linarith [ht.2]))).2
        show U (t + 1) - U t ≤ r * Ef t + δ
        linarith)
    have e : ∫ t in s..(s + 1), (r * Ef t + δ) = r * (∫ t in s..(s + 1), Ef t) + δ := by
      rw [intervalIntegral.integral_add (hrE.intervalIntegrable _ _) (hcδ.intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul]; ring
    rw [e] at this
    exact this
  have hpos : 0 ≤ ∫ t in (s - 1)..s, ((U (t + 1) - U t) - (U (t + 1 + 1) - U (t + 1))) := by
    rw [e0, e1]; nlinarith
  have : 0 ≤ b * (U1 s - U1 (s + 1)) := by rw [key]; exact mul_nonneg hk.le hpos
  have := nonneg_of_mul_nonneg_right this hb
  linarith

end LatticeFracture

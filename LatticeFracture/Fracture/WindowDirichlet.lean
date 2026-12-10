/-
# The strain on the window from its two end values

On the window `(ηs, ηs + 1)` (with `ηs ≤ -2`, so that no glue acts) the strain
`e(s) = U(s + 1) - U(s)` obeys `b e'' + 2 k e = k e(s + 1) + k₁ e(s - 1) + (k - k₁) d`: an
oscillator of frequency `ν = √(2k/b)`, driven by the strain one spacing ahead (stiff region)
and one spacing behind (wake).  Since `ν < π`, the Dirichlet problem on the unit interval has
a one-signed Green function.  `dirichlet_osc` is the exact identity, `dirichlet_osc_le/_ge`
the resulting one-sided bounds, and `AffSol.window_dirichlet_le/_ge` bound the strain of every
window bond by the strains of the switch bond and of the bond at the right end of the window
and by the range of the drive.  `AffSol.window_strain_le/_ge` are the forms used in the
a-priori bound system: no explicit integral over the window is needed.
-/
import LatticeFracture.Fracture.WindowOsc
import LatticeFracture.Fracture.AffMonotone

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

theorem integral_sin_fwd {u x ν : ℝ} (hν : ν ≠ 0) :
    ∫ t in u..x, sin (ν * (t - u)) = (1 - cos (ν * (x - u))) / ν := by
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => -cos (ν * (s - u)) / ν) (f' := fun s : ℝ => sin (ν * (s - u)))
    (a := u) (b := x)
    (fun t _ => by
      have h0 : HasDerivAt (fun s : ℝ => ν * (s - u)) ν t := by
        simpa using ((hasDerivAt_id t).sub_const u).const_mul ν
      have hco := (h0.cos.neg.div_const ν)
      exact hco.congr_deriv (by field_simp))
    ((by fun_prop : Continuous fun s : ℝ => sin (ν * (s - u))).intervalIntegrable _ _)
  rw [key]
  simp only [sub_self, mul_zero, cos_zero]
  ring

theorem integral_sin_bwd {x w ν : ℝ} (hν : ν ≠ 0) :
    ∫ t in x..w, sin (ν * (w - t)) = (1 - cos (ν * (w - x))) / ν := by
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => cos (ν * (w - s)) / ν) (f' := fun s : ℝ => sin (ν * (w - s)))
    (a := x) (b := w)
    (fun t _ => by
      have h0 : HasDerivAt (fun s : ℝ => ν * (w - s)) (-ν) t := by
        simpa using ((hasDerivAt_id t).const_sub w).const_mul ν
      have hco := (h0.cos.div_const ν)
      exact hco.congr_deriv (by field_simp))
    ((by fun_prop : Continuous fun s : ℝ => sin (ν * (w - s))).intervalIntegrable _ _)
  rw [key]
  simp only [sub_self, mul_zero, cos_zero]
  ring

/-- **Dirichlet identity for an oscillator on `[u, w]`**: the value at an inner point from
the two end values and the drive `f'' + ν² f`, with the kernel
`sin (ν (w - x)) sin (ν (t - u))` left of `x` and `sin (ν (x - u)) sin (ν (w - t))` right of
it. -/
theorem dirichlet_osc {f f1 g : ℝ → ℝ} {E : Set ℝ} {u x w ν : ℝ} (hux : u ≤ x) (hxw : x ≤ w)
    (hf : ∀ y, HasDerivAt f (f1 y) y) (hf1 : Continuous f1) (hE : E.Countable)
    (hf2 : ∀ y, y ∉ E → u < y → y < w → HasDerivAt f1 (g y) y)
    (hg : IntervalIntegrable g volume u w) :
    ν * f x * sin (ν * (w - u))
      = ν * f u * sin (ν * (w - x)) + ν * f w * sin (ν * (x - u))
        - sin (ν * (w - x)) * (∫ t in u..x, sin (ν * (t - u)) * (g t + ν ^ 2 * f t))
        - sin (ν * (x - u)) * ∫ t in x..w, sin (ν * (w - t)) * (g t + ν ^ 2 * f t) := by
  have huw : u ≤ w := hux.trans hxw
  have hg1 : IntervalIntegrable g volume u x :=
    hg.mono_set (by rw [uIcc_of_le hux, uIcc_of_le huw]; exact Icc_subset_Icc_right hxw)
  have hg2 : IntervalIntegrable g volume x w :=
    hg.mono_set (by rw [uIcc_of_le hxw, uIcc_of_le huw]; exact Icc_subset_Icc_left hux)
  have G1 := green_interval (v := fun t => sin (ν * (t - u)))
    (v1 := fun t => ν * cos (ν * (t - u))) (v2 := fun t => -ν ^ 2 * sin (ν * (t - u)))
    hux hf hf1 hE (fun y hy h1 h2 => hf2 y hy h1 (by linarith)) hg1
    (fun t => by
      have h0 : HasDerivAt (fun s : ℝ => ν * (s - u)) ν t := by
        simpa using ((hasDerivAt_id t).sub_const u).const_mul ν
      exact h0.sin.congr_deriv (by ring))
    (fun t => by
      have h0 : HasDerivAt (fun s : ℝ => ν * (s - u)) ν t := by
        simpa using ((hasDerivAt_id t).sub_const u).const_mul ν
      exact (h0.cos.const_mul ν).congr_deriv (by ring))
    (by fun_prop)
  have G2 := green_interval (v := fun t => sin (ν * (w - t)))
    (v1 := fun t => -ν * cos (ν * (w - t))) (v2 := fun t => -ν ^ 2 * sin (ν * (w - t)))
    hxw hf hf1 hE (fun y hy h1 h2 => hf2 y hy (by linarith) h2) hg2
    (fun t => by
      have h0 : HasDerivAt (fun s : ℝ => ν * (w - s)) (-ν) t := by
        simpa using ((hasDerivAt_id t).const_sub w).const_mul ν
      exact h0.sin.congr_deriv (by ring))
    (fun t => by
      have h0 : HasDerivAt (fun s : ℝ => ν * (w - s)) (-ν) t := by
        simpa using ((hasDerivAt_id t).const_sub w).const_mul ν
      exact (h0.cos.const_mul (-ν)).congr_deriv (by ring))
    (by fun_prop)
  have e1 : ∫ s in u..x, (f s * (-ν ^ 2 * sin (ν * (s - u))) - sin (ν * (s - u)) * g s)
      = -∫ t in u..x, sin (ν * (t - u)) * (g t + ν ^ 2 * f t) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have e2 : ∫ s in x..w, (f s * (-ν ^ 2 * sin (ν * (w - s))) - sin (ν * (w - s)) * g s)
      = -∫ t in x..w, sin (ν * (w - t)) * (g t + ν ^ 2 * f t) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [e1] at G1
  rw [e2] at G2
  simp only [sub_self, mul_zero, cos_zero, sin_zero, mul_one] at G1 G2
  have hS : sin (ν * (w - u))
      = sin (ν * (x - u)) * cos (ν * (w - x)) + cos (ν * (x - u)) * sin (ν * (w - x)) := by
    rw [← sin_add]
    ring_nf
  linear_combination (ν * f x) * hS - sin (ν * (w - x)) * G1 - sin (ν * (x - u)) * G2

section bounds

variable {f f1 g : ℝ → ℝ} {E : Set ℝ} {u x w ν ρ : ℝ}

private theorem dirichlet_parts (hux : u ≤ x) (hxw : x ≤ w)
    (hf : ∀ y, HasDerivAt f (f1 y) y) (hg : IntervalIntegrable g volume u w) :
    IntervalIntegrable (fun t => sin (ν * (t - u)) * (g t + ν ^ 2 * f t)) volume u x ∧
    IntervalIntegrable (fun t => sin (ν * (w - t)) * (g t + ν ^ 2 * f t)) volume x w := by
  have huw : u ≤ w := hux.trans hxw
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  have hg1 : IntervalIntegrable g volume u x :=
    hg.mono_set (by rw [uIcc_of_le hux, uIcc_of_le huw]; exact Icc_subset_Icc_right hxw)
  have hg2 : IntervalIntegrable g volume x w :=
    hg.mono_set (by rw [uIcc_of_le hxw, uIcc_of_le huw]; exact Icc_subset_Icc_left hux)
  have hcf : Continuous fun t => ν ^ 2 * f t := continuous_const.mul hc
  exact ⟨(hg1.add (hcf.intervalIntegrable _ _)).continuousOn_mul
      (by fun_prop : Continuous fun t : ℝ => sin (ν * (t - u))).continuousOn,
    (hg2.add (hcf.intervalIntegrable _ _)).continuousOn_mul
      (by fun_prop : Continuous fun t : ℝ => sin (ν * (w - t))).continuousOn⟩

/-- **Upper bound from the Dirichlet identity** when the drive is at least `ρ`. -/
theorem dirichlet_osc_le (hux : u ≤ x) (hxw : x ≤ w)
    (hf : ∀ y, HasDerivAt f (f1 y) y) (hf1 : Continuous f1) (hE : E.Countable)
    (hf2 : ∀ y, y ∉ E → u < y → y < w → HasDerivAt f1 (g y) y)
    (hg : IntervalIntegrable g volume u w) (hν : 0 < ν) (hπ : ν * (w - u) ≤ π)
    (hlo : ∀ t, u < t → t < w → ρ ≤ g t + ν ^ 2 * f t) :
    ν ^ 2 * f x * sin (ν * (w - u))
      ≤ ν ^ 2 * f u * sin (ν * (w - x)) + ν ^ 2 * f w * sin (ν * (x - u))
        - ρ * (sin (ν * (w - x)) + sin (ν * (x - u)) - sin (ν * (w - u))) := by
  have key := dirichlet_osc (ν := ν) hux hxw hf hf1 hE hf2 hg
  obtain ⟨i1, i2⟩ := dirichlet_parts (ν := ν) hux hxw hf hg
  have hs1 : 0 ≤ sin (ν * (x - u)) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hν.le (by linarith))
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) hν.le) hπ)
  have hs2 : 0 ≤ sin (ν * (w - x)) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hν.le (by linarith))
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) hν.le) hπ)
  have m1 : ρ * ((1 - cos (ν * (x - u))) / ν)
      ≤ ∫ t in u..x, sin (ν * (t - u)) * (g t + ν ^ 2 * f t) := by
    rw [← integral_sin_fwd hν.ne', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hux
      (((by fun_prop : Continuous fun t : ℝ => ρ * sin (ν * (t - u)))).intervalIntegrable _ _)
      i1 fun t ht => ?_
    have hs : 0 ≤ sin (ν * (t - u)) :=
      sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hν.le (by linarith [ht.1]))
        (le_trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hν.le) hπ)
    have := mul_le_mul_of_nonneg_left (hlo t ht.1 (by linarith [ht.2])) hs
    linarith
  have m2 : ρ * ((1 - cos (ν * (w - x))) / ν)
      ≤ ∫ t in x..w, sin (ν * (w - t)) * (g t + ν ^ 2 * f t) := by
    rw [← integral_sin_bwd hν.ne', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hxw
      (((by fun_prop : Continuous fun t : ℝ => ρ * sin (ν * (w - t)))).intervalIntegrable _ _)
      i2 fun t ht => ?_
    have hs : 0 ≤ sin (ν * (w - t)) :=
      sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hν.le (by linarith [ht.2]))
        (le_trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hν.le) hπ)
    have := mul_le_mul_of_nonneg_left (hlo t (by linarith [ht.1]) ht.2) hs
    linarith
  have hS : sin (ν * (w - u))
      = sin (ν * (x - u)) * cos (ν * (w - x)) + cos (ν * (x - u)) * sin (ν * (w - x)) := by
    rw [← sin_add]
    ring_nf
  have n1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg hν.le hs2)
  have n2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg hν.le hs1)
  have q1 : ν * sin (ν * (w - x)) * (ρ * ((1 - cos (ν * (x - u))) / ν))
      = sin (ν * (w - x)) * ρ * (1 - cos (ν * (x - u))) := by
    field_simp
  have q2 : ν * sin (ν * (x - u)) * (ρ * ((1 - cos (ν * (w - x))) / ν))
      = sin (ν * (x - u)) * ρ * (1 - cos (ν * (w - x))) := by
    field_simp
  rw [q1] at n1
  rw [q2] at n2
  have e : ν ^ 2 * f x * sin (ν * (w - u))
      = ν ^ 2 * f u * sin (ν * (w - x)) + ν ^ 2 * f w * sin (ν * (x - u))
        - ν * sin (ν * (w - x)) * (∫ t in u..x, sin (ν * (t - u)) * (g t + ν ^ 2 * f t))
        - ν * sin (ν * (x - u)) * ∫ t in x..w, sin (ν * (w - t)) * (g t + ν ^ 2 * f t) := by
    linear_combination ν * key
  have e2 : ρ * (sin (ν * (w - x)) + sin (ν * (x - u)) - sin (ν * (w - u)))
      = sin (ν * (w - x)) * ρ * (1 - cos (ν * (x - u)))
        + sin (ν * (x - u)) * ρ * (1 - cos (ν * (w - x))) := by
    rw [hS]
    ring
  rw [e, e2]
  linarith [n1, n2]

/-- **Lower bound from the Dirichlet identity** when the drive is at most `ρ`. -/
theorem dirichlet_osc_ge (hux : u ≤ x) (hxw : x ≤ w)
    (hf : ∀ y, HasDerivAt f (f1 y) y) (hf1 : Continuous f1) (hE : E.Countable)
    (hf2 : ∀ y, y ∉ E → u < y → y < w → HasDerivAt f1 (g y) y)
    (hg : IntervalIntegrable g volume u w) (hν : 0 < ν) (hπ : ν * (w - u) ≤ π)
    (hhi : ∀ t, u < t → t < w → g t + ν ^ 2 * f t ≤ ρ) :
    ν ^ 2 * f u * sin (ν * (w - x)) + ν ^ 2 * f w * sin (ν * (x - u))
        - ρ * (sin (ν * (w - x)) + sin (ν * (x - u)) - sin (ν * (w - u)))
      ≤ ν ^ 2 * f x * sin (ν * (w - u)) := by
  have key := dirichlet_osc_le (f := fun y => -f y) (f1 := fun y => -f1 y) (g := fun y => -g y)
    (ρ := -ρ) (E := E) (ν := ν) hux hxw (fun y => (hf y).neg) hf1.neg hE
    (fun y hy h1 h2 => (hf2 y hy h1 h2).neg) hg.neg hν hπ
    (fun t h1 h2 => by have := hhi t h1 h2; linarith)
  linarith

end bounds

/-- A linear function on the polygon `0 ≤ w₁, w₂ ≤ 1`, `1 ≤ w₁ + w₂ ≤ 1 + c` is at most its
largest vertex value. -/
theorem poly_max_le {α β w₁ w₂ c M : ℝ} (h1 : 0 ≤ w₁) (h1' : w₁ ≤ 1) (h2 : 0 ≤ w₂)
    (h2' : w₂ ≤ 1) (hs : 1 ≤ w₁ + w₂) (hc : w₁ + w₂ ≤ 1 + c)
    (hα : α ≤ M) (hβ : β ≤ M) (hαβ : α + c * β ≤ M) (hβα : c * α + β ≤ M) :
    α * w₁ + β * w₂ ≤ M := by
  rcases le_total 0 α with ha | ha <;> rcases le_total 0 β with hb | hb
  · rcases le_total β α with hab | hab
    · have t1 := mul_le_mul_of_nonneg_left hc hb
      have t2 := mul_le_mul_of_nonneg_left h1' (sub_nonneg.mpr hab)
      nlinarith
    · have t1 := mul_le_mul_of_nonneg_left hc ha
      have t2 := mul_le_mul_of_nonneg_left h2' (sub_nonneg.mpr hab)
      nlinarith
  · have t1 := mul_le_mul_of_nonneg_left h1' (by linarith : 0 ≤ α - β)
    have t2 := mul_le_mul_of_nonpos_left hs hb
    nlinarith
  · have t1 := mul_le_mul_of_nonneg_left h2' (by linarith : 0 ≤ β - α)
    have t2 := mul_le_mul_of_nonpos_left hs ha
    nlinarith
  · rcases le_total β α with hab | hab
    · have t2 := mul_le_mul_of_nonpos_left hs ha
      have t1 := mul_nonneg h2 (sub_nonneg.mpr hab)
      nlinarith
    · have t2 := mul_le_mul_of_nonpos_left hs hb
      have t1 := mul_nonneg h1 (sub_nonneg.mpr hab)
      nlinarith

/-- For two angles `θ₁, θ₂ ≥ 0` with sum at most `π/2`: each sine is at most the sine of the
sum, and the sum of the sines lies between `sin (θ₁ + θ₂)` and `2 sin ((θ₁ + θ₂)/2)`. -/
theorem sin_pair_bounds {θ₁ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂) (hs : θ₁ + θ₂ ≤ π / 2) :
    sin θ₁ ≤ sin (θ₁ + θ₂) ∧ sin θ₂ ≤ sin (θ₁ + θ₂) ∧
    sin (θ₁ + θ₂) ≤ sin θ₁ + sin θ₂ ∧ sin θ₁ + sin θ₂ ≤ 2 * sin ((θ₁ + θ₂) / 2) := by
  have hpi := pi_pos
  have s1 : 0 ≤ sin θ₁ := sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
  have s2 : 0 ≤ sin θ₂ := sin_nonneg_of_nonneg_of_le_pi h2 (by linarith)
  refine ⟨sin_le_sin_of_le_of_le_pi_div_two (by linarith) hs (by linarith),
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) hs (by linarith), ?_, ?_⟩
  · rw [sin_add]
    nlinarith [cos_le_one θ₁, cos_le_one θ₂]
  · have e1 : θ₁ = (θ₁ + θ₂) / 2 + (θ₁ - θ₂) / 2 := by ring
    have e2 : θ₂ = (θ₁ + θ₂) / 2 - (θ₁ - θ₂) / 2 := by ring
    have hh : 0 ≤ sin ((θ₁ + θ₂) / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have key : sin θ₁ + sin θ₂ = 2 * sin ((θ₁ + θ₂) / 2) * cos ((θ₁ - θ₂) / 2) := by
      have k0 : sin ((θ₁ + θ₂) / 2 + (θ₁ - θ₂) / 2) + sin ((θ₁ + θ₂) / 2 - (θ₁ - θ₂) / 2)
          = 2 * sin ((θ₁ + θ₂) / 2) * cos ((θ₁ - θ₂) / 2) := by
        rw [sin_add, sin_sub]
        ring
      rw [← e1, ← e2] at k0
      exact k0
    rw [key]
    nlinarith [cos_le_one ((θ₁ - θ₂) / 2)]

section aff

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- **Second derivative of the strain on the window**: for `ηs < y < ηs + 1 ≤ -1`,
`b e'' = k e(y + 1) - 2 k e(y) + k₁ e(y - 1) + (k - k₁) d`. -/
theorem AffSol.strain_second (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2) {y : ℝ}
    (hy : y ∉ E) (hy1 : y + 1 ∉ E) (h1 : ηs < y) (h2 : y < ηs + 1) :
    HasDerivAt (fun s => U1 (s + 1) - U1 s)
      ((k * (U (y + 2) - U (y + 1)) - 2 * k * (U (y + 1) - U y) + k₁ * (U y - U (y - 1))
        + (k - k₁) * d) / b) y := by
  have d1 := (h.deriv2 (y + 1) hy1).comp_add_const y 1
  have d0 := h.deriv2 y hy
  have r1 := rhsA_eq_affBond k k₁ kp ηs d U (t := y + 1) (by linarith)
  have r0 := rhsA_eq_affBond k k₁ kp ηs d U (t := y) (by linarith)
  have a1 : affBond k k₁ ηs d U (y + 1) = k * (U (y + 2) - U (y + 1)) := by
    unfold affBond
    rw [if_pos (by simp only [mem_Ici]; linarith), show y + 1 + 1 = y + 2 by ring]
    ring
  have a0 : affBond k k₁ ηs d U y = k * (U (y + 1) - U y) := by
    unfold affBond
    rw [if_pos (by simp only [mem_Ici]; linarith)]
    ring
  have am : affBond k k₁ ηs d U (y - 1) = k₁ * (U y - U (y - 1)) + (k - k₁) * d := by
    unfold affBond
    rw [if_neg (by simp only [mem_Ici]; linarith), sub_add_cancel]
    ring
  rw [show y + 1 - 1 = y by ring] at r1
  rw [r1, a1, a0] at d1
  rw [r0, a0, am] at d0
  exact (d1.sub d0).congr_deriv (by ring)

private theorem AffSol.window_dirichlet_setup (h : AffSol k k₁ kp b ηs d ε E U U1) :
    (∀ y, HasDerivAt (fun s => U (s + 1) - U s - d) (U1 (y + 1) - U1 y) y) ∧
    Continuous (fun y => U1 (y + 1) - U1 y) ∧ (E ∪ (fun y => y - 1) '' E).Countable ∧
    Continuous (fun y => (k * (U (y + 2) - U (y + 1)) - 2 * k * (U (y + 1) - U y)
      + k₁ * (U y - U (y - 1)) + (k - k₁) * d) / b) := by
  have hc := h.cont
  refine ⟨fun y => ?_, ?_, h.count.union (h.count.image _), ?_⟩
  · exact (((h.deriv (y + 1)).comp_add_const y 1).sub (h.deriv y)).sub_const d
  · exact (h.cont1.comp (continuous_id.add continuous_const)).sub h.cont1
  · have c2 : Continuous fun y : ℝ => U (y + 2) := hc.comp (continuous_id.add continuous_const)
    have c1 : Continuous fun y : ℝ => U (y + 1) := hc.comp (continuous_id.add continuous_const)
    have cm : Continuous fun y : ℝ => U (y - 1) := hc.comp (continuous_id.sub continuous_const)
    fun_prop

/-- **The strain of a window bond from above**: with `ν² b = 2k`, `ν ≤ π`, and the drive
`k (e(t + 1) - d) + k₁ (e(t - 1) - d)` at least `R` on the window. -/
theorem AffSol.window_dirichlet_le (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2)
    (hb : 0 < b) {ν R x : ℝ} (hν : 0 < ν) (hπ : ν ≤ π) (hνb : ν ^ 2 * b = 2 * k)
    (hx1 : ηs ≤ x) (hx2 : x ≤ ηs + 1)
    (hlo : ∀ t, ηs < t → t < ηs + 1 →
      R ≤ k * (U (t + 2) - U (t + 1) - d) + k₁ * (U t - U (t - 1) - d)) :
    2 * k * (U (x + 1) - U x - d) * sin ν
      ≤ 2 * k * (U (ηs + 1) - U ηs - d) * sin (ν * (ηs + 1 - x))
        + 2 * k * (U (ηs + 2) - U (ηs + 1) - d) * sin (ν * (x - ηs))
        - R * (sin (ν * (ηs + 1 - x)) + sin (ν * (x - ηs)) - sin ν) := by
  obtain ⟨hf, hf1, hE, hgc⟩ := h.window_dirichlet_setup (k := k) (k₁ := k₁) (b := b) (d := d)
  have key := dirichlet_osc_le (ρ := R / b) (ν := ν) hx1 hx2 hf hf1 hE
    (fun y hy h1 h2 => h.strain_second hηs (fun hh => hy (Or.inl hh))
      (fun hh => hy (Or.inr ⟨y + 1, hh, by ring⟩)) h1 h2)
    (hgc.intervalIntegrable _ _) hν (by rw [show ηs + 1 - ηs = 1 by ring, mul_one]; exact hπ)
    (fun t h1 h2 => by
      have h0 := hlo t h1 h2
      have hν2 : ν ^ 2 = 2 * k / b := by field_simp; linarith
      rw [hν2, div_le_iff₀ hb]
      have e : ((k * (U (t + 2) - U (t + 1)) - 2 * k * (U (t + 1) - U t)
          + k₁ * (U t - U (t - 1)) + (k - k₁) * d) / b + 2 * k / b * (U (t + 1) - U t - d)) * b
          = k * (U (t + 2) - U (t + 1) - d) + k₁ * (U t - U (t - 1) - d) := by
        field_simp
        ring
      rw [e]
      exact h0)
  rw [show ηs + 1 - ηs = 1 by ring, mul_one, show ηs + 1 + 1 = ηs + 2 by ring] at key
  have e3 : b * (R / b * (sin (ν * (ηs + 1 - x)) + sin (ν * (x - ηs)) - sin ν))
      = R * (sin (ν * (ηs + 1 - x)) + sin (ν * (x - ηs)) - sin ν) := by
    field_simp
  have key2 := mul_le_mul_of_nonneg_left key hb.le
  rw [← hνb]
  linarith [key2, e3]

/-- **The strain of a window bond from below**, drive at most `R`. -/
theorem AffSol.window_dirichlet_ge (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2)
    (hb : 0 < b) {ν R x : ℝ} (hν : 0 < ν) (hπ : ν ≤ π) (hνb : ν ^ 2 * b = 2 * k)
    (hx1 : ηs ≤ x) (hx2 : x ≤ ηs + 1)
    (hhi : ∀ t, ηs < t → t < ηs + 1 →
      k * (U (t + 2) - U (t + 1) - d) + k₁ * (U t - U (t - 1) - d) ≤ R) :
    2 * k * (U (ηs + 1) - U ηs - d) * sin (ν * (ηs + 1 - x))
        + 2 * k * (U (ηs + 2) - U (ηs + 1) - d) * sin (ν * (x - ηs))
        - R * (sin (ν * (ηs + 1 - x)) + sin (ν * (x - ηs)) - sin ν)
      ≤ 2 * k * (U (x + 1) - U x - d) * sin ν := by
  obtain ⟨hf, hf1, hE, hgc⟩ := h.window_dirichlet_setup (k := k) (k₁ := k₁) (b := b) (d := d)
  have key := dirichlet_osc_ge (ρ := R / b) (ν := ν) hx1 hx2 hf hf1 hE
    (fun y hy h1 h2 => h.strain_second hηs (fun hh => hy (Or.inl hh))
      (fun hh => hy (Or.inr ⟨y + 1, hh, by ring⟩)) h1 h2)
    (hgc.intervalIntegrable _ _) hν (by rw [show ηs + 1 - ηs = 1 by ring, mul_one]; exact hπ)
    (fun t h1 h2 => by
      have h0 := hhi t h1 h2
      have hν2 : ν ^ 2 = 2 * k / b := by field_simp; linarith
      rw [hν2, le_div_iff₀ hb]
      have e : ((k * (U (t + 2) - U (t + 1)) - 2 * k * (U (t + 1) - U t)
          + k₁ * (U t - U (t - 1)) + (k - k₁) * d) / b + 2 * k / b * (U (t + 1) - U t - d)) * b
          = k * (U (t + 2) - U (t + 1) - d) + k₁ * (U t - U (t - 1) - d) := by
        field_simp
        ring
      rw [e]
      exact h0)
  rw [show ηs + 1 - ηs = 1 by ring, mul_one, show ηs + 1 + 1 = ηs + 2 by ring] at key
  have e3 : b * (R / b * (sin (ν * (ηs + 1 - x)) + sin (ν * (x - ηs)) - sin ν))
      = R * (sin (ν * (ηs + 1 - x)) + sin (ν * (x - ηs)) - sin ν) := by
    field_simp
  have key2 := mul_le_mul_of_nonneg_left key hb.le
  rw [← hνb]
  linarith [key2, e3]

end aff

private theorem window_weights {ν ηs x c : ℝ} (hν : 0 < ν) (hπ : ν ≤ π / 2)
    (hc : 2 * sin (ν / 2) ≤ (1 + c) * sin ν) (hx1 : ηs ≤ x) (hx2 : x ≤ ηs + 1) :
    0 < sin ν ∧ 0 ≤ sin (ν * (ηs + 1 - x)) / sin ν ∧ sin (ν * (ηs + 1 - x)) / sin ν ≤ 1 ∧
    0 ≤ sin (ν * (x - ηs)) / sin ν ∧ sin (ν * (x - ηs)) / sin ν ≤ 1 ∧
    1 ≤ sin (ν * (ηs + 1 - x)) / sin ν + sin (ν * (x - ηs)) / sin ν ∧
    sin (ν * (ηs + 1 - x)) / sin ν + sin (ν * (x - ηs)) / sin ν ≤ 1 + c := by
  have hpi := pi_pos
  have hS : 0 < sin ν := sin_pos_of_pos_of_lt_pi hν (by linarith)
  have t1 : 0 ≤ ν * (x - ηs) := mul_nonneg hν.le (by linarith)
  have t2 : 0 ≤ ν * (ηs + 1 - x) := mul_nonneg hν.le (by linarith)
  have ts : ν * (x - ηs) + ν * (ηs + 1 - x) = ν := by ring
  obtain ⟨b1, b2, b3, b4⟩ := sin_pair_bounds t1 t2 (by rw [ts]; exact hπ)
  rw [ts] at b1 b2 b3 b4
  have s1 : 0 ≤ sin (ν * (x - ηs)) := sin_nonneg_of_nonneg_of_le_pi t1 (by nlinarith)
  have s2 : 0 ≤ sin (ν * (ηs + 1 - x)) := sin_nonneg_of_nonneg_of_le_pi t2 (by nlinarith)
  refine ⟨hS, div_nonneg s2 hS.le, (div_le_one hS).mpr b2, div_nonneg s1 hS.le,
    (div_le_one hS).mpr b1, ?_, ?_⟩
  · rw [← add_div, le_div_iff₀ hS]
    linarith
  · rw [← add_div, div_le_iff₀ hS]
    linarith

section aff2

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- **Upper bound of the strain on the window** from the strain `φ + d` of the switch bond,
the strain `h₁ + d` of the bond at the right end of the window and a lower bound `2 k ρ` of
the drive: the largest of the four vertex values, where `1 + c ≥ 1 / cos (ν / 2)`. -/
theorem AffSol.window_strain_le (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2)
    (hb : 0 < b) (hk : 0 < k) {ν ρ c M x : ℝ} (hν : 0 < ν) (hπ : ν ≤ π / 2)
    (hνb : ν ^ 2 * b = 2 * k) (hc : 2 * sin (ν / 2) ≤ (1 + c) * sin ν)
    (hx1 : ηs ≤ x) (hx2 : x ≤ ηs + 1)
    (hlo : ∀ t, ηs < t → t < ηs + 1 →
      2 * k * ρ ≤ k * (U (t + 2) - U (t + 1) - d) + k₁ * (U t - U (t - 1) - d))
    (h1 : U (ηs + 1) - U ηs - d ≤ M) (h2 : U (ηs + 2) - U (ηs + 1) - d ≤ M)
    (h3 : (U (ηs + 1) - U ηs - d - ρ) + c * (U (ηs + 2) - U (ηs + 1) - d - ρ) ≤ M - ρ)
    (h4 : c * (U (ηs + 1) - U ηs - d - ρ) + (U (ηs + 2) - U (ηs + 1) - d - ρ) ≤ M - ρ) :
    U (x + 1) - U x - d ≤ M := by
  have hpi := pi_pos
  obtain ⟨hS, w1, w1', w2, w2', ws, wc⟩ := window_weights hν hπ hc hx1 hx2
  have key := h.window_dirichlet_le hηs hb hν (by linarith) hνb hx1 hx2 hlo
  have pm := poly_max_le w1 w1' w2 w2' ws wc (by linarith : U (ηs + 1) - U ηs - d - ρ ≤ M - ρ)
    (by linarith : U (ηs + 2) - U (ηs + 1) - d - ρ ≤ M - ρ) h3 h4
  have e1 : sin (ν * (ηs + 1 - x)) = sin (ν * (ηs + 1 - x)) / sin ν * sin ν := by
    field_simp
  have e2 : sin (ν * (x - ηs)) = sin (ν * (x - ηs)) / sin ν * sin ν := by
    field_simp
  generalize sin (ν * (ηs + 1 - x)) / sin ν = W1 at *
  generalize sin (ν * (x - ηs)) / sin ν = W2 at *
  rw [e1, e2] at key
  have key2 : 2 * k * sin ν * (U (x + 1) - U x - d)
      ≤ 2 * k * sin ν * ((U (ηs + 1) - U ηs - d - ρ) * W1
        + (U (ηs + 2) - U (ηs + 1) - d - ρ) * W2 + ρ) := by
    linarith
  have := le_of_mul_le_mul_left key2 (by positivity)
  linarith

/-- **Lower bound of the strain on the window**, with an upper bound `2 k ρ` of the drive. -/
theorem AffSol.window_strain_ge (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2)
    (hb : 0 < b) (hk : 0 < k) {ν ρ c m x : ℝ} (hν : 0 < ν) (hπ : ν ≤ π / 2)
    (hνb : ν ^ 2 * b = 2 * k) (hc : 2 * sin (ν / 2) ≤ (1 + c) * sin ν)
    (hx1 : ηs ≤ x) (hx2 : x ≤ ηs + 1)
    (hhi : ∀ t, ηs < t → t < ηs + 1 →
      k * (U (t + 2) - U (t + 1) - d) + k₁ * (U t - U (t - 1) - d) ≤ 2 * k * ρ)
    (h1 : m ≤ U (ηs + 1) - U ηs - d) (h2 : m ≤ U (ηs + 2) - U (ηs + 1) - d)
    (h3 : m - ρ ≤ (U (ηs + 1) - U ηs - d - ρ) + c * (U (ηs + 2) - U (ηs + 1) - d - ρ))
    (h4 : m - ρ ≤ c * (U (ηs + 1) - U ηs - d - ρ) + (U (ηs + 2) - U (ηs + 1) - d - ρ)) :
    m ≤ U (x + 1) - U x - d := by
  have hpi := pi_pos
  obtain ⟨hS, w1, w1', w2, w2', ws, wc⟩ := window_weights hν hπ hc hx1 hx2
  have key := h.window_dirichlet_ge hηs hb hν (by linarith) hνb hx1 hx2 hhi
  have pm := poly_max_le (α := -(U (ηs + 1) - U ηs - d - ρ))
    (β := -(U (ηs + 2) - U (ηs + 1) - d - ρ)) (M := -(m - ρ)) w1 w1' w2 w2' ws wc
    (by linarith) (by linarith) (by linarith) (by linarith)
  have e1 : sin (ν * (ηs + 1 - x)) = sin (ν * (ηs + 1 - x)) / sin ν * sin ν := by
    field_simp
  have e2 : sin (ν * (x - ηs)) = sin (ν * (x - ηs)) / sin ν * sin ν := by
    field_simp
  generalize sin (ν * (ηs + 1 - x)) / sin ν = W1 at *
  generalize sin (ν * (x - ηs)) / sin ν = W2 at *
  rw [e1, e2] at key
  have key2 : 2 * k * sin ν * ((U (ηs + 1) - U ηs - d - ρ) * W1
        + (U (ηs + 2) - U (ηs + 1) - d - ρ) * W2 + ρ)
      ≤ 2 * k * sin ν * (U (x + 1) - U x - d) := by
    linarith
  have := le_of_mul_le_mul_left key2 (by positivity)
  linarith

end aff2

end LatticeFracture

/-
# The window frequencies on the speed interval `0.974 ≤ w/c ≤ 0.976`

`ω² = k/b` (oscillator of the window relations) and `ν² = 2k/b` (Dirichlet problem of the
window strain): enclosures of the frequencies and of their sines and cosines, and the
window constant `cc` with `2 sin(ν/2) ≤ (1 + cc) sin ν`.
-/
import LatticeFracture.Analytic.Piece975

namespace LatticeFracture

open Set Real

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- Sine and cosine between two rational points of `[0, π/2]`. -/
theorem trig_between {x lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo ≤ x) (h2 : x ≤ hi) (h3 : hi ≤ 157 / 100) :
    cos hi ≤ cos x ∧ cos x ≤ cos lo ∧ sin lo ≤ sin x ∧ sin x ≤ sin hi := by
  have hπ : (157 / 100 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_d2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) h2
  · exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) h1
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) h2

theorem Piece975.omega_bounds (P : Piece975 k b kp ξ₁ ζ₁ β) {ω : ℝ} (hω : 0 < ω)
    (hω2 : b * ω ^ 2 = k) :
    10245 / 10000 ≤ ω ∧ ω ≤ 10267 / 10000 ∧
    5176 / 10000 ≤ cos ω ∧ cos ω ≤ 5196 / 10000 ∧
    8544 / 10000 ≤ sin ω ∧ sin ω ≤ 8556 / 10000 := by
  have hk := P.S.kd.hk
  have hb := P.S.kd.hb
  have h1 := P.hb1
  have h2 := P.hb2
  have hsq := sq_nonneg ω
  have a1 : 10245 / 10000 ≤ ω := by
    by_contra hc
    have hc' : ω < 10245 / 10000 := not_le.mp hc
    have : ω ^ 2 < (10245 / 10000) ^ 2 := by nlinarith
    have : b * ω ^ 2 < 952576 / 1000000 * k * (10245 / 10000) ^ 2 := by
      calc b * ω ^ 2 ≤ 952576 / 1000000 * k * ω ^ 2 := mul_le_mul_of_nonneg_right h2 hsq
        _ < 952576 / 1000000 * k * (10245 / 10000) ^ 2 :=
          mul_lt_mul_of_pos_left this (by positivity)
    nlinarith
  have a2 : ω ≤ 10267 / 10000 := by
    by_contra hc
    have hc' : 10267 / 10000 < ω := not_le.mp hc
    have : (10267 / 10000 : ℝ) ^ 2 < ω ^ 2 := by nlinarith
    have : 948676 / 1000000 * k * (10267 / 10000) ^ 2 < b * ω ^ 2 := by
      calc 948676 / 1000000 * k * (10267 / 10000) ^ 2 < 948676 / 1000000 * k * ω ^ 2 :=
          mul_lt_mul_of_pos_left this (by positivity)
        _ ≤ b * ω ^ 2 := mul_le_mul_of_nonneg_right h1 hsq
    nlinarith
  obtain ⟨t1, t2, t3, t4⟩ := trig_between (by norm_num) a1 a2 (by norm_num)
  have c1 := cos_ge_sextic (x := 10267 / 10000) (by norm_num)
  have c2 := cos_le_octic (x := 10245 / 10000) (by norm_num)
  have s1 := sin_ge_septic (x := 10245 / 10000) (by norm_num)
  have s2 := sin_le_nonic (x := 10267 / 10000) (by norm_num)
  norm_num at c1 c2 s1 s2
  refine ⟨a1, a2, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem Piece975.nu_bounds (P : Piece975 k b kp ξ₁ ζ₁ β) {ν : ℝ} (hν : 0 < ν)
    (hν2 : b * ν ^ 2 = 2 * k) :
    14489 / 10000 ≤ ν ∧ ν ≤ 14520 / 10000 ∧
    1180 / 10000 ≤ cos ν ∧ cos ν ≤ 1217 / 10000 ∧
    9925 / 10000 ≤ sin ν ∧ sin ν ≤ 9930 / 10000 ∧
    2 * sin (ν / 2) ≤ (1 + 3373 / 10000) * sin ν := by
  have hk := P.S.kd.hk
  have hb := P.S.kd.hb
  have h1 := P.hb1
  have h2 := P.hb2
  have hsq := sq_nonneg ν
  have a1 : 14489 / 10000 ≤ ν := by
    by_contra hc
    have hc' : ν < 14489 / 10000 := not_le.mp hc
    have : ν ^ 2 < (14489 / 10000) ^ 2 := by nlinarith
    have : b * ν ^ 2 < 952576 / 1000000 * k * (14489 / 10000) ^ 2 := by
      calc b * ν ^ 2 ≤ 952576 / 1000000 * k * ν ^ 2 := mul_le_mul_of_nonneg_right h2 hsq
        _ < 952576 / 1000000 * k * (14489 / 10000) ^ 2 :=
          mul_lt_mul_of_pos_left this (by positivity)
    nlinarith
  have a2 : ν ≤ 14520 / 10000 := by
    by_contra hc
    have hc' : 14520 / 10000 < ν := not_le.mp hc
    have : (14520 / 10000 : ℝ) ^ 2 < ν ^ 2 := by nlinarith
    have : 948676 / 1000000 * k * (14520 / 10000) ^ 2 < b * ν ^ 2 := by
      calc 948676 / 1000000 * k * (14520 / 10000) ^ 2 < 948676 / 1000000 * k * ν ^ 2 :=
          mul_lt_mul_of_pos_left this (by positivity)
        _ ≤ b * ν ^ 2 := mul_le_mul_of_nonneg_right h1 hsq
    nlinarith
  obtain ⟨t1, t2, t3, t4⟩ := trig_between (by norm_num) a1 a2 (by norm_num)
  have c1 := cos_ge_sextic (x := 14520 / 10000) (by norm_num)
  have c2 := cos_le_octic (x := 14489 / 10000) (by norm_num)
  have s1 := sin_ge_septic (x := 14489 / 10000) (by norm_num)
  have s2 := sin_le_nonic (x := 14520 / 10000) (by norm_num)
  -- half angle
  obtain ⟨u1, -, -, -⟩ := trig_between (x := ν / 2) (lo := 0) (hi := 726 / 1000) le_rfl
    (by linarith) (by linarith) (by norm_num)
  have c3 := cos_ge_sextic (x := 726 / 1000) (by norm_num)
  have hs0 : 0 ≤ sin (ν / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  have hdouble : sin ν = 2 * sin (ν / 2) * cos (ν / 2) := by
    have := sin_two_mul (ν / 2)
    rwa [show 2 * (ν / 2) = ν by ring] at this
  norm_num at c1 c2 s1 s2 c3
  refine ⟨a1, a2, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [hdouble]
  have hc : 1 ≤ (1 + 3373 / 10000) * cos (ν / 2) := by linarith
  nlinarith

end LatticeFracture

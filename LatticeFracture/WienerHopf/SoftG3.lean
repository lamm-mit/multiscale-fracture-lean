/-
# Near-zone constants for the glue threshold `k/100`

Parallel versions of the bounds of `SoftG` on the larger range `s ≥ -7/20` (constant `34/33`
instead of `48/47`), sharper Taylor bounds for `sin` and `cos`, and the values of `cq 1`,
`cq 2` at `v = 1681/400` (`θ = 2.05`), where the near zone is split.
-/
import LatticeFracture.WienerHopf.SoftG

namespace LatticeFracture

open Set Real

theorem cos_ge_sextic {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => cos y - 1 + y ^ 2 / 2 - y ^ 4 / 24 + y ^ 6 / 720)
      (-sin y + 2 * y / 2 - 4 * y ^ 3 / 24 + 6 * y ^ 5 / 720) y := fun y => by
    have h1 := ((((hasDerivAt_cos y).sub (hasDerivAt_const y (1 : ℝ))).add
      ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 4 y).div_const 24)).add
      ((hasDerivAt_pow 6 y).div_const 720)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := x) hd (by simp) (fun y hy _ => by
    have := sin_le_quintic hy.le; linarith) hx le_rfl
  linarith

theorem sin_ge_septic {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have hd : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => sin y - y + y ^ 3 / 6 - y ^ 5 / 120 + y ^ 7 / 5040)
      (cos y - 1 + 3 * y ^ 2 / 6 - 5 * y ^ 4 / 120 + 7 * y ^ 6 / 5040) y := fun y => by
    have h1 := ((((hasDerivAt_sin y).sub (hasDerivAt_id' y)).add
      ((hasDerivAt_pow 3 y).div_const 6)).sub ((hasDerivAt_pow 5 y).div_const 120)).add
      ((hasDerivAt_pow 7 y).div_const 5040)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := x) hd (by simp) (fun y hy _ => by
    have := cos_ge_sextic hy.le; linarith) hx le_rfl
  linarith

theorem sin_v3 : (0.8872 : ℝ) ≤ sin (41 / 20) ∧ sin (41 / 20) ≤ 0.8878 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have e : sin (41 / 20) = sin (π - 41 / 20) := (sin_pi_sub _).symm
  rw [e]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = π - 41 / 20 := ⟨_, rfl⟩
  rw [← hx]
  have hx1 : (1.0915 : ℝ) ≤ x := by rw [hx]; linarith
  have hx2 : x ≤ 1.0916 := by rw [hx]; linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have l1 := sin_ge_septic hx0
  have l2 := sin_le_quintic hx0
  have c3 : x ^ 3 ≤ 1.0916 ^ 3 := pow_le_pow_left₀ hx0 hx2 3
  have c5 : x ^ 5 ≤ 1.0916 ^ 5 := pow_le_pow_left₀ hx0 hx2 5
  have c7 : x ^ 7 ≤ 1.0916 ^ 7 := pow_le_pow_left₀ hx0 hx2 7
  have d3 : (1.0915 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx1 3
  have d5 : (1.0915 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx1 5
  constructor
  · have : (0.8872 : ℝ) ≤ 1.0915 - 1.0916 ^ 3 / 6 + 1.0915 ^ 5 / 120 - 1.0916 ^ 7 / 5040 := by
      norm_num
    linarith
  · have : (1.0916 : ℝ) - 1.0915 ^ 3 / 6 + 1.0916 ^ 5 / 120 ≤ 0.8878 := by norm_num
    linarith

theorem cos_v3 : cos (41 / 20) ≤ -0.4609 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have e : cos (41 / 20) = -cos (π - 41 / 20) := by rw [cos_pi_sub]; ring
  rw [e]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = π - 41 / 20 := ⟨_, rfl⟩
  rw [← hx]
  have hx1 : (1.0915 : ℝ) ≤ x := by rw [hx]; linarith
  have hx2 : x ≤ 1.0916 := by rw [hx]; linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have l1 := cos_ge_sextic hx0
  have c2 : x ^ 2 ≤ 1.0916 ^ 2 := pow_le_pow_left₀ hx0 hx2 2
  have c6 : x ^ 6 ≤ 1.0916 ^ 6 := pow_le_pow_left₀ hx0 hx2 6
  have d4 : (1.0915 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx1 4
  have : (0.4609 : ℝ) ≤ 1 - 1.0916 ^ 2 / 2 + 1.0915 ^ 4 / 24 - 1.0916 ^ 6 / 720 := by norm_num
  linarith

/-- `cq 2` at `v₃ = 1681/400`. -/
theorem cq_two_v3 : (0.0531 : ℝ) ≤ cq 2 (1681 / 400) := by
  have h := cq_two_sq (41 / 20)
  have hs := sin_v3.1
  have hc := cos_v3
  rw [show ((41 : ℝ) / 20) ^ 2 = 1681 / 400 by norm_num] at h
  nlinarith

/-- `-2 cq 1` at `v₃ = 1681/400` (this is `sinc 2.05`). -/
theorem cq_one_v3 : (0.4327 : ℝ) ≤ -2 * cq 1 (1681 / 400) := by
  have h := cq_one_sq (41 / 20)
  have hs := sin_v3
  rw [show ((41 : ℝ) / 20) ^ 2 = 1681 / 400 by norm_num] at h
  nlinarith [hs.1, hs.2]

theorem v3_le_pi_sq : (1681 / 400 : ℝ) ≤ π ^ 2 := by
  have := pi_gt_three
  nlinarith

/-! ### Uniform bounds for `cq n` on `v ≥ -7/80` -/

theorem cq_abs_le_exp3 {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : -(7 / 80) ≤ v) :
    |cq n v| ≤ |cq n 0| * exp (7 / 480) := by
  have hE : (1 : ℝ) ≤ exp (7 / 480) := one_le_exp (by norm_num)
  rcases le_total 0 v with h | h
  · calc |cq n v| ≤ |cq n 0| := cq_abs_le n h
      _ = |cq n 0| * 1 := (mul_one _).symm
      _ ≤ |cq n 0| * exp (7 / 480) := mul_le_mul_of_nonneg_left hE (abs_nonneg _)
  · have h1 := cq_neg_sign n h
    have h2 := cq_neg_le n h
    have h0 := cq_zero_sign n
    have a1 : |cq n v| = (-1 : ℝ) ^ n * cq n v := by
      rw [← abs_of_pos h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have a0 : |cq n 0| = (-1 : ℝ) ^ n * cq n 0 := by
      rw [← abs_of_pos h0, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [a1, a0]
    refine h2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) h0.le)
    have hp : (6 : ℝ) ≤ 4 * (n : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem exp_sq_le3 : exp (7 / 480) * exp (7 / 480) ≤ (34 / 33 : ℝ) := by
  rw [← exp_add]
  have h := add_one_le_exp (-(7 / 240 : ℝ))
  have e : exp (7 / 480 + 7 / 480 : ℝ) = (exp (-(7 / 240 : ℝ)))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [e]
  rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
  linarith

/-- Product bound used for the derivatives of `G`. -/
theorem cq_mul_abs_le3 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {v : ℝ} (hv : -(7 / 80) ≤ v) :
    |cq m v * cq n v| ≤ 34 / 33 * (|cq m 0| * |cq n 0|) := by
  rw [abs_mul]
  have h1 := cq_abs_le_exp3 hm hv
  have h2 := cq_abs_le_exp3 hn hv
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h4 := exp_sq_le3
  have h5 : 0 ≤ |cq m 0| * |cq n 0| := by positivity
  calc |cq m v| * |cq n v| ≤ |cq m 0| * exp (7 / 480) * (|cq n 0| * exp (7 / 480)) := h3
    _ = exp (7 / 480) * exp (7 / 480) * (|cq m 0| * |cq n 0|) := by ring
    _ ≤ 34 / 33 * (|cq m 0| * |cq n 0|) := mul_le_mul_of_nonneg_right h4 h5

/-! ### The function `G` and its derivatives -/

/-! ### Bounds for the derivatives of `G` on `s ≥ -7/20` -/

section bounds

variable {k s : ℝ}

theorem Gf2_abs_le3 (hk : 0 ≤ k) (hs : -(7 / 20) ≤ s) : |Gf2 k s| ≤ 34 / 33 * k / 180 := by
  have hv : -(7 / 80 : ℝ) ≤ s / 4 := by linarith
  have h1 := cq_mul_abs_le3 (m := 2) (n := 2) (by norm_num) (by norm_num) hv
  have h2 := cq_mul_abs_le3 (m := 1) (n := 3) (by norm_num) (by norm_num) hv
  rw [cq_two_zero] at h1
  rw [cq_one_zero, cq_three_zero] at h2
  have e1 : (34 / 33 : ℝ) * (|(1 / 12 : ℝ)| * |(1 / 12 : ℝ)|) = 17 / 2376 := by norm_num
  have e2 : (34 / 33 : ℝ) * (|(-(1 / 2) : ℝ)| * |(-(1 / 120) : ℝ)|) = 17 / 3960 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  unfold Gf2
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / 2)]
  have h3 := abs_add_le (cq 2 (s / 4) * cq 2 (s / 4)) (cq 1 (s / 4) * cq 3 (s / 4))
  have h4 : |cq 2 (s / 4) * cq 2 (s / 4) + cq 1 (s / 4) * cq 3 (s / 4)| ≤ 34 / 33 / 90 := by
    linarith
  calc k / 2 * |cq 2 (s / 4) * cq 2 (s / 4) + cq 1 (s / 4) * cq 3 (s / 4)|
      ≤ k / 2 * (34 / 33 / 90) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 34 / 33 * k / 180 := by ring

theorem Gf3_abs_le3 (hk : 0 ≤ k) (hs : -(7 / 20) ≤ s) : |Gf3 k s| ≤ 34 / 33 * k / 3360 := by
  have hv : -(7 / 80 : ℝ) ≤ s / 4 := by linarith
  have h1 := cq_mul_abs_le3 (m := 2) (n := 3) (by norm_num) (by norm_num) hv
  have h2 := cq_mul_abs_le3 (m := 1) (n := 4) (by norm_num) (by norm_num) hv
  rw [cq_two_zero, cq_three_zero] at h1
  rw [cq_one_zero, cq_four_zero] at h2
  have e1 : (34 / 33 : ℝ) * (|(1 / 12 : ℝ)| * |(-(1 / 120) : ℝ)|) = 17 / 23760 := by norm_num
  have e2 : (34 / 33 : ℝ) * (|(-(1 / 2) : ℝ)| * |(1 / 1680 : ℝ)|) = 17 / 55440 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  unfold Gf3
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / 8)]
  have h3 := abs_add_le (3 * (cq 2 (s / 4) * cq 3 (s / 4))) (cq 1 (s / 4) * cq 4 (s / 4))
  have h5 : |3 * (cq 2 (s / 4) * cq 3 (s / 4))| = 3 * |cq 2 (s / 4) * cq 3 (s / 4)| := by
    rw [abs_mul]; norm_num
  have h4 : |3 * (cq 2 (s / 4) * cq 3 (s / 4)) + cq 1 (s / 4) * cq 4 (s / 4)|
      ≤ 34 / 33 / 420 := by linarith
  calc k / 8 * |3 * (cq 2 (s / 4) * cq 3 (s / 4)) + cq 1 (s / 4) * cq 4 (s / 4)|
      ≤ k / 8 * (34 / 33 / 420) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 34 / 33 * k / 3360 := by ring

theorem Gf4_abs_le3 (hk : 0 ≤ k) (hs : -(7 / 20) ≤ s) : |Gf4 k s| ≤ 34 / 33 * k / 75600 := by
  have hv : -(7 / 80 : ℝ) ≤ s / 4 := by linarith
  have h1 := cq_mul_abs_le3 (m := 3) (n := 3) (by norm_num) (by norm_num) hv
  have h2 := cq_mul_abs_le3 (m := 2) (n := 4) (by norm_num) (by norm_num) hv
  have h6 := cq_mul_abs_le3 (m := 1) (n := 5) (by norm_num) (by norm_num) hv
  rw [cq_three_zero] at h1
  rw [cq_two_zero, cq_four_zero] at h2
  rw [cq_one_zero, cq_five_zero] at h6
  have e1 : (34 / 33 : ℝ) * (|(-(1 / 120) : ℝ)| * |(-(1 / 120) : ℝ)|) = 17 / 237600 := by norm_num
  have e2 : (34 / 33 : ℝ) * (|(1 / 12 : ℝ)| * |(1 / 1680 : ℝ)|) = 17 / 332640 := by norm_num
  have e6 : (34 / 33 : ℝ) * (|(-(1 / 2) : ℝ)| * |(-(1 / 30240) : ℝ)|) = 17 / 997920 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  rw [e6] at h6
  unfold Gf4
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / 32)]
  have h3 := abs_add_le (3 * (cq 3 (s / 4) * cq 3 (s / 4)) + 4 * (cq 2 (s / 4) * cq 4 (s / 4)))
    (cq 1 (s / 4) * cq 5 (s / 4))
  have h3' := abs_add_le (3 * (cq 3 (s / 4) * cq 3 (s / 4))) (4 * (cq 2 (s / 4) * cq 4 (s / 4)))
  have h5 : |3 * (cq 3 (s / 4) * cq 3 (s / 4))| = 3 * |cq 3 (s / 4) * cq 3 (s / 4)| := by
    rw [abs_mul]; norm_num
  have h7 : |4 * (cq 2 (s / 4) * cq 4 (s / 4))| = 4 * |cq 2 (s / 4) * cq 4 (s / 4)| := by
    rw [abs_mul]; norm_num
  have h4 : |3 * (cq 3 (s / 4) * cq 3 (s / 4)) + 4 * (cq 2 (s / 4) * cq 4 (s / 4))
      + cq 1 (s / 4) * cq 5 (s / 4)| ≤ 34 / 33 * (2 / 4725) := by linarith
  calc k / 32 * |3 * (cq 3 (s / 4) * cq 3 (s / 4)) + 4 * (cq 2 (s / 4) * cq 4 (s / 4))
        + cq 1 (s / 4) * cq 5 (s / 4)|
      ≤ k / 32 * (34 / 33 * (2 / 4725)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 34 / 33 * k / 75600 := by ring


end bounds

end LatticeFracture

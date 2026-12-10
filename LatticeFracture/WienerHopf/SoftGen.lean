/-
# Bounds for `Φ`, `Ψ` and the divided differences of `Ψ` on a general range `s ≥ -Q`

General versions of the bounds of `SoftG3` and `SoftPsi3`: the lower end `-Q` of the range is a
parameter and the constant is `exp (Q / 12)` (for `Q = 7/20` this is below `34/33`).  Used for the
supersonic crack, where the glue is `k/10` and the decay rate ahead of the tip is larger.
-/
import LatticeFracture.WienerHopf.SoftPsi3

namespace LatticeFracture

open Set Real

theorem cq_abs_le_expG {n : ℕ} (hn : 1 ≤ n) {Q : ℝ} (hQ : 0 ≤ Q) {v : ℝ} (hv : -(Q / 4) ≤ v) :
    |cq n v| ≤ |cq n 0| * exp (Q / 24) := by
  have hE : (1 : ℝ) ≤ exp (Q / 24) := one_le_exp (by positivity)
  rcases le_total 0 v with h | h
  · calc |cq n v| ≤ |cq n 0| := cq_abs_le n h
      _ = |cq n 0| * 1 := (mul_one _).symm
      _ ≤ |cq n 0| * exp (Q / 24) := mul_le_mul_of_nonneg_left hE (abs_nonneg _)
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
    nlinarith [mul_nonneg hQ (sub_nonneg.mpr hp)]

/-- Product bound used for the derivatives of `G`. -/
theorem cq_mul_abs_leG {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {Q : ℝ} (hQ : 0 ≤ Q) {v : ℝ}
    (hv : -(Q / 4) ≤ v) : |cq m v * cq n v| ≤ exp (Q / 12) * (|cq m 0| * |cq n 0|) := by
  rw [abs_mul]
  have h1 := cq_abs_le_expG hm hQ hv
  have h2 := cq_abs_le_expG hn hQ hv
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h4 : exp (Q / 24) * exp (Q / 24) = exp (Q / 12) := by
    rw [← exp_add]; congr 1; ring
  calc |cq m v| * |cq n v| ≤ |cq m 0| * exp (Q / 24) * (|cq n 0| * exp (Q / 24)) := h3
    _ = exp (Q / 24) * exp (Q / 24) * (|cq m 0| * |cq n 0|) := by ring
    _ = exp (Q / 12) * (|cq m 0| * |cq n 0|) := by rw [h4]

section bounds

variable {k s Q : ℝ}

theorem abs_cq_one_zero : |cq 1 0| = 1 / 2 := by rw [cq_one_zero]; norm_num
theorem abs_cq_two_zero : |cq 2 0| = 1 / 12 := by rw [cq_two_zero]; norm_num
theorem abs_cq_three_zero : |cq 3 0| = 1 / 120 := by rw [cq_three_zero]; norm_num
theorem abs_cq_four_zero : |cq 4 0| = 1 / 1680 := by rw [cq_four_zero]; norm_num
theorem abs_cq_five_zero : |cq 5 0| = 1 / 30240 := by rw [cq_five_zero]; norm_num

theorem Gf2_abs_leG (hk : 0 ≤ k) (hQ : 0 ≤ Q) (hs : -Q ≤ s) :
    |Gf2 k s| ≤ exp (Q / 12) * k / 180 := by
  have hv : -(Q / 4) ≤ s / 4 := by linarith
  have h1 := cq_mul_abs_leG (m := 2) (n := 2) (by norm_num) (by norm_num) hQ hv
  have h2 := cq_mul_abs_leG (m := 1) (n := 3) (by norm_num) (by norm_num) hQ hv
  rw [abs_cq_two_zero] at h1
  rw [abs_cq_one_zero, abs_cq_three_zero] at h2
  unfold Gf2
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / 2)]
  have h3 := abs_add_le (cq 2 (s / 4) * cq 2 (s / 4)) (cq 1 (s / 4) * cq 3 (s / 4))
  have h4 : |cq 2 (s / 4) * cq 2 (s / 4) + cq 1 (s / 4) * cq 3 (s / 4)| ≤ exp (Q / 12) / 90 := by
    linarith
  calc k / 2 * |cq 2 (s / 4) * cq 2 (s / 4) + cq 1 (s / 4) * cq 3 (s / 4)|
      ≤ k / 2 * (exp (Q / 12) / 90) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = exp (Q / 12) * k / 180 := by ring

theorem Gf3_abs_leG (hk : 0 ≤ k) (hQ : 0 ≤ Q) (hs : -Q ≤ s) :
    |Gf3 k s| ≤ exp (Q / 12) * k / 3360 := by
  have hv : -(Q / 4) ≤ s / 4 := by linarith
  have h1 := cq_mul_abs_leG (m := 2) (n := 3) (by norm_num) (by norm_num) hQ hv
  have h2 := cq_mul_abs_leG (m := 1) (n := 4) (by norm_num) (by norm_num) hQ hv
  rw [abs_cq_two_zero, abs_cq_three_zero] at h1
  rw [abs_cq_one_zero, abs_cq_four_zero] at h2
  unfold Gf3
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / 8)]
  have h3 := abs_add_le (3 * (cq 2 (s / 4) * cq 3 (s / 4))) (cq 1 (s / 4) * cq 4 (s / 4))
  have h5 : |3 * (cq 2 (s / 4) * cq 3 (s / 4))| = 3 * |cq 2 (s / 4) * cq 3 (s / 4)| := by
    rw [abs_mul]; norm_num
  have h4 : |3 * (cq 2 (s / 4) * cq 3 (s / 4)) + cq 1 (s / 4) * cq 4 (s / 4)|
      ≤ exp (Q / 12) / 420 := by linarith
  calc k / 8 * |3 * (cq 2 (s / 4) * cq 3 (s / 4)) + cq 1 (s / 4) * cq 4 (s / 4)|
      ≤ k / 8 * (exp (Q / 12) / 420) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = exp (Q / 12) * k / 3360 := by ring

theorem Gf4_abs_leG (hk : 0 ≤ k) (hQ : 0 ≤ Q) (hs : -Q ≤ s) :
    |Gf4 k s| ≤ exp (Q / 12) * k / 75600 := by
  have hv : -(Q / 4) ≤ s / 4 := by linarith
  have h1 := cq_mul_abs_leG (m := 3) (n := 3) (by norm_num) (by norm_num) hQ hv
  have h2 := cq_mul_abs_leG (m := 2) (n := 4) (by norm_num) (by norm_num) hQ hv
  have h6 := cq_mul_abs_leG (m := 1) (n := 5) (by norm_num) (by norm_num) hQ hv
  rw [abs_cq_three_zero] at h1
  rw [abs_cq_two_zero, abs_cq_four_zero] at h2
  rw [abs_cq_one_zero, abs_cq_five_zero] at h6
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
      + cq 1 (s / 4) * cq 5 (s / 4)| ≤ exp (Q / 12) * (2 / 4725) := by linarith
  calc k / 32 * |3 * (cq 3 (s / 4) * cq 3 (s / 4)) + 4 * (cq 2 (s / 4) * cq 4 (s / 4))
        + cq 1 (s / 4) * cq 5 (s / 4)|
      ≤ k / 32 * (exp (Q / 12) * (2 / 4725)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = exp (Q / 12) * k / 75600 := by ring

end bounds

section Phi

variable {k a s Q : ℝ}

theorem Phi1_abs_leG (hk : 0 ≤ k) (hQ : 0 ≤ Q) (ha : -Q ≤ a) (hs : -Q ≤ s) :
    |Phi1 k a s| ≤ exp (Q / 12) * k / 360 := by
  unfold Phi1
  rw [abs_neg]
  have h := slopeInt_abs_le 1 (Gf2_continuous k) (p := a) (x := s) (M := exp (Q / 12) * k / 180)
    fun y hy => Gf2_abs_leG hk hQ (uIcc_sub_Ici ha hs hy)
  norm_num at h ⊢
  linarith

theorem Phi2_abs_leG (hk : 0 ≤ k) (hQ : 0 ≤ Q) (ha : -Q ≤ a) (hs : -Q ≤ s) :
    |Phi2 k a s| ≤ exp (Q / 12) * k / 10080 := by
  unfold Phi2
  rw [abs_neg]
  have h := slopeInt_abs_le 2 (Gf3_continuous k) (p := a) (x := s) (M := exp (Q / 12) * k / 3360)
    fun y hy => Gf3_abs_leG hk hQ (uIcc_sub_Ici ha hs hy)
  norm_num at h ⊢
  linarith

theorem Phi3_abs_leG (hk : 0 ≤ k) (hQ : 0 ≤ Q) (ha : -Q ≤ a) (hs : -Q ≤ s) :
    |Phi3 k a s| ≤ exp (Q / 12) * k / 302400 := by
  unfold Phi3
  rw [abs_neg]
  have h := slopeInt_abs_le 3 (Gf4_continuous k) (p := a) (x := s) (M := exp (Q / 12) * k / 75600)
    fun y hy => Gf4_abs_leG hk hQ (uIcc_sub_Ici ha hs hy)
  norm_num at h ⊢
  linarith

end Phi


/-- Bound for `Ψ'`. -/
noncomputable def M1cG (Q k φ₀ : ℝ) : ℝ := exp (Q / 12) * k / 360 / φ₀ ^ 2
/-- Bound for `Ψ''`. -/
noncomputable def M2cG (Q k φ₀ : ℝ) : ℝ :=
  2 * (exp (Q / 12) * k / 360) ^ 2 / φ₀ ^ 3 + exp (Q / 12) * k / 10080 / φ₀ ^ 2
/-- Bound for `Ψ'''`. -/
noncomputable def M3cG (Q k φ₀ : ℝ) : ℝ :=
  6 * (exp (Q / 12) * k / 360) ^ 3 / φ₀ ^ 4 + 6 * (exp (Q / 12) * k / 360) * (exp (Q / 12) * k / 10080) / φ₀ ^ 3
    + exp (Q / 12) * k / 302400 / φ₀ ^ 2

section PsiBounds

variable {k a φ₀ s Q : ℝ}
theorem Psi1_abs_leG (hk : 0 ≤ k) (hQ : 0 ≤ Q) (hφ : 0 < φ₀) (h0 : φ₀ ≤ Phi0 k a s) (ha : -Q ≤ a)
    (hs : -Q ≤ s) : |Psi1 k a s| ≤ M1cG Q k φ₀ := by
  have b1 := Phi1_abs_leG hk hQ ha hs
  have hP : 0 < Phi0 k a s := hφ.trans_le h0
  unfold Psi1 M1cG
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 2)]
  exact div_le_div₀ (by positivity) b1 (by positivity) (pow_le_pow_left₀ hφ.le h0 2)

theorem Psi2_abs_leG (hk : 0 ≤ k) (hQ : 0 ≤ Q) (hφ : 0 < φ₀) (h0 : φ₀ ≤ Phi0 k a s) (ha : -Q ≤ a)
    (hs : -Q ≤ s) : |Psi2 k a s| ≤ M2cG Q k φ₀ := by
  have b1 := Phi1_abs_leG hk hQ ha hs
  have b2 := Phi2_abs_leG hk hQ ha hs
  have hP : 0 < Phi0 k a s := hφ.trans_le h0
  unfold Psi2 M2cG
  have t1 : |2 * Phi1 k a s ^ 2 / Phi0 k a s ^ 3| ≤ 2 * (exp (Q / 12) * k / 360) ^ 2 / φ₀ ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 3), abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) b1 2) (by norm_num))
      (by positivity) (pow_le_pow_left₀ hφ.le h0 3)
  have t2 : |Phi2 k a s / Phi0 k a s ^ 2| ≤ exp (Q / 12) * k / 10080 / φ₀ ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 2)]
    exact div_le_div₀ (by positivity) b2 (by positivity) (pow_le_pow_left₀ hφ.le h0 2)
  exact (abs_sub _ _).trans (add_le_add t1 t2)

theorem Psi3_abs_leG (hk : 0 ≤ k) (hQ : 0 ≤ Q) (hφ : 0 < φ₀) (h0 : φ₀ ≤ Phi0 k a s) (ha : -Q ≤ a)
    (hs : -Q ≤ s) : |Psi3 k a s| ≤ M3cG Q k φ₀ := by
  have b1 := Phi1_abs_leG hk hQ ha hs
  have b2 := Phi2_abs_leG hk hQ ha hs
  have b3 := Phi3_abs_leG hk hQ ha hs
  have hP : 0 < Phi0 k a s := hφ.trans_le h0
  unfold Psi3 M3cG
  have t1 : |-(6 * Phi1 k a s ^ 3) / Phi0 k a s ^ 4| ≤ 6 * (exp (Q / 12) * k / 360) ^ 3 / φ₀ ^ 4 := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 4), abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) b1 3) (by norm_num))
      (by positivity) (pow_le_pow_left₀ hφ.le h0 4)
  have t2 : |6 * Phi1 k a s * Phi2 k a s / Phi0 k a s ^ 3|
      ≤ 6 * (exp (Q / 12) * k / 360) * (exp (Q / 12) * k / 10080) / φ₀ ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 3), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hφ.le h0 3)
    exact mul_le_mul (mul_le_mul_of_nonneg_left b1 (by norm_num)) b2 (abs_nonneg _)
      (by positivity)
  have t3 : |Phi3 k a s / Phi0 k a s ^ 2| ≤ exp (Q / 12) * k / 302400 / φ₀ ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 2)]
    exact div_le_div₀ (by positivity) b3 (by positivity) (pow_le_pow_left₀ hφ.le h0 2)
  have h1 := abs_sub (-(6 * Phi1 k a s ^ 3) / Phi0 k a s ^ 4
    + 6 * Phi1 k a s * Phi2 k a s / Phi0 k a s ^ 3) (Phi3 k a s / Phi0 k a s ^ 2)
  have h2 := abs_add_le (-(6 * Phi1 k a s ^ 3) / Phi0 k a s ^ 4)
    (6 * Phi1 k a s * Phi2 k a s / Phi0 k a s ^ 3)
  linarith

end PsiBounds

section T

variable {k a q c φ₀ Uu Q : ℝ} (hpos : ∀ s, 0 < Phi0 k a s)
include hpos

variable (hk : 0 ≤ k) (hQ : 0 ≤ Q) (hφ : 0 < φ₀)
  (hlow : ∀ s, -Q ≤ s → s ≤ Uu → φ₀ ≤ Phi0 k a s)
  (ha : -Q ≤ a) (hq1 : -Q ≤ q) (hq2 : q ≤ Uu)
include hk hQ hφ hlow ha hq1 hq2

theorem Dt0_abs_leG {x : ℝ} (hx1 : -Q ≤ x) (hx2 : x ≤ Uu) :
    |Dt0 k a q x| ≤ M1cG Q k φ₀ := by
  unfold Dt0
  have h := slopeInt_abs_le 0 (Psi1_continuous hpos) (p := q) (x := x) (M := M1cG Q k φ₀)
    fun y hy => Psi1_abs_leG hk hQ hφ (hlow y (uIcc_sub_Ici hq1 hx1 hy) (uIcc_sub_Iic hq2 hx2 hy)) ha
      (uIcc_sub_Ici hq1 hx1 hy)
  simpa using h

theorem Dt1_abs_leG {x : ℝ} (hx1 : -Q ≤ x) (hx2 : x ≤ Uu) :
    |Dt1 k a q x| ≤ M2cG Q k φ₀ / 2 := by
  unfold Dt1
  have h := slopeInt_abs_le 1 (Psi2_continuous hpos) (p := q) (x := x) (M := M2cG Q k φ₀)
    fun y hy => Psi2_abs_leG hk hQ hφ (hlow y (uIcc_sub_Ici hq1 hx1 hy) (uIcc_sub_Iic hq2 hx2 hy)) ha
      (uIcc_sub_Ici hq1 hx1 hy)
  norm_num at h ⊢
  linarith

theorem Dt2_abs_leG {x : ℝ} (hx1 : -Q ≤ x) (hx2 : x ≤ Uu) :
    |Dt2 k a q x| ≤ M3cG Q k φ₀ / 3 := by
  unfold Dt2
  have h := slopeInt_abs_le 2 (Psi3_continuous hpos) (p := q) (x := x) (M := M3cG Q k φ₀)
    fun y hy => Psi3_abs_leG hk hQ hφ (hlow y (uIcc_sub_Ici hq1 hx1 hy) (uIcc_sub_Iic hq2 hx2 hy)) ha
      (uIcc_sub_Ici hq1 hx1 hy)
  norm_num at h ⊢
  linarith

variable (hc1 : -Q ≤ c) (hc2 : c ≤ Uu)
include hc1 hc2

/-- **Bound for the second divided difference.** -/
theorem Tf0_abs_leG {s : ℝ} (hs1 : -Q ≤ s) (hs2 : s ≤ Uu) :
    |Tf0 k a q c s| ≤ M2cG Q k φ₀ / 2 := by
  unfold Tf0
  have h := slopeInt_abs_le 0 (Dt1_continuous hpos) (p := c) (x := s) (M := M2cG Q k φ₀ / 2)
    fun y hy => Dt1_abs_leG hpos hk hQ hφ hlow ha hq1 hq2 (uIcc_sub_Ici hc1 hs1 hy)
      (uIcc_sub_Iic hc2 hs2 hy)
  simpa using h

/-- **Bound for its derivative.** -/
theorem Tf1_abs_leG {s : ℝ} (hs1 : -Q ≤ s) (hs2 : s ≤ Uu) :
    |Tf1 k a q c s| ≤ M3cG Q k φ₀ / 6 := by
  unfold Tf1
  have h := slopeInt_abs_le 1 (Dt2_continuous hpos) (p := c) (x := s) (M := M3cG Q k φ₀ / 3)
    fun y hy => Dt2_abs_leG hpos hk hQ hφ hlow ha hq1 hq2 (uIcc_sub_Ici hc1 hs1 hy)
      (uIcc_sub_Iic hc2 hs2 hy)
  norm_num at h ⊢
  linarith

end T

end LatticeFracture

/-
# Bounds for `Φ`, `Ψ` and the divided differences of `Ψ` for the glue threshold `k/100`

Parallel versions of the bounds of `SoftPsi` on `s ≥ -7/20` (constant `34/33`), with a general
upper end `Uu` of the range for the divided differences, and the lower bound of `Φ` on
`s, a ≤ 1681/100`.
-/
import LatticeFracture.WienerHopf.SoftPsi
import LatticeFracture.WienerHopf.SoftG3

namespace LatticeFracture

open Set Real

section Phi

variable {k a s : ℝ}

theorem Phi1_abs_le3 (hk : 0 ≤ k) (ha : -(7 / 20) ≤ a) (hs : -(7 / 20) ≤ s) :
    |Phi1 k a s| ≤ 34 / 33 * k / 360 := by
  unfold Phi1
  rw [abs_neg]
  have h := slopeInt_abs_le 1 (Gf2_continuous k) (p := a) (x := s) (M := 34 / 33 * k / 180)
    fun y hy => Gf2_abs_le3 hk (uIcc_sub_Ici ha hs hy)
  norm_num at h ⊢
  linarith

theorem Phi2_abs_le3 (hk : 0 ≤ k) (ha : -(7 / 20) ≤ a) (hs : -(7 / 20) ≤ s) :
    |Phi2 k a s| ≤ 34 / 33 * k / 10080 := by
  unfold Phi2
  rw [abs_neg]
  have h := slopeInt_abs_le 2 (Gf3_continuous k) (p := a) (x := s) (M := 34 / 33 * k / 3360)
    fun y hy => Gf3_abs_le3 hk (uIcc_sub_Ici ha hs hy)
  norm_num at h ⊢
  linarith

theorem Phi3_abs_le3 (hk : 0 ≤ k) (ha : -(7 / 20) ≤ a) (hs : -(7 / 20) ≤ s) :
    |Phi3 k a s| ≤ 34 / 33 * k / 302400 := by
  unfold Phi3
  rw [abs_neg]
  have h := slopeInt_abs_le 3 (Gf4_continuous k) (p := a) (x := s) (M := 34 / 33 * k / 75600)
    fun y hy => Gf4_abs_le3 hk (uIcc_sub_Ici ha hs hy)
  norm_num at h ⊢
  linarith

end Phi

theorem Pf_ge3 {s : ℝ} (hs : s ≤ 1681 / 100) : (0.4327 : ℝ) ≤ Pf s := by
  have h1 := cq_one_monotone (show s / 4 ≤ 1681 / 400 by linarith) v3_le_pi_sq
  have h2 := cq_one_v3
  unfold Pf
  linarith

/-- **Lower bound for `Φ`** on `s, a ≤ 81/4`. -/
theorem Phi0_ge3 {k a s : ℝ} (hk : 0 ≤ k) (ha : a ≤ 1681 / 100) (hs : s ≤ 1681 / 100) :
    k * (0.02655 * (Pf a + 0.4327)) ≤ Phi0 k a s := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun y => -(cq 2 (y / 4) / 2) := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]; exact ((cqs_continuous 2).div_const 2).neg
  have hPd : ∀ y, HasDerivAt Pf (g y) y := fun y => by rw [hg]; exact Pf_hasDerivAt y
  have hgle : ∀ y ∈ uIcc a s, g y ≤ -0.02655 := by
    intro y hy
    have hy' : y ≤ 1681 / 100 := uIcc_sub_Iic ha hs hy
    have h1 := cq_two_antitone (show y / 4 ≤ 1681 / 400 by linarith) v3_le_pi_sq
    have h2 := cq_two_v3
    rw [hg]; simp only; linarith
  have hS : slopeInt 0 g a s ≤ -0.02655 := by
    have := slopeInt_le 0 hgc hgle
    simpa using this
  have hPs := Pf_ge3 hs
  have hPa := Pf_ge3 ha
  -- the identity Φ = -k (P(a) + P(s)) · slope(P)
  have hid : Phi0 k a s = -(k * (Pf a + Pf s) * slopeInt 0 g a s) := by
    rcases eq_or_ne s a with rfl | hne
    · unfold Phi0
      rw [slopeInt_self, slopeInt_self, hg]
      unfold Gf1 Pf
      simp only [Nat.cast_zero, zero_add, div_one]
      ring
    · have h1 := Phi0_mul k a s
      have h2 := slopeInt_zero_mul hPd hgc a s
      rw [Gf0_eq_Pf, Gf0_eq_Pf] at h1
      have hne' : s - a ≠ 0 := sub_ne_zero.mpr hne
      apply mul_right_cancel₀ hne'
      rw [h1]
      linear_combination (k * (Pf a + Pf s)) * h2
  rw [hid]
  have h3 : 0 ≤ k * (Pf a + Pf s) := by positivity
  nlinarith

/-- Bound for `Ψ'`. -/
noncomputable def M1c3 (k φ₀ : ℝ) : ℝ := 34 / 33 * k / 360 / φ₀ ^ 2
/-- Bound for `Ψ''`. -/
noncomputable def M2c3 (k φ₀ : ℝ) : ℝ :=
  2 * (34 / 33 * k / 360) ^ 2 / φ₀ ^ 3 + 34 / 33 * k / 10080 / φ₀ ^ 2
/-- Bound for `Ψ'''`. -/
noncomputable def M3c3 (k φ₀ : ℝ) : ℝ :=
  6 * (34 / 33 * k / 360) ^ 3 / φ₀ ^ 4 + 6 * (34 / 33 * k / 360) * (34 / 33 * k / 10080) / φ₀ ^ 3
    + 34 / 33 * k / 302400 / φ₀ ^ 2

section PsiBounds

variable {k a φ₀ s : ℝ}
theorem Psi1_abs_le3 (hk : 0 ≤ k) (hφ : 0 < φ₀) (h0 : φ₀ ≤ Phi0 k a s) (ha : -(7 / 20) ≤ a)
    (hs : -(7 / 20) ≤ s) : |Psi1 k a s| ≤ M1c3 k φ₀ := by
  have b1 := Phi1_abs_le3 hk ha hs
  have hP : 0 < Phi0 k a s := hφ.trans_le h0
  unfold Psi1 M1c3
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 2)]
  exact div_le_div₀ (by positivity) b1 (by positivity) (pow_le_pow_left₀ hφ.le h0 2)

theorem Psi2_abs_le3 (hk : 0 ≤ k) (hφ : 0 < φ₀) (h0 : φ₀ ≤ Phi0 k a s) (ha : -(7 / 20) ≤ a)
    (hs : -(7 / 20) ≤ s) : |Psi2 k a s| ≤ M2c3 k φ₀ := by
  have b1 := Phi1_abs_le3 hk ha hs
  have b2 := Phi2_abs_le3 hk ha hs
  have hP : 0 < Phi0 k a s := hφ.trans_le h0
  unfold Psi2 M2c3
  have t1 : |2 * Phi1 k a s ^ 2 / Phi0 k a s ^ 3| ≤ 2 * (34 / 33 * k / 360) ^ 2 / φ₀ ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 3), abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) b1 2) (by norm_num))
      (by positivity) (pow_le_pow_left₀ hφ.le h0 3)
  have t2 : |Phi2 k a s / Phi0 k a s ^ 2| ≤ 34 / 33 * k / 10080 / φ₀ ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 2)]
    exact div_le_div₀ (by positivity) b2 (by positivity) (pow_le_pow_left₀ hφ.le h0 2)
  exact (abs_sub _ _).trans (add_le_add t1 t2)

theorem Psi3_abs_le3 (hk : 0 ≤ k) (hφ : 0 < φ₀) (h0 : φ₀ ≤ Phi0 k a s) (ha : -(7 / 20) ≤ a)
    (hs : -(7 / 20) ≤ s) : |Psi3 k a s| ≤ M3c3 k φ₀ := by
  have b1 := Phi1_abs_le3 hk ha hs
  have b2 := Phi2_abs_le3 hk ha hs
  have b3 := Phi3_abs_le3 hk ha hs
  have hP : 0 < Phi0 k a s := hφ.trans_le h0
  unfold Psi3 M3c3
  have t1 : |-(6 * Phi1 k a s ^ 3) / Phi0 k a s ^ 4| ≤ 6 * (34 / 33 * k / 360) ^ 3 / φ₀ ^ 4 := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 4), abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) b1 3) (by norm_num))
      (by positivity) (pow_le_pow_left₀ hφ.le h0 4)
  have t2 : |6 * Phi1 k a s * Phi2 k a s / Phi0 k a s ^ 3|
      ≤ 6 * (34 / 33 * k / 360) * (34 / 33 * k / 10080) / φ₀ ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 3), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hφ.le h0 3)
    exact mul_le_mul (mul_le_mul_of_nonneg_left b1 (by norm_num)) b2 (abs_nonneg _)
      (by positivity)
  have t3 : |Phi3 k a s / Phi0 k a s ^ 2| ≤ 34 / 33 * k / 302400 / φ₀ ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 2)]
    exact div_le_div₀ (by positivity) b3 (by positivity) (pow_le_pow_left₀ hφ.le h0 2)
  have h1 := abs_sub (-(6 * Phi1 k a s ^ 3) / Phi0 k a s ^ 4
    + 6 * Phi1 k a s * Phi2 k a s / Phi0 k a s ^ 3) (Phi3 k a s / Phi0 k a s ^ 2)
  have h2 := abs_add_le (-(6 * Phi1 k a s ^ 3) / Phi0 k a s ^ 4)
    (6 * Phi1 k a s * Phi2 k a s / Phi0 k a s ^ 3)
  linarith

end PsiBounds

section T

variable {k a q c φ₀ Uu : ℝ} (hpos : ∀ s, 0 < Phi0 k a s)
include hpos

variable (hk : 0 ≤ k) (hφ : 0 < φ₀)
  (hlow : ∀ s, -(7 / 20) ≤ s → s ≤ Uu → φ₀ ≤ Phi0 k a s)
  (ha : -(7 / 20) ≤ a) (hq1 : -(7 / 20) ≤ q) (hq2 : q ≤ Uu)
include hk hφ hlow ha hq1 hq2

theorem Dt0_abs_le3 {x : ℝ} (hx1 : -(7 / 20) ≤ x) (hx2 : x ≤ Uu) :
    |Dt0 k a q x| ≤ M1c3 k φ₀ := by
  unfold Dt0
  have h := slopeInt_abs_le 0 (Psi1_continuous hpos) (p := q) (x := x) (M := M1c3 k φ₀)
    fun y hy => Psi1_abs_le3 hk hφ (hlow y (uIcc_sub_Ici hq1 hx1 hy) (uIcc_sub_Iic hq2 hx2 hy)) ha
      (uIcc_sub_Ici hq1 hx1 hy)
  simpa using h

theorem Dt1_abs_le3 {x : ℝ} (hx1 : -(7 / 20) ≤ x) (hx2 : x ≤ Uu) :
    |Dt1 k a q x| ≤ M2c3 k φ₀ / 2 := by
  unfold Dt1
  have h := slopeInt_abs_le 1 (Psi2_continuous hpos) (p := q) (x := x) (M := M2c3 k φ₀)
    fun y hy => Psi2_abs_le3 hk hφ (hlow y (uIcc_sub_Ici hq1 hx1 hy) (uIcc_sub_Iic hq2 hx2 hy)) ha
      (uIcc_sub_Ici hq1 hx1 hy)
  norm_num at h ⊢
  linarith

theorem Dt2_abs_le3 {x : ℝ} (hx1 : -(7 / 20) ≤ x) (hx2 : x ≤ Uu) :
    |Dt2 k a q x| ≤ M3c3 k φ₀ / 3 := by
  unfold Dt2
  have h := slopeInt_abs_le 2 (Psi3_continuous hpos) (p := q) (x := x) (M := M3c3 k φ₀)
    fun y hy => Psi3_abs_le3 hk hφ (hlow y (uIcc_sub_Ici hq1 hx1 hy) (uIcc_sub_Iic hq2 hx2 hy)) ha
      (uIcc_sub_Ici hq1 hx1 hy)
  norm_num at h ⊢
  linarith

variable (hc1 : -(7 / 20) ≤ c) (hc2 : c ≤ Uu)
include hc1 hc2

/-- **Bound for the second divided difference.** -/
theorem Tf0_abs_le3 {s : ℝ} (hs1 : -(7 / 20) ≤ s) (hs2 : s ≤ Uu) :
    |Tf0 k a q c s| ≤ M2c3 k φ₀ / 2 := by
  unfold Tf0
  have h := slopeInt_abs_le 0 (Dt1_continuous hpos) (p := c) (x := s) (M := M2c3 k φ₀ / 2)
    fun y hy => Dt1_abs_le3 hpos hk hφ hlow ha hq1 hq2 (uIcc_sub_Ici hc1 hs1 hy)
      (uIcc_sub_Iic hc2 hs2 hy)
  simpa using h

/-- **Bound for its derivative.** -/
theorem Tf1_abs_le3 {s : ℝ} (hs1 : -(7 / 20) ≤ s) (hs2 : s ≤ Uu) :
    |Tf1 k a q c s| ≤ M3c3 k φ₀ / 6 := by
  unfold Tf1
  have h := slopeInt_abs_le 1 (Dt2_continuous hpos) (p := c) (x := s) (M := M3c3 k φ₀ / 3)
    fun y hy => Dt2_abs_le3 hpos hk hφ hlow ha hq1 hq2 (uIcc_sub_Ici hc1 hs1 hy)
      (uIcc_sub_Iic hc2 hs2 hy)
  norm_num at h ⊢
  linarith

end T

end LatticeFracture

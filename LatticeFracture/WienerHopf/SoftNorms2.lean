/-
# Sharper norms of `log E` on the real axis, for `200 k_p ≤ k`

With `w = 1.006 k_p / k` and the envelopes of `SoftMid`:
`∫ |ℓ| ≤ 16.29 w`, `∫ ℓ'² ≤ 28.65 w²`, `∫ (t ℓ)² ≤ 166.3 w²`, `∫ (ℓ + t ℓ')² ≤ 767.1 w²`
(the first version, for `1000 k_p ≤ k`, had `19.62`, `213.5`, `328`, `5706`).
-/
import LatticeFracture.WienerHopf.SoftMid
import LatticeFracture.WienerHopf.SoftNorms

namespace LatticeFracture

open MeasureTheory Set

variable {k b kp ξ₁ ζ₁ β : ℝ}

section norms

variable (S : SoftData k b kp ξ₁ ζ₁ β) (hK : 200 * kp ≤ k)
include S hK

theorem SoftData.kappa_le2 : kp / k ≤ 1 / 200 := by
  rw [div_le_div_iff₀ S.kd.hk (by norm_num)]; linarith

theorem SoftData.eps_abs2 (t : ℝ) :
    |epsR k kp ξ₁ ζ₁ β t| ≤ 1.19 * (kp / k) ∧ |epsR k kp ξ₁ ζ₁ β t| ≤ 0.00595 := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hκ := S.kappa_le2 hK
  have key : |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ 1.19 / k := S.T_abs_le (by nlinarith [sq_nonneg t])
  have h1 : |epsR k kp ξ₁ ζ₁ β t| ≤ 1.19 * (kp / k) := by
    unfold epsR
    rw [abs_mul, abs_neg, abs_of_pos hkp]
    calc kp * |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ kp * (1.19 / k) := mul_le_mul_of_nonneg_left key hkp.le
      _ = 1.19 * (kp / k) := by ring
  exact ⟨h1, by linarith⟩

theorem SoftData.one_add_eps_pos2 (t : ℝ) : 0 < 1 + epsR k kp ξ₁ ζ₁ β t :=
  (abs_log_one_add_le2 (S.eps_abs2 hK t).2).2.1

theorem SoftData.epsR_continuous2 : Continuous (epsR k kp ξ₁ ζ₁ β) := by
  have hT : Continuous fun t : ℝ => Tk k ξ₁ ζ₁ β (t ^ 2) :=
    (Tf0_continuous S.kd.Phi0_pos).comp (continuous_pow 2)
  exact continuous_const.mul hT

theorem SoftData.ellR_continuous2 : Continuous (ellR k kp ξ₁ ζ₁ β) :=
  (continuous_const.add (S.epsR_continuous2 hK)).log fun t => (S.one_add_eps_pos2 hK t).ne'

theorem SoftData.ellR1_continuous2 : Continuous (ellR1 k kp ξ₁ ζ₁ β) := by
  have hT : Continuous fun t : ℝ => Tk1 k ξ₁ ζ₁ β (t ^ 2) :=
    (slopeInt_continuous' 1 (Dt2_continuous S.kd.Phi0_pos) _).comp (continuous_pow 2)
  have hnum : Continuous fun t : ℝ => -kp * (Tk1 k ξ₁ ζ₁ β (t ^ 2) * (2 * t)) :=
    continuous_const.mul (hT.mul (continuous_const.mul continuous_id))
  exact hnum.div (continuous_const.add (S.epsR_continuous2 hK))
    fun t => (S.one_add_eps_pos2 hK t).ne'

theorem SoftData.ellR_hasDerivAt2 (t : ℝ) :
    HasDerivAt (ellR k kp ξ₁ ζ₁ β) (ellR1 k kp ξ₁ ζ₁ β t) t := by
  have hT : HasDerivAt (Tk k ξ₁ ζ₁ β) (Tk1 k ξ₁ ζ₁ β (t ^ 2)) (t ^ 2) :=
    Tf0_hasDerivAt S.kd.Phi0_pos (t ^ 2)
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h2 := HasDerivAt.comp (h₂ := Tk k ξ₁ ζ₁ β) (h := fun t : ℝ => t ^ 2) t hT h1
  have h3 : HasDerivAt (fun t : ℝ => 1 + epsR k kp ξ₁ ζ₁ β t)
      (-kp * (Tk1 k ξ₁ ζ₁ β (t ^ 2) * (2 * t))) t := (h2.const_mul (-kp)).const_add 1
  exact h3.log (S.one_add_eps_pos2 hK t).ne'

/-- Near zone. -/
theorem SoftData.near_ell2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 9 / 2) :
    |ellR k kp ξ₁ ζ₁ β t| ≤ 1.006 * (kp / k) * 1.185 ∧
      |ellR1 k kp ξ₁ ζ₁ β t| ≤ 1.006 * (kp / k) * (0.3824 * t) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hs1 : -(1 / 4) ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have hs2 : t ^ 2 ≤ 81 / 4 := by nlinarith
  obtain ⟨n1, n2⟩ := S.near hs1 hs2
  obtain ⟨l1, l2, l3⟩ := abs_log_one_add_le2 (S.eps_abs2 hK t).2
  have he : |epsR k kp ξ₁ ζ₁ β t| ≤ kp / k * 1.185 := by
    unfold epsR
    rw [abs_mul, abs_neg, abs_of_pos hkp]
    calc kp * |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ kp * (1.185 / k) := mul_le_mul_of_nonneg_left n1 hkp.le
      _ = kp / k * 1.185 := by ring
  constructor
  · unfold ellR
    calc |Real.log (1 + epsR k kp ξ₁ ζ₁ β t)| ≤ 1.006 * |epsR k kp ξ₁ ζ₁ β t| := l1
      _ ≤ 1.006 * (kp / k * 1.185) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = 1.006 * (kp / k) * 1.185 := by ring
  · unfold ellR1
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hkp, abs_mul, abs_of_pos l2,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t), div_eq_mul_one_div]
    have a1 : kp * (|Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t)) ≤ kp * (0.1912 / k * (2 * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n2 (by linarith)) hkp.le
    have a2 := mul_le_mul a1 l3 (by positivity) (by positivity)
    refine a2.trans (le_of_eq ?_)
    ring

/-- Tail. -/
theorem SoftData.tail_ell2 {t : ℝ} (ht : 9 / 2 ≤ t) :
    |ellR k kp ξ₁ ζ₁ β t|
        ≤ 1.006 * (kp / k) * (7.693 / t ^ 2 + 260.0496 / t ^ 4 + 1381.76 / t ^ 6) ∧
      |ellR1 k kp ξ₁ ζ₁ β t| ≤ 1.006 * (kp / k) * (54.364 / t ^ 3 + 157.56 / t ^ 4
        + 3554.166 / t ^ 5 + 4285.632 / t ^ 6 + 32716.5952 / t ^ 7 + 150335.488 / t ^ 9) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have ht0 : 0 < t := by linarith
  have hs : (81 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
  have n1 := S.tail2_T hs
  have n2 := S.tail2_T1 ht
  obtain ⟨l1, l2, l3⟩ := abs_log_one_add_le2 (S.eps_abs2 hK t).2
  have he : |epsR k kp ξ₁ ζ₁ β t|
      ≤ kp / k * (7.693 / t ^ 2 + 260.0496 / t ^ 4 + 1381.76 / t ^ 6) := by
    unfold epsR
    rw [abs_mul, abs_neg, abs_of_pos hkp]
    calc kp * |Tk k ξ₁ ζ₁ β (t ^ 2)|
        ≤ kp * ((7.693 * t ^ 2 + 50.8) * (t ^ 2 + 27.2) / (k * (t ^ 2) ^ 3)) :=
          mul_le_mul_of_nonneg_left n1 hkp.le
      _ = kp / k * (7.693 / t ^ 2 + 260.0496 / t ^ 4 + 1381.76 / t ^ 6) := by
          field_simp; ring
  constructor
  · unfold ellR
    calc |Real.log (1 + epsR k kp ξ₁ ζ₁ β t)| ≤ 1.006 * |epsR k kp ξ₁ ζ₁ β t| := l1
      _ ≤ 1.006 * (kp / k * (7.693 / t ^ 2 + 260.0496 / t ^ 4 + 1381.76 / t ^ 6)) :=
          mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by ring
  · unfold ellR1
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hkp, abs_mul, abs_of_pos l2,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t), div_eq_mul_one_div]
    have a1 : kp * (|Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t))
        ≤ kp * ((54.364 / t ^ 3 + 157.56 / t ^ 4 + 3554.166 / t ^ 5 + 4285.632 / t ^ 6
          + 32716.5952 / t ^ 7 + 150335.488 / t ^ 9) / k) :=
      mul_le_mul_of_nonneg_left n2 hkp.le
    have a2 := mul_le_mul a1 l3 (by positivity) (by positivity)
    refine a2.trans (le_of_eq ?_)
    ring

/-- `∫ |ℓ| ≤ 16.29 w`. -/
theorem SoftData.norm_A12 :
    Integrable (fun t => |ellR k kp ξ₁ ζ₁ β t|) ∧
      ∫ t, |ellR k kp ξ₁ ζ₁ β t| ≤ 1.006 * (kp / k) * 16.29 := by
  have h := int_even_scaled (f := fun t => |ellR k kp ξ₁ ζ₁ β t|) (S.ellR_continuous2 hK).abs
    (fun t => by beta_reduce; rw [ellR_neg]) (fun t => abs_nonneg _)
    (T := 9 / 2) (M := 1.185) (w := 1.006 * (kp / k)) (by norm_num)
    ![7.693, 0, 260.0496, 0, 1381.76]
    (fun t h0 ht => (S.near_ell2 hK h0 ht).1)
    (fun t ht => by
      have e : ∑ j : Fin 5, (![7.693, 0, 260.0496, 0, 1381.76] : Fin 5 → ℝ) j / t ^ ((j : ℕ) + 2)
          = 7.693 / t ^ 2 + 260.0496 / t ^ 4 + 1381.76 / t ^ 6 := by
        simp [Fin.sum_univ_succ]; ring
      rw [e]
      exact (S.tail_ell2 hK ht).1)
  refine ⟨h.1, h.2.trans ?_⟩
  have hw : 0 ≤ 1.006 * (kp / k) := by
    have := S.kd.hk; have := S.kd.hkp; positivity
  refine mul_le_mul_of_nonneg_left ?_ hw
  simp [Fin.sum_univ_succ]
  norm_num

set_option maxHeartbeats 4000000 in
/-- `∫ ℓ'² ≤ 28.65 w²`. -/
theorem SoftData.norm_A22 :
    Integrable (fun t => ellR1 k kp ξ₁ ζ₁ β t ^ 2) ∧
      ∫ t, ellR1 k kp ξ₁ ζ₁ β t ^ 2 ≤ (1.006 * (kp / k)) ^ 2 * 28.65 := by
  have h := int_sq_even_scaled (h := ellR1 k kp ξ₁ ζ₁ β) (S.ellR1_continuous2 hK)
    (fun t => by rw [ellR1_neg, abs_neg])
    (T := 9 / 2) (w := 1.006 * (kp / k)) (by norm_num)
    ![0, 0.3824] ![0, 0, 54.364, 157.56, 3554.166, 4285.632, 32716.5952, 0, 150335.488]
    (fun t h0 ht => by
      have e : ∑ i : Fin 2, (![0, 0.3824] : Fin 2 → ℝ) i * t ^ (i : ℕ) = 0.3824 * t := by
        simp [Fin.sum_univ_succ]
      rw [e]
      exact (S.near_ell2 hK h0 ht).2)
    (fun t ht => by
      have e : ∑ j : Fin 9, (![0, 0, 54.364, 157.56, 3554.166, 4285.632, 32716.5952, 0, 150335.488] :
          Fin 9 → ℝ) j / t ^ ((j : ℕ) + 1)
          = 54.364 / t ^ 3 + 157.56 / t ^ 4 + 3554.166 / t ^ 5 + 4285.632 / t ^ 6 + 32716.5952 / t ^ 7
            + 150335.488 / t ^ 9 := by
        simp [Fin.sum_univ_succ]; ring
      rw [e]
      exact (S.tail_ell2 hK ht).2)
  refine ⟨h.1, h.2.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp [Fin.sum_univ_succ]
  norm_num

set_option maxHeartbeats 4000000 in
/-- `∫ (t ℓ)² ≤ 166.3 w²`. -/
theorem SoftData.norm_B12 :
    Integrable (fun t => (t * ellR k kp ξ₁ ζ₁ β t) ^ 2) ∧
      ∫ t, (t * ellR k kp ξ₁ ζ₁ β t) ^ 2 ≤ (1.006 * (kp / k)) ^ 2 * 166.3 := by
  have hw : 0 ≤ 1.006 * (kp / k) := by
    have := S.kd.hk; have := S.kd.hkp; positivity
  have h := int_sq_even_scaled (h := fun t => t * ellR k kp ξ₁ ζ₁ β t)
    (continuous_id.mul (S.ellR_continuous2 hK))
    (fun t => by beta_reduce; rw [ellR_neg, neg_mul, abs_neg])
    (T := 9 / 2) (w := 1.006 * (kp / k)) (by norm_num)
    ![0, 1.185] ![7.693, 0, 260.0496, 0, 1381.76]
    (fun t h0 ht => by
      have e : ∑ i : Fin 2, (![0, 1.185] : Fin 2 → ℝ) i * t ^ (i : ℕ) = 1.185 * t := by
        simp [Fin.sum_univ_succ]
      rw [e]
      beta_reduce
      rw [abs_mul, abs_of_nonneg h0]
      have := mul_le_mul_of_nonneg_left (S.near_ell2 hK h0 ht).1 h0
      linarith)
    (fun t ht => by
      have ht0 : 0 < t := by linarith
      have e : ∑ j : Fin 5, (![7.693, 0, 260.0496, 0, 1381.76] : Fin 5 → ℝ) j / t ^ ((j : ℕ) + 1)
          = t * (7.693 / t ^ 2 + 260.0496 / t ^ 4 + 1381.76 / t ^ 6) := by
        simp [Fin.sum_univ_succ]; field_simp; ring
      rw [e]
      beta_reduce
      rw [abs_mul, abs_of_pos ht0]
      have := mul_le_mul_of_nonneg_left (S.tail_ell2 hK ht).1 ht0.le
      linarith)
  refine ⟨h.1, h.2.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp [Fin.sum_univ_succ]
  norm_num

set_option maxHeartbeats 4000000 in
/-- `∫ (ℓ + t ℓ')² ≤ 767.1 w²`. -/
theorem SoftData.norm_B22 :
    Integrable (fun t => (ellR k kp ξ₁ ζ₁ β t + t * ellR1 k kp ξ₁ ζ₁ β t) ^ 2) ∧
      ∫ t, (ellR k kp ξ₁ ζ₁ β t + t * ellR1 k kp ξ₁ ζ₁ β t) ^ 2
        ≤ (1.006 * (kp / k)) ^ 2 * 767.1 := by
  have h := int_sq_even_scaled (h := fun t => ellR k kp ξ₁ ζ₁ β t + t * ellR1 k kp ξ₁ ζ₁ β t)
    ((S.ellR_continuous2 hK).add (continuous_id.mul (S.ellR1_continuous2 hK)))
    (fun t => by beta_reduce; rw [ellR_neg, ellR1_neg, neg_mul_neg])
    (T := 9 / 2) (w := 1.006 * (kp / k)) (by norm_num)
    ![1.185, 0, 0.3824] ![0, 62.057, 157.56, 3814.2156, 4285.632, 34098.3552, 0, 150335.488]
    (fun t h0 ht => by
      have e : ∑ i : Fin 3, (![1.185, 0, 0.3824] : Fin 3 → ℝ) i * t ^ (i : ℕ)
          = 1.185 + t * (0.3824 * t) := by
        simp [Fin.sum_univ_succ]; ring
      rw [e]
      beta_reduce
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h0]
      have h1 := (S.near_ell2 hK h0 ht).1
      have h2 := mul_le_mul_of_nonneg_left (S.near_ell2 hK h0 ht).2 h0
      linarith)
    (fun t ht => by
      have ht0 : 0 < t := by linarith
      have e : ∑ j : Fin 8, (![0, 62.057, 157.56, 3814.2156, 4285.632, 34098.3552, 0, 150335.488] :
          Fin 8 → ℝ) j / t ^ ((j : ℕ) + 1)
          = (7.693 / t ^ 2 + 260.0496 / t ^ 4 + 1381.76 / t ^ 6)
            + t * (54.364 / t ^ 3 + 157.56 / t ^ 4 + 3554.166 / t ^ 5 + 4285.632 / t ^ 6
              + 32716.5952 / t ^ 7 + 150335.488 / t ^ 9) := by
        simp [Fin.sum_univ_succ]; field_simp; ring
      rw [e]
      beta_reduce
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos ht0]
      have h1 := (S.tail_ell2 hK ht).1
      have h2 := mul_le_mul_of_nonneg_left (S.tail_ell2 hK ht).2 ht0.le
      linarith)
  refine ⟨h.1, h.2.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp [Fin.sum_univ_succ]
  norm_num

end norms

end LatticeFracture

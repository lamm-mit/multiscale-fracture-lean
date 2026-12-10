/-
# Norms of `log E` on the real axis for the glue threshold `k/100`

With `w = 1.0122 k_p / k` and majorants on the four zones `[0, 4.1]`, `[4.1, 4.5]`,
`[4.5, 6.25]`, `[6.25, ∞)`:
`∫ |ℓ| ≤ 10.12 w`, `∫ ℓ'² ≤ 10.71 w²`, `∫ (t ℓ)² ≤ 77.92 w²`, `∫ (ℓ + t ℓ')² ≤ 311.3 w²`.
-/
import LatticeFracture.WienerHopf.SoftMid3
import LatticeFracture.WienerHopf.SoftNorms
import LatticeFracture.WienerHopf.SoftInt3

namespace LatticeFracture

open MeasureTheory Set

variable {k b kp ξ₁ ζ₁ β : ℝ}

section norms

variable (S : SoftData3 k b kp ξ₁ ζ₁ β) (hK : 100 * kp ≤ k)
include S hK

theorem SoftData3.kappa_le2 : kp / k ≤ 1 / 100 := by
  rw [div_le_div_iff₀ S.kd.hk (by norm_num)]; linarith

theorem SoftData3.eps_abs2 (t : ℝ) :
    |epsR k kp ξ₁ ζ₁ β t| ≤ 1.205 * (kp / k) ∧ |epsR k kp ξ₁ ζ₁ β t| ≤ 0.01205 := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hκ := S.kappa_le2 hK
  have key : |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ 1.205 / k := S.T_abs_le (by nlinarith [sq_nonneg t])
  have h1 : |epsR k kp ξ₁ ζ₁ β t| ≤ 1.205 * (kp / k) := by
    unfold epsR
    rw [abs_mul, abs_neg, abs_of_pos hkp]
    calc kp * |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ kp * (1.205 / k) := mul_le_mul_of_nonneg_left key hkp.le
      _ = 1.205 * (kp / k) := by ring
  exact ⟨h1, by linarith⟩

theorem SoftData3.one_add_eps_pos2 (t : ℝ) : 0 < 1 + epsR k kp ξ₁ ζ₁ β t :=
  (abs_log_one_add_le3 (S.eps_abs2 hK t).2).2.1

theorem SoftData3.epsR_continuous2 : Continuous (epsR k kp ξ₁ ζ₁ β) := by
  have hT : Continuous fun t : ℝ => Tk k ξ₁ ζ₁ β (t ^ 2) :=
    (Tf0_continuous S.kd.Phi0_pos).comp (continuous_pow 2)
  exact continuous_const.mul hT

theorem SoftData3.ellR_continuous2 : Continuous (ellR k kp ξ₁ ζ₁ β) :=
  (continuous_const.add (S.epsR_continuous2 hK)).log fun t => (S.one_add_eps_pos2 hK t).ne'

theorem SoftData3.ellR1_continuous2 : Continuous (ellR1 k kp ξ₁ ζ₁ β) := by
  have hT : Continuous fun t : ℝ => Tk1 k ξ₁ ζ₁ β (t ^ 2) :=
    (slopeInt_continuous' 1 (Dt2_continuous S.kd.Phi0_pos) _).comp (continuous_pow 2)
  have hnum : Continuous fun t : ℝ => -kp * (Tk1 k ξ₁ ζ₁ β (t ^ 2) * (2 * t)) :=
    continuous_const.mul (hT.mul (continuous_const.mul continuous_id))
  exact hnum.div (continuous_const.add (S.epsR_continuous2 hK))
    fun t => (S.one_add_eps_pos2 hK t).ne'

theorem SoftData3.ellR_hasDerivAt2 (t : ℝ) :
    HasDerivAt (ellR k kp ξ₁ ζ₁ β) (ellR1 k kp ξ₁ ζ₁ β t) t := by
  have hT : HasDerivAt (Tk k ξ₁ ζ₁ β) (Tk1 k ξ₁ ζ₁ β (t ^ 2)) (t ^ 2) :=
    Tf0_hasDerivAt S.kd.Phi0_pos (t ^ 2)
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h2 := HasDerivAt.comp (h₂ := Tk k ξ₁ ζ₁ β) (h := fun t : ℝ => t ^ 2) t hT h1
  have h3 : HasDerivAt (fun t : ℝ => 1 + epsR k kp ξ₁ ζ₁ β t)
      (-kp * (Tk1 k ξ₁ ζ₁ β (t ^ 2) * (2 * t))) t := (h2.const_mul (-kp)).const_add 1
  exact h3.log (S.one_add_eps_pos2 hK t).ne'


/-- Inner near zone `t ≤ 4.1`. -/
theorem SoftData3.ell_z1 {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 41 / 10) :
    |ellR k kp ξ₁ ζ₁ β t| ≤ 1.0122 * (kp / k) * (0.623) ∧
      |ellR1 k kp ξ₁ ζ₁ β t| ≤ 1.0122 * (kp / k) * (0.1652 * t) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hs1 : -(7 / 20) ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have hs2 : t ^ 2 ≤ 1681 / 100 := by nlinarith
  obtain ⟨n1', n2'⟩ := S.near3 hs1 hs2
  have n1 : |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ 0.623 / k := n1'
  have n2 : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t) ≤ 0.1652 * t / k := by
    calc |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t) ≤ 0.0826 / k * (2 * t) :=
          mul_le_mul_of_nonneg_right n2' (by linarith)
      _ = 0.1652 * t / k := by ring
  obtain ⟨l1, l2, l3⟩ := abs_log_one_add_le3 (S.eps_abs2 hK t).2
  have he : |epsR k kp ξ₁ ζ₁ β t| ≤ kp / k * (0.623) := by
    unfold epsR
    rw [abs_mul, abs_neg, abs_of_pos hkp]
    calc kp * |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ kp * ((0.623) / k) := mul_le_mul_of_nonneg_left n1 hkp.le
      _ = kp / k * (0.623) := by ring
  constructor
  · unfold ellR
    calc |Real.log (1 + epsR k kp ξ₁ ζ₁ β t)| ≤ 1.0122 * |epsR k kp ξ₁ ζ₁ β t| := l1
      _ ≤ 1.0122 * (kp / k * (0.623)) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by ring
  · unfold ellR1
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hkp, abs_mul, abs_of_pos l2,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t), div_eq_mul_one_div]
    have a1 : kp * (|Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t)) ≤ kp * ((0.1652 * t) / k) :=
      mul_le_mul_of_nonneg_left n2 hkp.le
    have a2 := mul_le_mul a1 l3 (by positivity) (by positivity)
    refine a2.trans (le_of_eq ?_)
    ring

/-- Near zone `t ≤ 4.5`. -/
theorem SoftData3.ell_z2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 9 / 2) :
    |ellR k kp ξ₁ ζ₁ β t| ≤ 1.0122 * (kp / k) * (1.205) ∧
      |ellR1 k kp ξ₁ ζ₁ β t| ≤ 1.0122 * (kp / k) * (0.3916 * t) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hs1 : -(7 / 20) ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have hs2 : t ^ 2 ≤ 81 / 4 := by nlinarith
  obtain ⟨n1', n2'⟩ := S.near hs1 hs2
  have n1 : |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ 1.205 / k := n1'
  have n2 : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t) ≤ 0.3916 * t / k := by
    calc |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t) ≤ 0.1958 / k * (2 * t) :=
          mul_le_mul_of_nonneg_right n2' (by linarith)
      _ = 0.3916 * t / k := by ring
  obtain ⟨l1, l2, l3⟩ := abs_log_one_add_le3 (S.eps_abs2 hK t).2
  have he : |epsR k kp ξ₁ ζ₁ β t| ≤ kp / k * (1.205) := by
    unfold epsR
    rw [abs_mul, abs_neg, abs_of_pos hkp]
    calc kp * |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ kp * ((1.205) / k) := mul_le_mul_of_nonneg_left n1 hkp.le
      _ = kp / k * (1.205) := by ring
  constructor
  · unfold ellR
    calc |Real.log (1 + epsR k kp ξ₁ ζ₁ β t)| ≤ 1.0122 * |epsR k kp ξ₁ ζ₁ β t| := l1
      _ ≤ 1.0122 * (kp / k * (1.205)) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by ring
  · unfold ellR1
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hkp, abs_mul, abs_of_pos l2,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t), div_eq_mul_one_div]
    have a1 : kp * (|Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t)) ≤ kp * ((0.3916 * t) / k) :=
      mul_le_mul_of_nonneg_left n2 hkp.le
    have a2 := mul_le_mul a1 l3 (by positivity) (by positivity)
    refine a2.trans (le_of_eq ?_)
    ring

/-- Middle zone `4.5 ≤ t ≤ 6.25`. -/
theorem SoftData3.ell_z3 {t : ℝ} (ht1 : 9 / 2 ≤ t) (ht : t ≤ 25 / 4) :
    |ellR k kp ξ₁ ζ₁ β t| ≤ 1.0122 * (kp / k) * (7.693 / t ^ 2) ∧
      |ellR1 k kp ξ₁ ζ₁ β t| ≤ 1.0122 * (kp / k) * (46.158 / t ^ 3 + 3600.324 / t ^ 5) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have ht0 : (0 : ℝ) ≤ t := by linarith
  obtain ⟨n1, n2⟩ := S.mid_env ht1 ht
  obtain ⟨l1, l2, l3⟩ := abs_log_one_add_le3 (S.eps_abs2 hK t).2
  have he : |epsR k kp ξ₁ ζ₁ β t| ≤ kp / k * (7.693 / t ^ 2) := by
    unfold epsR
    rw [abs_mul, abs_neg, abs_of_pos hkp]
    calc kp * |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ kp * ((7.693 / t ^ 2) / k) := mul_le_mul_of_nonneg_left n1 hkp.le
      _ = kp / k * (7.693 / t ^ 2) := by ring
  constructor
  · unfold ellR
    calc |Real.log (1 + epsR k kp ξ₁ ζ₁ β t)| ≤ 1.0122 * |epsR k kp ξ₁ ζ₁ β t| := l1
      _ ≤ 1.0122 * (kp / k * (7.693 / t ^ 2)) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by ring
  · unfold ellR1
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hkp, abs_mul, abs_of_pos l2,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t), div_eq_mul_one_div]
    have a1 : kp * (|Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t)) ≤ kp * ((46.158 / t ^ 3 + 3600.324 / t ^ 5) / k) :=
      mul_le_mul_of_nonneg_left n2 hkp.le
    have a2 := mul_le_mul a1 l3 (by positivity) (by positivity)
    refine a2.trans (le_of_eq ?_)
    ring

/-- Far zone `t ≥ 6.25`. -/
theorem SoftData3.ell_z4 {t : ℝ} (ht1 : 25 / 4 ≤ t) :
    |ellR k kp ξ₁ ζ₁ β t| ≤ 1.0122 * (kp / k) * (7.32 / t ^ 2 + 250.636 / t ^ 4 + 1386.84 / t ^ 6) ∧
      |ellR1 k kp ξ₁ ζ₁ β t| ≤ 1.0122 * (kp / k) * (54.364 / t ^ 3 + 157.56 / t ^ 4 + 2486.6812 / t ^ 5 + 4301.388 / t ^ 6 + 32916.8112 / t ^ 7 + 151442.928 / t ^ 9) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have ht0 : (0 : ℝ) ≤ t := by linarith
  obtain ⟨n1, n2⟩ := S.far_env ht1
  obtain ⟨l1, l2, l3⟩ := abs_log_one_add_le3 (S.eps_abs2 hK t).2
  have he : |epsR k kp ξ₁ ζ₁ β t| ≤ kp / k * (7.32 / t ^ 2 + 250.636 / t ^ 4 + 1386.84 / t ^ 6) := by
    unfold epsR
    rw [abs_mul, abs_neg, abs_of_pos hkp]
    calc kp * |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ kp * ((7.32 / t ^ 2 + 250.636 / t ^ 4 + 1386.84 / t ^ 6) / k) := mul_le_mul_of_nonneg_left n1 hkp.le
      _ = kp / k * (7.32 / t ^ 2 + 250.636 / t ^ 4 + 1386.84 / t ^ 6) := by ring
  constructor
  · unfold ellR
    calc |Real.log (1 + epsR k kp ξ₁ ζ₁ β t)| ≤ 1.0122 * |epsR k kp ξ₁ ζ₁ β t| := l1
      _ ≤ 1.0122 * (kp / k * (7.32 / t ^ 2 + 250.636 / t ^ 4 + 1386.84 / t ^ 6)) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by ring
  · unfold ellR1
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hkp, abs_mul, abs_of_pos l2,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t), div_eq_mul_one_div]
    have a1 : kp * (|Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t)) ≤ kp * ((54.364 / t ^ 3 + 157.56 / t ^ 4 + 2486.6812 / t ^ 5 + 4301.388 / t ^ 6 + 32916.8112 / t ^ 7 + 151442.928 / t ^ 9) / k) :=
      mul_le_mul_of_nonneg_left n2 hkp.le
    have a2 := mul_le_mul a1 l3 (by positivity) (by positivity)
    refine a2.trans (le_of_eq ?_)
    ring

/-- `∫ |ℓ| ≤ 10.12 w`. -/
theorem SoftData3.norm_A12 :
    Integrable (fun t => |ellR k kp ξ₁ ζ₁ β t|) ∧
      ∫ t, |ellR k kp ξ₁ ζ₁ β t| ≤ 1.0122 * (kp / k) * 10.12 := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1.0122 * (kp / k) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    have := S.kd.hk; have := S.kd.hkp; rw [hw]; positivity
  have h := int_even_four (F := fun t => |ellR k kp ξ₁ ζ₁ β t|) (S.ellR_continuous2 hK).abs
    (fun t => by beta_reduce; rw [ellR_neg]) (fun t => abs_nonneg _)
    (T₁ := 41 / 10) (T₂ := 9 / 2) (T₃ := 25 / 4) (by norm_num) (by norm_num) (by norm_num)
    (fun _ : Fin 1 => w * 0.623) (fun _ => 0) (fun _ : Fin 1 => w * 1.205) (fun _ => 0)
    (fun _ : Fin 1 => w * 7.693) (fun _ => 0) ![w * 7.32, w * 250.636, w * 1386.84] ![0, 2, 4]
    (fun t h0 ht => by
      have := (S.ell_z1 hK h0 ht).1
      rw [← hw] at this
      simpa using this)
    (fun t h1 ht => by
      have := (S.ell_z2 hK (by linarith) ht).1
      rw [← hw] at this
      simpa using this)
    (fun t h1 ht => by
      have := (S.ell_z3 hK h1 ht).1
      rw [← hw] at this
      simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, zero_add]
      rw [mul_div_assoc]; exact this)
    (fun t h1 => by
      have := (S.ell_z4 hK h1).1
      rw [← hw] at this
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]; ring)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← hw]
  simp [Fin.sum_univ_succ]
  norm_num
  nlinarith


set_option maxHeartbeats 4000000 in
/-- `∫ ℓ'² ≤ 10.71 w²`. -/
theorem SoftData3.norm_A22 :
    Integrable (fun t => (ellR1 k kp ξ₁ ζ₁ β t) ^ 2) ∧
      ∫ t, (ellR1 k kp ξ₁ ζ₁ β t) ^ 2 ≤ (1.0122 * (kp / k)) ^ 2 * 10.71 := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1.0122 * (kp / k) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    have := S.kd.hk; have := S.kd.hkp; rw [hw]; positivity
  have h := int_even_four (F := fun t => (ellR1 k kp ξ₁ ζ₁ β t) ^ 2) ((S.ellR1_continuous2 hK).pow 2)
    (fun t => by beta_reduce; rw [ellR1_neg, neg_sq]) (fun t => sq_nonneg _)
    (T₁ := 41 / 10) (T₂ := 9 / 2) (T₃ := 25 / 4) (by norm_num) (by norm_num) (by norm_num)
    (fun x : Fin 1 × Fin 1 => (![w * 0.1652] : Fin 1 → ℝ) x.1 * (![w * 0.1652] : Fin 1 → ℝ) x.2)
      (fun x : Fin 1 × Fin 1 => (![1] : Fin 1 → ℕ) x.1 + (![1] : Fin 1 → ℕ) x.2)
    (fun x : Fin 1 × Fin 1 => (![w * 0.3916] : Fin 1 → ℝ) x.1 * (![w * 0.3916] : Fin 1 → ℝ) x.2)
      (fun x : Fin 1 × Fin 1 => (![1] : Fin 1 → ℕ) x.1 + (![1] : Fin 1 → ℕ) x.2)
    (fun x : Fin 2 × Fin 2 => (![w * 46.158, w * 3600.324] : Fin 2 → ℝ) x.1 * (![w * 46.158, w * 3600.324] : Fin 2 → ℝ) x.2)
      (fun x : Fin 2 × Fin 2 => (![2, 4] : Fin 2 → ℕ) x.1 + (![2, 4] : Fin 2 → ℕ) x.2)
    (fun x : Fin 6 × Fin 6 => (![w * 54.364, w * 157.56, w * 2486.6812, w * 4301.388, w * 32916.8112, w * 151442.928] : Fin 6 → ℝ) x.1 * (![w * 54.364, w * 157.56, w * 2486.6812, w * 4301.388, w * 32916.8112, w * 151442.928] : Fin 6 → ℝ) x.2)
      (fun x : Fin 6 × Fin 6 => (![2, 3, 4, 5, 6, 8] : Fin 6 → ℕ) x.1 + (![2, 3, 4, 5, 6, 8] : Fin 6 → ℕ) x.2)
    (fun t h0 ht => sq_le_pow_sum (![w * 0.1652] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) (by
      have := (S.ell_z1 hK h0 ht).2
      rw [← hw] at this
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
    (fun t h0 ht => sq_le_pow_sum (![w * 0.3916] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) (by
      have := (S.ell_z2 hK (by linarith) ht).2
      rw [← hw] at this
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
    (fun t h0 ht => sq_le_inv_sum (by linarith) (![w * 46.158, w * 3600.324] : Fin 2 → ℝ) (![2, 4] : Fin 2 → ℕ) (by
      have := (S.ell_z3 hK h0 ht).2
      rw [← hw] at this
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
    (fun t h0 => sq_le_inv_sum (by linarith) (![w * 54.364, w * 157.56, w * 2486.6812, w * 4301.388, w * 32916.8112, w * 151442.928] : Fin 6 → ℝ) (![2, 3, 4, 5, 6, 8] : Fin 6 → ℕ) (by
      have := (S.ell_z4 hK h0).2
      rw [← hw] at this
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← hw]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num
  nlinarith [sq_nonneg w]

set_option maxHeartbeats 4000000 in
/-- `∫ (t ℓ)² ≤ 77.92 w²`. -/
theorem SoftData3.norm_B12 :
    Integrable (fun t => (t * ellR k kp ξ₁ ζ₁ β t) ^ 2) ∧
      ∫ t, (t * ellR k kp ξ₁ ζ₁ β t) ^ 2 ≤ (1.0122 * (kp / k)) ^ 2 * 77.92 := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1.0122 * (kp / k) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    have := S.kd.hk; have := S.kd.hkp; rw [hw]; positivity
  have h := int_even_four (F := fun t => (t * ellR k kp ξ₁ ζ₁ β t) ^ 2) ((continuous_id.mul (S.ellR_continuous2 hK)).pow 2)
    (fun t => by beta_reduce; rw [ellR_neg]; ring) (fun t => sq_nonneg _)
    (T₁ := 41 / 10) (T₂ := 9 / 2) (T₃ := 25 / 4) (by norm_num) (by norm_num) (by norm_num)
    (fun x : Fin 1 × Fin 1 => (![w * 0.623] : Fin 1 → ℝ) x.1 * (![w * 0.623] : Fin 1 → ℝ) x.2)
      (fun x : Fin 1 × Fin 1 => (![1] : Fin 1 → ℕ) x.1 + (![1] : Fin 1 → ℕ) x.2)
    (fun x : Fin 1 × Fin 1 => (![w * 1.205] : Fin 1 → ℝ) x.1 * (![w * 1.205] : Fin 1 → ℝ) x.2)
      (fun x : Fin 1 × Fin 1 => (![1] : Fin 1 → ℕ) x.1 + (![1] : Fin 1 → ℕ) x.2)
    (fun x : Fin 1 × Fin 1 => (![w * 7.693] : Fin 1 → ℝ) x.1 * (![w * 7.693] : Fin 1 → ℝ) x.2)
      (fun x : Fin 1 × Fin 1 => (![0] : Fin 1 → ℕ) x.1 + (![0] : Fin 1 → ℕ) x.2)
    (fun x : Fin 3 × Fin 3 => (![w * 7.32, w * 250.636, w * 1386.84] : Fin 3 → ℝ) x.1 * (![w * 7.32, w * 250.636, w * 1386.84] : Fin 3 → ℝ) x.2)
      (fun x : Fin 3 × Fin 3 => (![0, 2, 4] : Fin 3 → ℕ) x.1 + (![0, 2, 4] : Fin 3 → ℕ) x.2)
    (fun t h0 ht => sq_le_pow_sum (![w * 0.623] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) (by
      have ht0 : (0 : ℝ) ≤ t := by linarith
      rw [abs_mul, abs_of_nonneg ht0]
      have := mul_le_mul_of_nonneg_left (S.ell_z1 hK h0 ht).1 ht0
      rw [← hw] at this
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
    (fun t h0 ht => sq_le_pow_sum (![w * 1.205] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) (by
      have ht0 : (0 : ℝ) ≤ t := by linarith
      rw [abs_mul, abs_of_nonneg ht0]
      have := mul_le_mul_of_nonneg_left (S.ell_z2 hK (by linarith) ht).1 ht0
      rw [← hw] at this
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
    (fun t h0 ht => sq_le_inv_sum (by linarith) (![w * 7.693] : Fin 1 → ℝ) (![0] : Fin 1 → ℕ) (by
      have ht0 : (0 : ℝ) ≤ t := by linarith
      rw [abs_mul, abs_of_nonneg ht0]
      have := mul_le_mul_of_nonneg_left (S.ell_z3 hK h0 ht).1 ht0
      rw [← hw] at this
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
    (fun t h0 => sq_le_inv_sum (by linarith) (![w * 7.32, w * 250.636, w * 1386.84] : Fin 3 → ℝ) (![0, 2, 4] : Fin 3 → ℕ) (by
      have ht0 : (0 : ℝ) ≤ t := by linarith
      rw [abs_mul, abs_of_nonneg ht0]
      have := mul_le_mul_of_nonneg_left (S.ell_z4 hK h0).1 ht0
      rw [← hw] at this
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← hw]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num
  nlinarith [sq_nonneg w]

set_option maxHeartbeats 4000000 in
/-- `∫ (ℓ + t ℓ')² ≤ 311.3 w²`. -/
theorem SoftData3.norm_B22 :
    Integrable (fun t => (ellR k kp ξ₁ ζ₁ β t + t * ellR1 k kp ξ₁ ζ₁ β t) ^ 2) ∧
      ∫ t, (ellR k kp ξ₁ ζ₁ β t + t * ellR1 k kp ξ₁ ζ₁ β t) ^ 2 ≤ (1.0122 * (kp / k)) ^ 2 * 311.3 := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1.0122 * (kp / k) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    have := S.kd.hk; have := S.kd.hkp; rw [hw]; positivity
  have h := int_even_four (F := fun t => (ellR k kp ξ₁ ζ₁ β t + t * ellR1 k kp ξ₁ ζ₁ β t) ^ 2) (((S.ellR_continuous2 hK).add (continuous_id.mul (S.ellR1_continuous2 hK))).pow 2)
    (fun t => by beta_reduce; rw [ellR_neg, ellR1_neg]; ring) (fun t => sq_nonneg _)
    (T₁ := 41 / 10) (T₂ := 9 / 2) (T₃ := 25 / 4) (by norm_num) (by norm_num) (by norm_num)
    (fun x : Fin 2 × Fin 2 => (![w * 0.623, w * 0.1652] : Fin 2 → ℝ) x.1 * (![w * 0.623, w * 0.1652] : Fin 2 → ℝ) x.2)
      (fun x : Fin 2 × Fin 2 => (![0, 2] : Fin 2 → ℕ) x.1 + (![0, 2] : Fin 2 → ℕ) x.2)
    (fun x : Fin 2 × Fin 2 => (![w * 1.205, w * 0.3916] : Fin 2 → ℝ) x.1 * (![w * 1.205, w * 0.3916] : Fin 2 → ℝ) x.2)
      (fun x : Fin 2 × Fin 2 => (![0, 2] : Fin 2 → ℕ) x.1 + (![0, 2] : Fin 2 → ℕ) x.2)
    (fun x : Fin 2 × Fin 2 => (![w * 53.851, w * 3600.324] : Fin 2 → ℝ) x.1 * (![w * 53.851, w * 3600.324] : Fin 2 → ℝ) x.2)
      (fun x : Fin 2 × Fin 2 => (![1, 3] : Fin 2 → ℕ) x.1 + (![1, 3] : Fin 2 → ℕ) x.2)
    (fun x : Fin 6 × Fin 6 => (![w * 61.684, w * 157.56, w * 2737.3172, w * 4301.388, w * 34303.6512, w * 151442.928] : Fin 6 → ℝ) x.1 * (![w * 61.684, w * 157.56, w * 2737.3172, w * 4301.388, w * 34303.6512, w * 151442.928] : Fin 6 → ℝ) x.2)
      (fun x : Fin 6 × Fin 6 => (![1, 2, 3, 4, 5, 7] : Fin 6 → ℕ) x.1 + (![1, 2, 3, 4, 5, 7] : Fin 6 → ℕ) x.2)
    (fun t h0 ht => sq_le_pow_sum (![w * 0.623, w * 0.1652] : Fin 2 → ℝ) (![0, 2] : Fin 2 → ℕ) (by
      have ht0 : (0 : ℝ) ≤ t := by linarith
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht0]
      have q1 := (S.ell_z1 hK h0 ht).1
      have q2 := mul_le_mul_of_nonneg_left (S.ell_z1 hK h0 ht).2 ht0
      rw [← hw] at q1 q2
      have := add_le_add q1 q2
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
    (fun t h0 ht => sq_le_pow_sum (![w * 1.205, w * 0.3916] : Fin 2 → ℝ) (![0, 2] : Fin 2 → ℕ) (by
      have ht0 : (0 : ℝ) ≤ t := by linarith
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht0]
      have q1 := (S.ell_z2 hK (by linarith) ht).1
      have q2 := mul_le_mul_of_nonneg_left (S.ell_z2 hK (by linarith) ht).2 ht0
      rw [← hw] at q1 q2
      have := add_le_add q1 q2
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
    (fun t h0 ht => sq_le_inv_sum (by linarith) (![w * 53.851, w * 3600.324] : Fin 2 → ℝ) (![1, 3] : Fin 2 → ℕ) (by
      have ht0 : (0 : ℝ) ≤ t := by linarith
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht0]
      have q1 := (S.ell_z3 hK h0 ht).1
      have q2 := mul_le_mul_of_nonneg_left (S.ell_z3 hK h0 ht).2 ht0
      rw [← hw] at q1 q2
      have := add_le_add q1 q2
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
    (fun t h0 => sq_le_inv_sum (by linarith) (![w * 61.684, w * 157.56, w * 2737.3172, w * 4301.388, w * 34303.6512, w * 151442.928] : Fin 6 → ℝ) (![1, 2, 3, 4, 5, 7] : Fin 6 → ℕ) (by
      have ht0 : (0 : ℝ) ≤ t := by linarith
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht0]
      have q1 := (S.ell_z4 hK h0).1
      have q2 := mul_le_mul_of_nonneg_left (S.ell_z4 hK h0).2 ht0
      rw [← hw] at q1 q2
      have := add_le_add q1 q2
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try field_simp
      try ring))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← hw]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num
  nlinarith [sq_nonneg w]

end norms

end LatticeFracture

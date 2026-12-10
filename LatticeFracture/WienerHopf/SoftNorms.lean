/-
# Norms of `log E` on the real axis

With `ε(t) = -k_p T(t²)` (so `E = 1 + ε` on the real axis), `ℓ = log(1 + ε)` and
`w = 1.0025 k_p / k`, for `1000 k_p ≤ k`:

* `∫ |ℓ| ≤ 19.62 w`,
* `∫ ℓ'² ≤ 213.5 w²`,
* `∫ (t ℓ)² ≤ 328 w²`,
* `∫ (ℓ + t ℓ')² ≤ 5706 w²`.
-/
import LatticeFracture.WienerHopf.SoftEnv
import LatticeFracture.WienerHopf.SoftInt

namespace LatticeFracture

open MeasureTheory Set

theorem slopeInt_continuous' (j : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (p : ℝ) :
    Continuous (slopeInt j g p) := by
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (x : ℝ) (θ : ℝ) => θ ^ j * g (p + θ * (x - p))) (by fun_prop) 0 1
  exact h

theorem abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 0.00241) :
    |Real.log (1 + x)| ≤ 1.0025 * |x| ∧ 0 < 1 + x ∧ 1 / (1 + x) ≤ 1.0025 := by
  have h := abs_le.mp hx
  have hpos : 0 < 1 + x := by linarith
  have h1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have h2 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hpos
  have h3 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  have h4 : 1 / (1 + x) ≤ 1.0025 := by rw [div_le_iff₀ hpos]; nlinarith
  refine ⟨?_, hpos, h4⟩
  rw [h3] at h2
  rcases le_total 0 x with hx0 | hx0
  · have : 0 ≤ x / (1 + x) := by positivity
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hx0]; linarith
  · have h5 : x * 1.0025 ≤ x / (1 + x) := by
      rw [le_div_iff₀ hpos]
      nlinarith [mul_nonneg (neg_nonneg.mpr hx0) (show (0 : ℝ) ≤ 1.0025 * (1 + x) - 1 by linarith)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hx0]; linarith

/-- Scaled `L¹` envelope bound. -/
theorem int_even_scaled {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ t, f (-t) = f t)
    (h0 : ∀ t, 0 ≤ f t) {T M w : ℝ} (hT : 0 < T) {m : ℕ} (c : Fin m → ℝ)
    (hnear : ∀ t, 0 ≤ t → t ≤ T → f t ≤ w * M)
    (htail : ∀ t, T ≤ t → f t ≤ w * ∑ j, c j / t ^ ((j : ℕ) + 2)) :
    Integrable f ∧
      ∫ t, f t ≤ w * (2 * (T * M + ∑ j, c j / ((((j : ℕ) : ℝ) + 1) * T ^ ((j : ℕ) + 1)))) := by
  have h := int_even_le hf he h0 hT (M := w * M) (fun j => w * c j) hnear (fun t ht => by
    refine (htail t ht).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring)
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  have e : (∑ j, w * c j / ((((j : ℕ) : ℝ) + 1) * T ^ ((j : ℕ) + 1)))
      = w * ∑ j, c j / ((((j : ℕ) : ℝ) + 1) * T ^ ((j : ℕ) + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]; ring

/-- Scaled `L²` envelope bound. -/
theorem int_sq_even_scaled {h : ℝ → ℝ} (hh : Continuous h) (he : ∀ t, |h (-t)| = |h t|)
    {T w : ℝ} (hT : 0 < T) {n m : ℕ} (p : Fin n → ℝ) (c : Fin m → ℝ)
    (hnear : ∀ t, 0 ≤ t → t ≤ T → |h t| ≤ w * ∑ i, p i * t ^ (i : ℕ))
    (htail : ∀ t, T ≤ t → |h t| ≤ w * ∑ j, c j / t ^ ((j : ℕ) + 1)) :
    Integrable (fun t => h t ^ 2) ∧
      ∫ t, h t ^ 2 ≤ w ^ 2 * (2 * ((∑ i, ∑ j, p i * p j * T ^ ((i : ℕ) + (j : ℕ) + 1)
            / ((((i : ℕ) + (j : ℕ) : ℕ) : ℝ) + 1))
          + ∑ i, ∑ j, c i * c j / (((((i : ℕ) + (j : ℕ) : ℕ) : ℝ) + 1)
            * T ^ ((i : ℕ) + (j : ℕ) + 1)))) := by
  have h1 := int_sq_even_le hh he hT (fun i => w * p i) (fun j => w * c j)
    (fun t h0 ht => by
      refine (hnear t h0 ht).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (fun t ht => by
      refine (htail t ht).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)
  refine ⟨h1.1, h1.2.trans (le_of_eq ?_)⟩
  have e1 : (∑ i, ∑ j, w * p i * (w * p j) * T ^ ((i : ℕ) + (j : ℕ) + 1)
        / ((((i : ℕ) + (j : ℕ) : ℕ) : ℝ) + 1))
      = w ^ 2 * ∑ i, ∑ j, p i * p j * T ^ ((i : ℕ) + (j : ℕ) + 1)
        / ((((i : ℕ) + (j : ℕ) : ℕ) : ℝ) + 1) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : (∑ i, ∑ j, w * c i * (w * c j) / (((((i : ℕ) + (j : ℕ) : ℕ) : ℝ) + 1)
        * T ^ ((i : ℕ) + (j : ℕ) + 1)))
      = w ^ 2 * ∑ i, ∑ j, c i * c j / (((((i : ℕ) + (j : ℕ) : ℕ) : ℝ) + 1)
        * T ^ ((i : ℕ) + (j : ℕ) + 1)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]; ring

/-- `ε(t) = E(t) - 1` on the real axis. -/
noncomputable def epsR (k kp ξ₁ ζ₁ β t : ℝ) : ℝ := -kp * Tk k ξ₁ ζ₁ β (t ^ 2)
/-- `ℓ = log E` on the real axis. -/
noncomputable def ellR (k kp ξ₁ ζ₁ β t : ℝ) : ℝ := Real.log (1 + epsR k kp ξ₁ ζ₁ β t)
/-- `ℓ'`. -/
noncomputable def ellR1 (k kp ξ₁ ζ₁ β t : ℝ) : ℝ :=
  -kp * (Tk1 k ξ₁ ζ₁ β (t ^ 2) * (2 * t)) / (1 + epsR k kp ξ₁ ζ₁ β t)

variable {k b kp ξ₁ ζ₁ β : ℝ}

theorem epsR_neg (t : ℝ) : epsR k kp ξ₁ ζ₁ β (-t) = epsR k kp ξ₁ ζ₁ β t := by
  unfold epsR; rw [neg_sq]

theorem ellR_neg (t : ℝ) : ellR k kp ξ₁ ζ₁ β (-t) = ellR k kp ξ₁ ζ₁ β t := by
  unfold ellR; rw [epsR_neg]

theorem ellR1_neg (t : ℝ) : ellR1 k kp ξ₁ ζ₁ β (-t) = -ellR1 k kp ξ₁ ζ₁ β t := by
  unfold ellR1; rw [epsR_neg, neg_sq]; ring

section norms

variable (S : SoftData k b kp ξ₁ ζ₁ β) (hK : 1000 * kp ≤ k)
include S hK

theorem SoftData.kappa_le : kp / k ≤ 1 / 1000 := by
  rw [div_le_div_iff₀ S.kd.hk (by norm_num)]; linarith

theorem SoftData.eps_abs (t : ℝ) :
    |epsR k kp ξ₁ ζ₁ β t| ≤ 2.41 * (kp / k) ∧ |epsR k kp ξ₁ ζ₁ β t| ≤ 0.00241 := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hκ := S.kappa_le hK
  have key : |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ 2.41 / k := by
    rcases le_total (t ^ 2) (81 / 4) with h | h
    · refine (S.near (by nlinarith [sq_nonneg t]) h).1.trans ?_
      exact div_le_div_of_nonneg_right (by norm_num) hk.le
    · refine (S.tail_T (by linarith) h).trans ?_
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t ^ 2 := ⟨_, rfl⟩
      rw [← hs] at h ⊢
      have hs0 : 0 < s := by linarith
      rw [div_le_div_iff₀ (by positivity) hk]
      have hd : 0 ≤ s - 81 / 4 := by linarith
      have : (7.7 * s + 50.8) * (s + 76.5) ≤ 2.41 * s ^ 3 := by
        nlinarith [mul_nonneg hd hd, mul_nonneg (mul_nonneg hd hd) hd]
      nlinarith
  have h1 : |epsR k kp ξ₁ ζ₁ β t| ≤ 2.41 * (kp / k) := by
    unfold epsR
    rw [abs_mul, abs_neg, abs_of_pos hkp]
    calc kp * |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ kp * (2.41 / k) := mul_le_mul_of_nonneg_left key hkp.le
      _ = 2.41 * (kp / k) := by ring
  exact ⟨h1, by linarith⟩

theorem SoftData.one_add_eps_pos (t : ℝ) : 0 < 1 + epsR k kp ξ₁ ζ₁ β t :=
  (abs_log_one_add_le (S.eps_abs hK t).2).2.1

theorem SoftData.epsR_continuous : Continuous (epsR k kp ξ₁ ζ₁ β) := by
  have hT : Continuous fun t : ℝ => Tk k ξ₁ ζ₁ β (t ^ 2) :=
    (Tf0_continuous S.kd.Phi0_pos).comp (continuous_pow 2)
  exact continuous_const.mul hT

theorem SoftData.ellR_continuous : Continuous (ellR k kp ξ₁ ζ₁ β) :=
  (continuous_const.add (S.epsR_continuous hK)).log fun t => (S.one_add_eps_pos hK t).ne'

theorem SoftData.ellR1_continuous : Continuous (ellR1 k kp ξ₁ ζ₁ β) := by
  have hT : Continuous fun t : ℝ => Tk1 k ξ₁ ζ₁ β (t ^ 2) :=
    (slopeInt_continuous' 1 (Dt2_continuous S.kd.Phi0_pos) _).comp (continuous_pow 2)
  have hnum : Continuous fun t : ℝ => -kp * (Tk1 k ξ₁ ζ₁ β (t ^ 2) * (2 * t)) :=
    continuous_const.mul (hT.mul (continuous_const.mul continuous_id))
  exact hnum.div (continuous_const.add (S.epsR_continuous hK))
    fun t => (S.one_add_eps_pos hK t).ne'

theorem SoftData.ellR_hasDerivAt (t : ℝ) :
    HasDerivAt (ellR k kp ξ₁ ζ₁ β) (ellR1 k kp ξ₁ ζ₁ β t) t := by
  have hT : HasDerivAt (Tk k ξ₁ ζ₁ β) (Tk1 k ξ₁ ζ₁ β (t ^ 2)) (t ^ 2) :=
    Tf0_hasDerivAt S.kd.Phi0_pos (t ^ 2)
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h2 := HasDerivAt.comp (h₂ := Tk k ξ₁ ζ₁ β) (h := fun t : ℝ => t ^ 2) t hT h1
  have h3 : HasDerivAt (fun t : ℝ => 1 + epsR k kp ξ₁ ζ₁ β t)
      (-kp * (Tk1 k ξ₁ ζ₁ β (t ^ 2) * (2 * t))) t := (h2.const_mul (-kp)).const_add 1
  exact h3.log (S.one_add_eps_pos hK t).ne'

/-- Near zone. -/
theorem SoftData.near_ell {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 9 / 2) :
    |ellR k kp ξ₁ ζ₁ β t| ≤ 1.0025 * (kp / k) * 1.185 ∧
      |ellR1 k kp ξ₁ ζ₁ β t| ≤ 1.0025 * (kp / k) * (0.3824 * t) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hs1 : -(1 / 4) ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have hs2 : t ^ 2 ≤ 81 / 4 := by nlinarith
  obtain ⟨n1, n2⟩ := S.near hs1 hs2
  obtain ⟨l1, l2, l3⟩ := abs_log_one_add_le (S.eps_abs hK t).2
  have he : |epsR k kp ξ₁ ζ₁ β t| ≤ kp / k * 1.185 := by
    unfold epsR
    rw [abs_mul, abs_neg, abs_of_pos hkp]
    calc kp * |Tk k ξ₁ ζ₁ β (t ^ 2)| ≤ kp * (1.185 / k) := mul_le_mul_of_nonneg_left n1 hkp.le
      _ = kp / k * 1.185 := by ring
  constructor
  · unfold ellR
    calc |Real.log (1 + epsR k kp ξ₁ ζ₁ β t)| ≤ 1.0025 * |epsR k kp ξ₁ ζ₁ β t| := l1
      _ ≤ 1.0025 * (kp / k * 1.185) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = 1.0025 * (kp / k) * 1.185 := by ring
  · unfold ellR1
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hkp, abs_mul, abs_of_pos l2,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t), div_eq_mul_one_div]
    have a1 : kp * (|Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t)) ≤ kp * (0.1912 / k * (2 * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n2 (by linarith)) hkp.le
    have a2 := mul_le_mul a1 l3 (by positivity) (by positivity)
    refine a2.trans (le_of_eq ?_)
    ring

/-- Tail. -/
theorem SoftData.tail_ell {t : ℝ} (ht : 9 / 2 ≤ t) :
    |ellR k kp ξ₁ ζ₁ β t|
        ≤ 1.0025 * (kp / k) * (7.7 / t ^ 2 + 639.85 / t ^ 4 + 3886.2 / t ^ 6) ∧
      |ellR1 k kp ξ₁ ζ₁ β t| ≤ 1.0025 * (kp / k) * (60.826 / t ^ 3 + 342 / t ^ 4
        + 7212.589 / t ^ 5 + 26163 / t ^ 6 + 211338.9 / t ^ 7 + 1189177.2 / t ^ 9) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have ht0 : 0 < t := by linarith
  have hs : (81 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
  have n1 := S.tail_T (by linarith) hs
  have n2 := S.tail_T1 (by linarith) ht
  obtain ⟨l1, l2, l3⟩ := abs_log_one_add_le (S.eps_abs hK t).2
  have he : |epsR k kp ξ₁ ζ₁ β t|
      ≤ kp / k * (7.7 / t ^ 2 + 639.85 / t ^ 4 + 3886.2 / t ^ 6) := by
    unfold epsR
    rw [abs_mul, abs_neg, abs_of_pos hkp]
    calc kp * |Tk k ξ₁ ζ₁ β (t ^ 2)|
        ≤ kp * ((7.7 * t ^ 2 + 50.8) * (t ^ 2 + 76.5) / (k * (t ^ 2) ^ 3)) :=
          mul_le_mul_of_nonneg_left n1 hkp.le
      _ = kp / k * (7.7 / t ^ 2 + 639.85 / t ^ 4 + 3886.2 / t ^ 6) := by
          field_simp; ring
  constructor
  · unfold ellR
    calc |Real.log (1 + epsR k kp ξ₁ ζ₁ β t)| ≤ 1.0025 * |epsR k kp ξ₁ ζ₁ β t| := l1
      _ ≤ 1.0025 * (kp / k * (7.7 / t ^ 2 + 639.85 / t ^ 4 + 3886.2 / t ^ 6)) :=
          mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by ring
  · unfold ellR1
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hkp, abs_mul, abs_of_pos l2,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t), div_eq_mul_one_div]
    have a1 : kp * (|Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t))
        ≤ kp * (((15.013 + 171 / t) + 2 * (7.7 * t ^ 2 + 50.8) * (t ^ 2 + 76.5) / t ^ 4)
          * (t ^ 2 + 76.5) / (k * t ^ 6) * (2 * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right n2 (by linarith)) hkp.le
    have a2 := mul_le_mul a1 l3 (by positivity) (by positivity)
    refine a2.trans (le_of_eq ?_)
    field_simp
    ring

/-- `∫ |ℓ| ≤ 19.62 w`. -/
theorem SoftData.norm_A1 :
    Integrable (fun t => |ellR k kp ξ₁ ζ₁ β t|) ∧
      ∫ t, |ellR k kp ξ₁ ζ₁ β t| ≤ 1.0025 * (kp / k) * 19.62 := by
  have h := int_even_scaled (f := fun t => |ellR k kp ξ₁ ζ₁ β t|) (S.ellR_continuous hK).abs
    (fun t => by beta_reduce; rw [ellR_neg]) (fun t => abs_nonneg _)
    (T := 9 / 2) (M := 1.185) (w := 1.0025 * (kp / k)) (by norm_num)
    ![7.7, 0, 639.85, 0, 3886.2]
    (fun t h0 ht => (S.near_ell hK h0 ht).1)
    (fun t ht => by
      have e : ∑ j : Fin 5, (![7.7, 0, 639.85, 0, 3886.2] : Fin 5 → ℝ) j / t ^ ((j : ℕ) + 2)
          = 7.7 / t ^ 2 + 639.85 / t ^ 4 + 3886.2 / t ^ 6 := by
        simp [Fin.sum_univ_succ]; ring
      rw [e]
      exact (S.tail_ell hK ht).1)
  refine ⟨h.1, h.2.trans ?_⟩
  have hw : 0 ≤ 1.0025 * (kp / k) := by
    have := S.kd.hk; have := S.kd.hkp; positivity
  refine mul_le_mul_of_nonneg_left ?_ hw
  simp [Fin.sum_univ_succ]
  norm_num

set_option maxHeartbeats 4000000 in
/-- `∫ ℓ'² ≤ 213.5 w²`. -/
theorem SoftData.norm_A2 :
    Integrable (fun t => ellR1 k kp ξ₁ ζ₁ β t ^ 2) ∧
      ∫ t, ellR1 k kp ξ₁ ζ₁ β t ^ 2 ≤ (1.0025 * (kp / k)) ^ 2 * 213.5 := by
  have h := int_sq_even_scaled (h := ellR1 k kp ξ₁ ζ₁ β) (S.ellR1_continuous hK)
    (fun t => by rw [ellR1_neg, abs_neg])
    (T := 9 / 2) (w := 1.0025 * (kp / k)) (by norm_num)
    ![0, 0.3824] ![0, 0, 60.826, 342, 7212.589, 26163, 211338.9, 0, 1189177.2]
    (fun t h0 ht => by
      have e : ∑ i : Fin 2, (![0, 0.3824] : Fin 2 → ℝ) i * t ^ (i : ℕ) = 0.3824 * t := by
        simp [Fin.sum_univ_succ]
      rw [e]
      exact (S.near_ell hK h0 ht).2)
    (fun t ht => by
      have e : ∑ j : Fin 9, (![0, 0, 60.826, 342, 7212.589, 26163, 211338.9, 0, 1189177.2] :
          Fin 9 → ℝ) j / t ^ ((j : ℕ) + 1)
          = 60.826 / t ^ 3 + 342 / t ^ 4 + 7212.589 / t ^ 5 + 26163 / t ^ 6 + 211338.9 / t ^ 7
            + 1189177.2 / t ^ 9 := by
        simp [Fin.sum_univ_succ]; ring
      rw [e]
      exact (S.tail_ell hK ht).2)
  refine ⟨h.1, h.2.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp [Fin.sum_univ_succ]
  norm_num

set_option maxHeartbeats 4000000 in
/-- `∫ (t ℓ)² ≤ 328 w²`. -/
theorem SoftData.norm_B1 :
    Integrable (fun t => (t * ellR k kp ξ₁ ζ₁ β t) ^ 2) ∧
      ∫ t, (t * ellR k kp ξ₁ ζ₁ β t) ^ 2 ≤ (1.0025 * (kp / k)) ^ 2 * 328 := by
  have hw : 0 ≤ 1.0025 * (kp / k) := by
    have := S.kd.hk; have := S.kd.hkp; positivity
  have h := int_sq_even_scaled (h := fun t => t * ellR k kp ξ₁ ζ₁ β t)
    (continuous_id.mul (S.ellR_continuous hK))
    (fun t => by beta_reduce; rw [ellR_neg, neg_mul, abs_neg])
    (T := 9 / 2) (w := 1.0025 * (kp / k)) (by norm_num)
    ![0, 1.185] ![7.7, 0, 639.85, 0, 3886.2]
    (fun t h0 ht => by
      have e : ∑ i : Fin 2, (![0, 1.185] : Fin 2 → ℝ) i * t ^ (i : ℕ) = 1.185 * t := by
        simp [Fin.sum_univ_succ]
      rw [e]
      beta_reduce
      rw [abs_mul, abs_of_nonneg h0]
      have := mul_le_mul_of_nonneg_left (S.near_ell hK h0 ht).1 h0
      linarith)
    (fun t ht => by
      have ht0 : 0 < t := by linarith
      have e : ∑ j : Fin 5, (![7.7, 0, 639.85, 0, 3886.2] : Fin 5 → ℝ) j / t ^ ((j : ℕ) + 1)
          = t * (7.7 / t ^ 2 + 639.85 / t ^ 4 + 3886.2 / t ^ 6) := by
        simp [Fin.sum_univ_succ]; field_simp; ring
      rw [e]
      beta_reduce
      rw [abs_mul, abs_of_pos ht0]
      have := mul_le_mul_of_nonneg_left (S.tail_ell hK ht).1 ht0.le
      linarith)
  refine ⟨h.1, h.2.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp [Fin.sum_univ_succ]
  norm_num

set_option maxHeartbeats 4000000 in
/-- `∫ (ℓ + t ℓ')² ≤ 5706 w²`. -/
theorem SoftData.norm_B2 :
    Integrable (fun t => (ellR k kp ξ₁ ζ₁ β t + t * ellR1 k kp ξ₁ ζ₁ β t) ^ 2) ∧
      ∫ t, (ellR k kp ξ₁ ζ₁ β t + t * ellR1 k kp ξ₁ ζ₁ β t) ^ 2
        ≤ (1.0025 * (kp / k)) ^ 2 * 5706 := by
  have h := int_sq_even_scaled (h := fun t => ellR k kp ξ₁ ζ₁ β t + t * ellR1 k kp ξ₁ ζ₁ β t)
    ((S.ellR_continuous hK).add (continuous_id.mul (S.ellR1_continuous hK)))
    (fun t => by beta_reduce; rw [ellR_neg, ellR1_neg, neg_mul_neg])
    (T := 9 / 2) (w := 1.0025 * (kp / k)) (by norm_num)
    ![1.185, 0, 0.3824] ![0, 68.526, 342, 7852.439, 26163, 215225.1, 0, 1189177.2]
    (fun t h0 ht => by
      have e : ∑ i : Fin 3, (![1.185, 0, 0.3824] : Fin 3 → ℝ) i * t ^ (i : ℕ)
          = 1.185 + t * (0.3824 * t) := by
        simp [Fin.sum_univ_succ]; ring
      rw [e]
      beta_reduce
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h0]
      have h1 := (S.near_ell hK h0 ht).1
      have h2 := mul_le_mul_of_nonneg_left (S.near_ell hK h0 ht).2 h0
      linarith)
    (fun t ht => by
      have ht0 : 0 < t := by linarith
      have e : ∑ j : Fin 8, (![0, 68.526, 342, 7852.439, 26163, 215225.1, 0, 1189177.2] :
          Fin 8 → ℝ) j / t ^ ((j : ℕ) + 1)
          = (7.7 / t ^ 2 + 639.85 / t ^ 4 + 3886.2 / t ^ 6)
            + t * (60.826 / t ^ 3 + 342 / t ^ 4 + 7212.589 / t ^ 5 + 26163 / t ^ 6
              + 211338.9 / t ^ 7 + 1189177.2 / t ^ 9) := by
        simp [Fin.sum_univ_succ]; field_simp; ring
      rw [e]
      beta_reduce
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos ht0]
      have h1 := (S.tail_ell hK ht).1
      have h2 := mul_le_mul_of_nonneg_left (S.tail_ell hK ht).2 ht0.le
      linarith)
  refine ⟨h.1, h.2.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp [Fin.sum_univ_succ]
  norm_num

end norms

end LatticeFracture

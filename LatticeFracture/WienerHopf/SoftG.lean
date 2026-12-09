/-
# The kernel function `G(s) = 2k(1 - cos √s)/s` as a smooth function of `s`

`Gf0 k s = 4k (cq 1 (s/4))²` equals `2k(1 - cos t)/t²` at `s = t²` and `2k(cosh β - 1)/β²` at
`s = -β²`.  Its derivatives `Gf1 … Gf4` are explicit in the family `cq n`, so the Sonin
bounds give sharp bounds for them, and the signs of `cq 1, cq 2, cq 3` below `π²` give
monotonicity and convexity of `G` below `4π²`.
-/
import LatticeFracture.WienerHopf.CosSqrt
import LatticeFracture.WienerHopf.SlopeInt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LatticeFracture

open Set Real

/-! ### Elementary tools -/

theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {L : ℝ} (hd : ∀ y, HasDerivAt f (f' y) y)
    (h0 : 0 ≤ f 0) (hp : ∀ y, 0 < y → y < L → 0 ≤ f' y) {x : ℝ} (hx0 : 0 ≤ x) (hxL : x ≤ L) :
    0 ≤ f x := by
  have hm : MonotoneOn f (Icc 0 L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
      (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt).continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hd y).deriv]; exact hp y hy.1 hy.2
  have := hm (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hx0.trans hxL⟩) ⟨hx0, hxL⟩ hx0
  linarith

theorem sin_ge_cubic {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => sin y - y + y ^ 3 / 6)
      (cos y - 1 + 3 * y ^ 2 / 6) y := fun y => by
    have h1 := ((hasDerivAt_sin y).sub (hasDerivAt_id' y)).add ((hasDerivAt_pow 3 y).div_const 6)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := x) hd (by simp) (fun y _ _ => by
    have := one_sub_sq_div_two_le_cos (x := y); linarith) hx le_rfl
  linarith

theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
      (-(2 * y / 2) + 4 * y ^ 3 / 24 + sin y) y := fun y => by
    have h1 := (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := x) hd (by simp) (fun y hy _ => by
    have := sin_ge_cubic hy.le; linarith) hx le_rfl
  linarith

theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - sin y)
      (1 - 3 * y ^ 2 / 6 + 5 * y ^ 4 / 120 - cos y) y := fun y => by
    have h1 := (((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := x) hd (by simp) (fun y hy _ => by
    have := cos_le_quartic hy.le; linarith) hx le_rfl
  linarith

/-- `M(θ) = sin θ - θ cos θ ≥ 0` on `[0, π]`. -/
theorem sin_sub_mul_cos_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 0 ≤ sin θ - θ * cos θ := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => sin y - y * cos y) (y * sin y) y := fun y => by
    have h1 := (hasDerivAt_sin y).sub ((hasDerivAt_id' y).mul (hasDerivAt_cos y))
    exact h1.congr_deriv (by ring)
  exact nonneg_of_deriv_nonneg (L := π) hd (by simp) (fun y hy hy' =>
    mul_nonneg hy.le (sin_nonneg_of_nonneg_of_le_pi hy.le hy'.le)) h0 hπ

/-- `N(θ) = 3(sin θ - θ cos θ) - θ² sin θ ≥ 0` on `[0, π]`. -/
theorem three_sin_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    0 ≤ 3 * (sin θ - θ * cos θ) - θ ^ 2 * sin θ := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 3 * (sin y - y * cos y) - y ^ 2 * sin y)
      (y * (sin y - y * cos y)) y := fun y => by
    have h1 := (((hasDerivAt_sin y).sub ((hasDerivAt_id' y).mul (hasDerivAt_cos y))).const_mul 3).sub
      ((hasDerivAt_pow 2 y).mul (hasDerivAt_sin y))
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  exact nonneg_of_deriv_nonneg (L := π) hd (by simp) (fun y hy hy' =>
    mul_nonneg hy.le (sin_sub_mul_cos_nonneg hy.le hy'.le)) h0 hπ

/-! ### Closed forms of `cq 1, cq 2, cq 3` -/

theorem cq_one_sq (θ : ℝ) : cq 1 (θ ^ 2) * (2 * θ) = -sin θ := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * θ) θ := by simpa using hasDerivAt_pow 2 θ
  have ha : HasDerivAt (fun y : ℝ => cq 0 (y ^ 2)) (cq 1 (θ ^ 2) * (2 * θ)) θ :=
    HasDerivAt.comp (h₂ := cq 0) (h := fun y : ℝ => y ^ 2) θ (cq_hasDerivAt 0 _) hsq
  have e : (fun y : ℝ => cq 0 (y ^ 2)) = cos := funext cq_zero_sq
  rw [e] at ha
  exact ha.unique (hasDerivAt_cos θ)

theorem cq_one_neg_sq (u : ℝ) : cq 1 (-u ^ 2) * (2 * u) = -sinh u := by
  have hsq : HasDerivAt (fun y : ℝ => -y ^ 2) (-(2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).fun_neg
  have ha : HasDerivAt (fun y : ℝ => cq 0 (-y ^ 2)) (cq 1 (-u ^ 2) * (-(2 * u))) u :=
    HasDerivAt.comp (h₂ := cq 0) (h := fun y : ℝ => -y ^ 2) u (cq_hasDerivAt 0 _) hsq
  have e : (fun y : ℝ => cq 0 (-y ^ 2)) = cosh := funext cq_zero_neg_sq
  rw [e] at ha
  have := ha.unique (hasDerivAt_cosh u)
  linarith

theorem cq_two_sq (θ : ℝ) : 4 * θ ^ 3 * cq 2 (θ ^ 2) = sin θ - θ * cos θ := by
  have h := cq_ode 0 (θ ^ 2)
  have h1 := cq_one_sq θ
  have h0 := cq_zero_sq θ
  simp only [Nat.cast_zero, mul_zero, zero_add] at h
  linear_combination θ * h - h1 - θ * h0

theorem cq_three_sq (θ : ℝ) :
    8 * θ ^ 5 * cq 3 (θ ^ 2) = -(3 * (sin θ - θ * cos θ) - θ ^ 2 * sin θ) := by
  have h := cq_ode 1 (θ ^ 2)
  have h1 := cq_one_sq θ
  have h2 := cq_two_sq θ
  simp only [Nat.cast_one, mul_one] at h
  linear_combination 2 * θ ^ 3 * h - 3 * h2 - θ ^ 2 * h1

theorem exists_sq_of_nonneg {v : ℝ} (h0 : 0 ≤ v) (hv : v ≤ π ^ 2) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ π ∧ θ ^ 2 = v := by
  refine ⟨Real.sqrt v, Real.sqrt_nonneg v, ?_, Real.sq_sqrt h0⟩
  rw [show π = Real.sqrt (π ^ 2) from (Real.sqrt_sq pi_pos.le).symm]
  exact Real.sqrt_le_sqrt hv

theorem cq_one_nonpos {v : ℝ} (hv : v ≤ π ^ 2) : cq 1 v ≤ 0 := by
  rcases le_total v 0 with h | h
  · have := cq_neg_sign 1 h
    linarith
  · obtain ⟨θ, h0, hπ, rfl⟩ := exists_sq_of_nonneg h hv
    rcases eq_or_lt_of_le h0 with h0' | h0'
    · rw [← h0']; norm_num [cq_one_zero]
    · have h1 := cq_one_sq θ
      have h2 := sin_nonneg_of_nonneg_of_le_pi h0 hπ
      by_contra hcon
      push Not at hcon
      nlinarith

theorem cq_two_nonneg {v : ℝ} (hv : v ≤ π ^ 2) : 0 ≤ cq 2 v := by
  rcases le_total v 0 with h | h
  · have := cq_neg_sign 2 h
    have e : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [e, one_mul] at this; exact this.le
  · obtain ⟨θ, h0, hπ, rfl⟩ := exists_sq_of_nonneg h hv
    rcases eq_or_lt_of_le h0 with h0' | h0'
    · rw [← h0']; norm_num [cq_two_zero]
    · have h1 := cq_two_sq θ
      have h2 := sin_sub_mul_cos_nonneg h0 hπ
      have h3 : 0 < 4 * θ ^ 3 := by positivity
      by_contra hcon
      push Not at hcon
      nlinarith

theorem cq_three_nonpos {v : ℝ} (hv : v ≤ π ^ 2) : cq 3 v ≤ 0 := by
  rcases le_total v 0 with h | h
  · have := cq_neg_sign 3 h
    have e : (-1 : ℝ) ^ 3 = -1 := by norm_num
    rw [e] at this; linarith
  · obtain ⟨θ, h0, hπ, rfl⟩ := exists_sq_of_nonneg h hv
    rcases eq_or_lt_of_le h0 with h0' | h0'
    · rw [← h0']; norm_num [cq_three_zero]
    · have h1 := cq_three_sq θ
      have h2 := three_sin_nonneg h0 hπ
      have h3 : 0 < 8 * θ ^ 5 := by positivity
      by_contra hcon
      push Not at hcon
      nlinarith

/-- `cq 2` is antitone below `π²`. -/
theorem cq_two_antitone {v w : ℝ} (hvw : v ≤ w) (hw : w ≤ π ^ 2) : cq 2 w ≤ cq 2 v := by
  have hm : AntitoneOn (cq 2) (Iic (π ^ 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic _) (cq_continuous 2).continuousOn
      (fun y _ => (cq_hasDerivAt 2 y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Iic] at hy
    rw [(cq_hasDerivAt 2 y).deriv]; exact cq_three_nonpos hy.le
  exact hm (mem_Iic.mpr (hvw.trans hw)) (mem_Iic.mpr hw) hvw

/-- `cq 1` is monotone below `π²`. -/
theorem cq_one_monotone {v w : ℝ} (hvw : v ≤ w) (hw : w ≤ π ^ 2) : cq 1 v ≤ cq 1 w := by
  have hm : MonotoneOn (cq 1) (Iic (π ^ 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic _) (cq_continuous 1).continuousOn
      (fun y _ => (cq_hasDerivAt 1 y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Iic] at hy
    rw [(cq_hasDerivAt 1 y).deriv]; exact cq_two_nonneg hy.le
  exact hm (mem_Iic.mpr (hvw.trans hw)) (mem_Iic.mpr hw) hvw

/-! ### Values at `v₁ = (9/4)²` -/

theorem sin_nine_fourths : (0.7733 : ℝ) ≤ sin (9 / 4) ∧ sin (9 / 4) ≤ 0.7783 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have e : sin (9 / 4) = sin (π - 9 / 4) := (sin_pi_sub _).symm
  rw [e]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = π - 9 / 4 := ⟨_, rfl⟩
  rw [← hx]
  have hx1 : (0.8915 : ℝ) ≤ x := by rw [hx]; linarith
  have hx2 : x ≤ 0.8916 := by rw [hx]; linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have l1 := sin_ge_cubic hx0
  have l2 := sin_le_quintic hx0
  have c3 : x ^ 3 ≤ 0.8916 ^ 3 := pow_le_pow_left₀ hx0 hx2 3
  have c5 : x ^ 5 ≤ 0.8916 ^ 5 := pow_le_pow_left₀ hx0 hx2 5
  have d3 : (0.8915 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx1 3
  constructor
  · -- x - x³/6 is increasing here; use x ≥ 0.8915 and x³ ≤ 0.8916³
    have : (0.7733 : ℝ) ≤ 0.8915 - 0.8916 ^ 3 / 6 := by norm_num
    linarith
  · have : (0.8916 : ℝ) - 0.8915 ^ 3 / 6 + 0.8916 ^ 5 / 120 ≤ 0.7783 := by norm_num
    linarith

theorem cos_nine_fourths : cos (9 / 4) ≤ -0.6025 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have e : cos (9 / 4) = -cos (π - 9 / 4) := by rw [cos_pi_sub]; ring
  rw [e]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = π - 9 / 4 := ⟨_, rfl⟩
  rw [← hx]
  have hx1 : (0.8915 : ℝ) ≤ x := by rw [hx]; linarith
  have hx2 : x ≤ 0.8916 := by rw [hx]; linarith
  have l1 := one_sub_sq_div_two_le_cos (x := x)
  have c2 : x ^ 2 ≤ 0.8916 ^ 2 := pow_le_pow_left₀ (by linarith) hx2 2
  have : (0.6025 : ℝ) ≤ 1 - 0.8916 ^ 2 / 2 := by norm_num
  linarith

/-- `cq 2` at `v₁ = 81/16`. -/
theorem cq_two_v1 : (0.0467 : ℝ) ≤ cq 2 (81 / 16) := by
  have h := cq_two_sq (9 / 4)
  have hs := sin_nine_fourths.1
  have hc := cos_nine_fourths
  rw [show ((9 : ℝ) / 4) ^ 2 = 81 / 16 by norm_num] at h
  nlinarith

/-- `-2 cq 1` at `v₁ = 81/16` (this is `sinc (9/4)`). -/
theorem cq_one_v1 : (0.3436 : ℝ) ≤ -2 * cq 1 (81 / 16) ∧ -2 * cq 1 (81 / 16) ≤ 0.346 := by
  have h := cq_one_sq (9 / 4)
  have hs := sin_nine_fourths
  rw [show ((9 : ℝ) / 4) ^ 2 = 81 / 16 by norm_num] at h
  constructor <;> nlinarith [hs.1, hs.2]

theorem v1_le_pi_sq : (81 / 16 : ℝ) ≤ π ^ 2 := by
  have := pi_gt_three
  nlinarith

/-! ### Uniform bounds for `cq n` on `v ≥ -1/16` -/

theorem cq_abs_le_exp {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : -(1 / 16) ≤ v) :
    |cq n v| ≤ |cq n 0| * exp (1 / 96) := by
  have hE : (1 : ℝ) ≤ exp (1 / 96) := one_le_exp (by norm_num)
  rcases le_total 0 v with h | h
  · calc |cq n v| ≤ |cq n 0| := cq_abs_le n h
      _ = |cq n 0| * 1 := (mul_one _).symm
      _ ≤ |cq n 0| * exp (1 / 96) := mul_le_mul_of_nonneg_left hE (abs_nonneg _)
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

theorem exp_sq_le : exp (1 / 96) * exp (1 / 96) ≤ (48 / 47 : ℝ) := by
  rw [← exp_add]
  have h := add_one_le_exp (-(1 / 48 : ℝ))
  have e : exp (1 / 96 + 1 / 96 : ℝ) = (exp (-(1 / 48 : ℝ)))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [e]
  rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
  linarith

/-- Product bound used for the derivatives of `G`. -/
theorem cq_mul_abs_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {v : ℝ} (hv : -(1 / 16) ≤ v) :
    |cq m v * cq n v| ≤ 48 / 47 * (|cq m 0| * |cq n 0|) := by
  rw [abs_mul]
  have h1 := cq_abs_le_exp hm hv
  have h2 := cq_abs_le_exp hn hv
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h4 := exp_sq_le
  have h5 : 0 ≤ |cq m 0| * |cq n 0| := by positivity
  calc |cq m v| * |cq n v| ≤ |cq m 0| * exp (1 / 96) * (|cq n 0| * exp (1 / 96)) := h3
    _ = exp (1 / 96) * exp (1 / 96) * (|cq m 0| * |cq n 0|) := by ring
    _ ≤ 48 / 47 * (|cq m 0| * |cq n 0|) := mul_le_mul_of_nonneg_right h4 h5

/-! ### The function `G` and its derivatives -/

/-- `G(s) = 2k(1 - cos √s)/s`. -/
noncomputable def Gf0 (k s : ℝ) : ℝ := 4 * k * (cq 1 (s / 4) * cq 1 (s / 4))
/-- First derivative of `G`. -/
noncomputable def Gf1 (k s : ℝ) : ℝ := 2 * k * (cq 1 (s / 4) * cq 2 (s / 4))
/-- Second derivative of `G`. -/
noncomputable def Gf2 (k s : ℝ) : ℝ :=
  k / 2 * (cq 2 (s / 4) * cq 2 (s / 4) + cq 1 (s / 4) * cq 3 (s / 4))
/-- Third derivative of `G`. -/
noncomputable def Gf3 (k s : ℝ) : ℝ :=
  k / 8 * (3 * (cq 2 (s / 4) * cq 3 (s / 4)) + cq 1 (s / 4) * cq 4 (s / 4))
/-- Fourth derivative of `G`. -/
noncomputable def Gf4 (k s : ℝ) : ℝ :=
  k / 32 * (3 * (cq 3 (s / 4) * cq 3 (s / 4)) + 4 * (cq 2 (s / 4) * cq 4 (s / 4))
    + cq 1 (s / 4) * cq 5 (s / 4))

theorem cqs_hasDerivAt (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => cq n (s / 4)) (cq (n + 1) (s / 4) / 4) s := by
  have h1 : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) s := (hasDerivAt_id' s).div_const 4
  have h2 := HasDerivAt.comp (h₂ := cq n) (h := fun s : ℝ => s / 4) s (cq_hasDerivAt n _) h1
  exact h2.congr_deriv (by ring)

theorem cqs_mul_hasDerivAt (m n : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => cq m (s / 4) * cq n (s / 4))
      ((cq (m + 1) (s / 4) * cq n (s / 4) + cq m (s / 4) * cq (n + 1) (s / 4)) / 4) s := by
  have h := (cqs_hasDerivAt m s).mul (cqs_hasDerivAt n s)
  exact h.congr_deriv (by ring)

theorem Gf0_hasDerivAt (k s : ℝ) : HasDerivAt (Gf0 k) (Gf1 k s) s := by
  have h := (cqs_mul_hasDerivAt 1 1 s).const_mul (4 * k)
  have e : Gf0 k = fun s : ℝ => 4 * k * (cq 1 (s / 4) * cq 1 (s / 4)) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold Gf1; ring

theorem Gf1_hasDerivAt (k s : ℝ) : HasDerivAt (Gf1 k) (Gf2 k s) s := by
  have h := (cqs_mul_hasDerivAt 1 2 s).const_mul (2 * k)
  have e : Gf1 k = fun s : ℝ => 2 * k * (cq 1 (s / 4) * cq 2 (s / 4)) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold Gf2; ring

theorem Gf2_hasDerivAt (k s : ℝ) : HasDerivAt (Gf2 k) (Gf3 k s) s := by
  have h := ((cqs_mul_hasDerivAt 2 2 s).add (cqs_mul_hasDerivAt 1 3 s)).const_mul (k / 2)
  have e : Gf2 k = fun s : ℝ =>
      k / 2 * (cq 2 (s / 4) * cq 2 (s / 4) + cq 1 (s / 4) * cq 3 (s / 4)) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold Gf3; ring

theorem Gf3_hasDerivAt (k s : ℝ) : HasDerivAt (Gf3 k) (Gf4 k s) s := by
  have h := (((cqs_mul_hasDerivAt 2 3 s).const_mul 3).add (cqs_mul_hasDerivAt 1 4 s)).const_mul
    (k / 8)
  have e : Gf3 k = fun s : ℝ =>
      k / 8 * (3 * (cq 2 (s / 4) * cq 3 (s / 4)) + cq 1 (s / 4) * cq 4 (s / 4)) := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold Gf4; ring

theorem cqs_continuous (n : ℕ) : Continuous fun s : ℝ => cq n (s / 4) :=
  (cq_continuous n).comp (continuous_id.div_const 4)

theorem Gf0_continuous (k : ℝ) : Continuous (Gf0 k) :=
  continuous_iff_continuousAt.mpr fun s => (Gf0_hasDerivAt k s).continuousAt

theorem Gf1_continuous (k : ℝ) : Continuous (Gf1 k) :=
  continuous_iff_continuousAt.mpr fun s => (Gf1_hasDerivAt k s).continuousAt

theorem Gf2_continuous (k : ℝ) : Continuous (Gf2 k) :=
  continuous_iff_continuousAt.mpr fun s => (Gf2_hasDerivAt k s).continuousAt

theorem Gf3_continuous (k : ℝ) : Continuous (Gf3 k) :=
  continuous_iff_continuousAt.mpr fun s => (Gf3_hasDerivAt k s).continuousAt

theorem Gf4_continuous (k : ℝ) : Continuous (Gf4 k) := by
  have h1 := cqs_continuous 1
  have h2 := cqs_continuous 2
  have h3 := cqs_continuous 3
  have h4 := cqs_continuous 4
  have h5 := cqs_continuous 5
  unfold Gf4
  fun_prop

/-! ### Bounds for the derivatives of `G` on `s ≥ -1/4` -/

section bounds

variable {k s : ℝ}

theorem Gf2_abs_le (hk : 0 ≤ k) (hs : -(1 / 4) ≤ s) : |Gf2 k s| ≤ 48 / 47 * k / 180 := by
  have hv : -(1 / 16 : ℝ) ≤ s / 4 := by linarith
  have h1 := cq_mul_abs_le (m := 2) (n := 2) (by norm_num) (by norm_num) hv
  have h2 := cq_mul_abs_le (m := 1) (n := 3) (by norm_num) (by norm_num) hv
  rw [cq_two_zero] at h1
  rw [cq_one_zero, cq_three_zero] at h2
  have e1 : (48 / 47 : ℝ) * (|(1 / 12 : ℝ)| * |(1 / 12 : ℝ)|) = 1 / 141 := by norm_num
  have e2 : (48 / 47 : ℝ) * (|(-(1 / 2) : ℝ)| * |(-(1 / 120) : ℝ)|) = 1 / 235 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  unfold Gf2
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / 2)]
  have h3 := abs_add_le (cq 2 (s / 4) * cq 2 (s / 4)) (cq 1 (s / 4) * cq 3 (s / 4))
  have h4 : |cq 2 (s / 4) * cq 2 (s / 4) + cq 1 (s / 4) * cq 3 (s / 4)| ≤ 48 / 47 / 90 := by
    linarith
  calc k / 2 * |cq 2 (s / 4) * cq 2 (s / 4) + cq 1 (s / 4) * cq 3 (s / 4)|
      ≤ k / 2 * (48 / 47 / 90) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 48 / 47 * k / 180 := by ring

theorem Gf3_abs_le (hk : 0 ≤ k) (hs : -(1 / 4) ≤ s) : |Gf3 k s| ≤ 48 / 47 * k / 3360 := by
  have hv : -(1 / 16 : ℝ) ≤ s / 4 := by linarith
  have h1 := cq_mul_abs_le (m := 2) (n := 3) (by norm_num) (by norm_num) hv
  have h2 := cq_mul_abs_le (m := 1) (n := 4) (by norm_num) (by norm_num) hv
  rw [cq_two_zero, cq_three_zero] at h1
  rw [cq_one_zero, cq_four_zero] at h2
  have e1 : (48 / 47 : ℝ) * (|(1 / 12 : ℝ)| * |(-(1 / 120) : ℝ)|) = 1 / 1410 := by norm_num
  have e2 : (48 / 47 : ℝ) * (|(-(1 / 2) : ℝ)| * |(1 / 1680 : ℝ)|) = 1 / 3290 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  unfold Gf3
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / 8)]
  have h3 := abs_add_le (3 * (cq 2 (s / 4) * cq 3 (s / 4))) (cq 1 (s / 4) * cq 4 (s / 4))
  have h5 : |3 * (cq 2 (s / 4) * cq 3 (s / 4))| = 3 * |cq 2 (s / 4) * cq 3 (s / 4)| := by
    rw [abs_mul]; norm_num
  have h4 : |3 * (cq 2 (s / 4) * cq 3 (s / 4)) + cq 1 (s / 4) * cq 4 (s / 4)|
      ≤ 48 / 47 / 420 := by linarith
  calc k / 8 * |3 * (cq 2 (s / 4) * cq 3 (s / 4)) + cq 1 (s / 4) * cq 4 (s / 4)|
      ≤ k / 8 * (48 / 47 / 420) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 48 / 47 * k / 3360 := by ring

theorem Gf4_abs_le (hk : 0 ≤ k) (hs : -(1 / 4) ≤ s) : |Gf4 k s| ≤ 48 / 47 * k / 75600 := by
  have hv : -(1 / 16 : ℝ) ≤ s / 4 := by linarith
  have h1 := cq_mul_abs_le (m := 3) (n := 3) (by norm_num) (by norm_num) hv
  have h2 := cq_mul_abs_le (m := 2) (n := 4) (by norm_num) (by norm_num) hv
  have h6 := cq_mul_abs_le (m := 1) (n := 5) (by norm_num) (by norm_num) hv
  rw [cq_three_zero] at h1
  rw [cq_two_zero, cq_four_zero] at h2
  rw [cq_one_zero, cq_five_zero] at h6
  have e1 : (48 / 47 : ℝ) * (|(-(1 / 120) : ℝ)| * |(-(1 / 120) : ℝ)|) = 1 / 14100 := by norm_num
  have e2 : (48 / 47 : ℝ) * (|(1 / 12 : ℝ)| * |(1 / 1680 : ℝ)|) = 1 / 19740 := by norm_num
  have e6 : (48 / 47 : ℝ) * (|(-(1 / 2) : ℝ)| * |(-(1 / 30240) : ℝ)|) = 1 / 59220 := by norm_num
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
      + cq 1 (s / 4) * cq 5 (s / 4)| ≤ 48 / 47 * (2 / 4725) := by linarith
  calc k / 32 * |3 * (cq 3 (s / 4) * cq 3 (s / 4)) + 4 * (cq 2 (s / 4) * cq 4 (s / 4))
        + cq 1 (s / 4) * cq 5 (s / 4)|
      ≤ k / 32 * (48 / 47 * (2 / 4725)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 48 / 47 * k / 75600 := by ring

/-- `G` is convex below `4π²`. -/
theorem Gf2_nonneg (hk : 0 ≤ k) (hs : s ≤ 4 * π ^ 2) : 0 ≤ Gf2 k s := by
  have hv : s / 4 ≤ π ^ 2 := by linarith
  have h1 := cq_one_nonpos hv
  have h3 := cq_three_nonpos hv
  unfold Gf2
  have : 0 ≤ cq 1 (s / 4) * cq 3 (s / 4) := mul_nonneg_of_nonpos_of_nonpos h1 h3
  have h2 : 0 ≤ cq 2 (s / 4) * cq 2 (s / 4) := mul_self_nonneg _
  positivity

/-- `G` is decreasing below `4π²`. -/
theorem Gf1_nonpos (hk : 0 ≤ k) (hs : s ≤ 4 * π ^ 2) : Gf1 k s ≤ 0 := by
  have hv : s / 4 ≤ π ^ 2 := by linarith
  have h1 := cq_one_nonpos hv
  have h2 := cq_two_nonneg hv
  unfold Gf1
  have : cq 1 (s / 4) * cq 2 (s / 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2
  nlinarith

theorem Gf0_nonneg (hk : 0 ≤ k) : 0 ≤ Gf0 k s := by
  unfold Gf0
  have := mul_self_nonneg (cq 1 (s / 4))
  positivity

end bounds

/-! ### Values of `G` -/

theorem Gf0_sq (k t : ℝ) : t ^ 2 * Gf0 k (t ^ 2) = 2 * k * (1 - cos t) := by
  have h := cq_one_sq (t / 2)
  have e : (t / 2) ^ 2 = t ^ 2 / 4 := by ring
  rw [e] at h
  have h2 : cq 1 (t ^ 2 / 4) * t = -sin (t / 2) := by linarith
  have h3 : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
    have := cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    have h4 := sin_sq_add_cos_sq (t / 2)
    linarith
  unfold Gf0
  rw [h3]
  have : t ^ 2 * (4 * k * (cq 1 (t ^ 2 / 4) * cq 1 (t ^ 2 / 4)))
      = 4 * k * (cq 1 (t ^ 2 / 4) * t) ^ 2 := by ring
  rw [this, h2]; ring

theorem Gf0_neg_sq (k u : ℝ) : u ^ 2 * Gf0 k (-u ^ 2) = 2 * k * (cosh u - 1) := by
  have h := cq_one_neg_sq (u / 2)
  have e : -(u / 2) ^ 2 = -u ^ 2 / 4 := by ring
  rw [e] at h
  have h2 : cq 1 (-u ^ 2 / 4) * u = -sinh (u / 2) := by linarith
  have h3 : cosh u = 1 + 2 * sinh (u / 2) ^ 2 := by
    have := cosh_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at this
    have h4 := cosh_sq (u / 2)
    linarith
  unfold Gf0
  rw [h3]
  have : u ^ 2 * (4 * k * (cq 1 (-u ^ 2 / 4) * cq 1 (-u ^ 2 / 4)))
      = 4 * k * (cq 1 (-u ^ 2 / 4) * u) ^ 2 := by ring
  rw [this, h2]; ring

theorem Gf0_zero (k : ℝ) : Gf0 k 0 = k := by
  unfold Gf0; rw [zero_div, cq_one_zero]; ring

/-- `G ≥ k` on the negative axis. -/
theorem Gf0_ge_of_nonpos {k s : ℝ} (hk : 0 ≤ k) (hs : s ≤ 0) : k ≤ Gf0 k s := by
  have h := cq_neg_ge 1 (show s / 4 ≤ 0 by linarith)
  rw [cq_one_zero] at h
  unfold Gf0
  nlinarith

/-- On the tail `s ≥ 81/4` the function `G` is at most `0.12 k`. -/
theorem Gf0_le_tail {k s : ℝ} (hk : 0 ≤ k) (hs : 81 / 4 ≤ s) : Gf0 k s ≤ 0.12 * k := by
  rcases le_total s (4 * π ^ 2) with h | h
  · have hv : s / 4 ≤ π ^ 2 := by linarith
    have h1 := cq_one_monotone (show (81 / 16 : ℝ) ≤ s / 4 by linarith) hv
    have h2 := cq_one_nonpos hv
    have h3 := cq_one_v1.2
    unfold Gf0
    have h4 : cq 1 (s / 4) * cq 1 (s / 4) ≤ 0.173 * 0.173 := by nlinarith
    nlinarith
  · have hs0 : 0 < s := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 2 = s := ⟨Real.sqrt s, Real.sq_sqrt hs0.le⟩
    have h1 := Gf0_sq k t
    rw [ht] at h1
    have h2 := neg_one_le_cos t
    have h3 : s * Gf0 k s ≤ 4 * k := by rw [h1]; nlinarith
    have hπ := pi_gt_d2
    have h4 : (39 : ℝ) ≤ s := by nlinarith
    have h5 := Gf0_nonneg (s := s) hk
    nlinarith

/-- Decay of the derivative of `G` on the tail. -/
theorem Gf1_tail {k t : ℝ} (hk : 0 ≤ k) (ht : 9 / 2 ≤ t) :
    |Gf1 k (t ^ 2)| ≤ 26 / 9 * k / t ^ 3 := by
  have ht0 : 0 < t := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = t / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have h1 := cq_one_sq θ
  have h2 := cq_two_sq θ
  have e : t ^ 2 / 4 = θ ^ 2 := by rw [hθ]; ring
  unfold Gf1
  rw [e]
  have a1 : |cq 1 (θ ^ 2)| ≤ 1 / (2 * θ) := by
    have : cq 1 (θ ^ 2) = -sin θ / (2 * θ) := by field_simp; linarith
    rw [this, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * θ)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one θ) (by positivity)
  have a2 : |cq 2 (θ ^ 2)| ≤ (1 + θ) / (4 * θ ^ 3) := by
    have : cq 2 (θ ^ 2) = (sin θ - θ * cos θ) / (4 * θ ^ 3) := by field_simp; linarith
    rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * θ ^ 3)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := abs_sub (sin θ) (θ * cos θ)
    have h3 : |θ * cos θ| ≤ θ := by
      rw [abs_mul, abs_of_pos hθ0]
      exact mul_le_of_le_one_right hθ0.le (abs_cos_le_one θ)
    linarith [abs_sin_le_one θ]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k), abs_mul]
  have h3 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
  have h4 : 1 / (2 * θ) * ((1 + θ) / (4 * θ ^ 3)) ≤ 13 / 9 / t ^ 3 := by
    rw [hθ, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < t ^ 3 := by positivity
    nlinarith
  calc 2 * k * (|cq 1 (θ ^ 2)| * |cq 2 (θ ^ 2)|) ≤ 2 * k * (13 / 9 / t ^ 3) :=
        mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    _ = 26 / 9 * k / t ^ 3 := by ring

end LatticeFracture

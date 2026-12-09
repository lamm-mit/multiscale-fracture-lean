/-
# The functions `Φ`, `Ψ = 1/Φ` and the second divided difference `T`

With `a = ξ₁²` (so `G(a) = b`):

* `Phi0 k a s = (b - G(s))/(s - a)` (minus the divided difference of `G` at `a, s`),
* `Psi0 = 1/Phi0`, i.e. `Ψ(s) = (s - a)/(b - G(s))`,
* `Tf0 = Ψ[s, c, q]`, the second divided difference of `Ψ` at the nodes `s, c, q`.

The reduced Wiener–Hopf kernel on the real axis is `E = 1 - k_p Ψ[s, ζ₁², -β²]` (proved in
`SoftKernel`), so the bounds `|Tf0| ≤ M₂/2`, `|Tf1| ≤ M₃/6` proved here, with `M₂, M₃` bounds
for `Ψ''`, `Ψ'''`, are bounds for `E - 1` and `dE/ds` of order `k_p`, with no cancellation.
-/
import LatticeFracture.WienerHopf.SoftG

namespace LatticeFracture

open Set Real

/-! ### `Φ` -/

noncomputable def Phi0 (k a s : ℝ) : ℝ := -slopeInt 0 (Gf1 k) a s
noncomputable def Phi1 (k a s : ℝ) : ℝ := -slopeInt 1 (Gf2 k) a s
noncomputable def Phi2 (k a s : ℝ) : ℝ := -slopeInt 2 (Gf3 k) a s
noncomputable def Phi3 (k a s : ℝ) : ℝ := -slopeInt 3 (Gf4 k) a s

theorem Phi0_hasDerivAt (k a s : ℝ) : HasDerivAt (Phi0 k a) (Phi1 k a s) s :=
  (slopeInt_hasDerivAt 0 (Gf1_hasDerivAt k) (Gf2_continuous k) a s).neg

theorem Phi1_hasDerivAt (k a s : ℝ) : HasDerivAt (Phi1 k a) (Phi2 k a s) s :=
  (slopeInt_hasDerivAt 1 (Gf2_hasDerivAt k) (Gf3_continuous k) a s).neg

theorem Phi2_hasDerivAt (k a s : ℝ) : HasDerivAt (Phi2 k a) (Phi3 k a s) s :=
  (slopeInt_hasDerivAt 2 (Gf3_hasDerivAt k) (Gf4_continuous k) a s).neg

theorem Phi0_continuous (k a : ℝ) : Continuous (Phi0 k a) :=
  continuous_iff_continuousAt.mpr fun s => (Phi0_hasDerivAt k a s).continuousAt

theorem Phi1_continuous (k a : ℝ) : Continuous (Phi1 k a) :=
  continuous_iff_continuousAt.mpr fun s => (Phi1_hasDerivAt k a s).continuousAt

theorem Phi2_continuous (k a : ℝ) : Continuous (Phi2 k a) :=
  continuous_iff_continuousAt.mpr fun s => (Phi2_hasDerivAt k a s).continuousAt

theorem Phi3_continuous (k a : ℝ) : Continuous (Phi3 k a) := by
  have h : Phi3 k a = fun s => -slopeInt 3 (Gf4 k) a s := rfl
  rw [h]
  unfold slopeInt
  have hc := Gf4_continuous k
  refine Continuous.neg ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

/-- `Φ(s)(s - a) = G(a) - G(s)`. -/
theorem Phi0_mul (k a s : ℝ) : Phi0 k a s * (s - a) = Gf0 k a - Gf0 k s := by
  have h := slopeInt_zero_mul (Gf0_hasDerivAt k) (Gf1_continuous k) a s
  unfold Phi0
  linarith

theorem uIcc_sub_Ici {p x m : ℝ} (hp : m ≤ p) (hx : m ≤ x) {y : ℝ} (hy : y ∈ uIcc p x) :
    m ≤ y := by
  rw [mem_uIcc] at hy
  rcases hy with h | h <;> linarith [h.1]

theorem uIcc_sub_Iic {p x m : ℝ} (hp : p ≤ m) (hx : x ≤ m) {y : ℝ} (hy : y ∈ uIcc p x) :
    y ≤ m := by
  rw [mem_uIcc] at hy
  rcases hy with h | h <;> linarith [h.2]

section Phi

variable {k a s : ℝ}

theorem Phi1_abs_le (hk : 0 ≤ k) (ha : -(1 / 4) ≤ a) (hs : -(1 / 4) ≤ s) :
    |Phi1 k a s| ≤ 48 / 47 * k / 360 := by
  unfold Phi1
  rw [abs_neg]
  have h := slopeInt_abs_le 1 (Gf2_continuous k) (p := a) (x := s) (M := 48 / 47 * k / 180)
    fun y hy => Gf2_abs_le hk (uIcc_sub_Ici ha hs hy)
  norm_num at h ⊢
  linarith

theorem Phi2_abs_le (hk : 0 ≤ k) (ha : -(1 / 4) ≤ a) (hs : -(1 / 4) ≤ s) :
    |Phi2 k a s| ≤ 48 / 47 * k / 10080 := by
  unfold Phi2
  rw [abs_neg]
  have h := slopeInt_abs_le 2 (Gf3_continuous k) (p := a) (x := s) (M := 48 / 47 * k / 3360)
    fun y hy => Gf3_abs_le hk (uIcc_sub_Ici ha hs hy)
  norm_num at h ⊢
  linarith

theorem Phi3_abs_le (hk : 0 ≤ k) (ha : -(1 / 4) ≤ a) (hs : -(1 / 4) ≤ s) :
    |Phi3 k a s| ≤ 48 / 47 * k / 302400 := by
  unfold Phi3
  rw [abs_neg]
  have h := slopeInt_abs_le 3 (Gf4_continuous k) (p := a) (x := s) (M := 48 / 47 * k / 75600)
    fun y hy => Gf4_abs_le hk (uIcc_sub_Ici ha hs hy)
  norm_num at h ⊢
  linarith

/-- `Φ` is decreasing below `4π²`. -/
theorem Phi1_nonpos (hk : 0 ≤ k) (ha : a ≤ 4 * π ^ 2) (hs : s ≤ 4 * π ^ 2) : Phi1 k a s ≤ 0 := by
  unfold Phi1
  have h := slopeInt_ge 1 (Gf2_continuous k) (p := a) (x := s) (m := 0)
    fun y hy => Gf2_nonneg hk (uIcc_sub_Iic ha hs hy)
  simp only [zero_div] at h
  linarith

end Phi

/-! ### The lower bound for `Φ` -/

/-- `P(s) = sinc(√s/2)`, so that `G = k P²`. -/
noncomputable def Pf (s : ℝ) : ℝ := -2 * cq 1 (s / 4)

theorem Gf0_eq_Pf (k s : ℝ) : Gf0 k s = k * (Pf s * Pf s) := by unfold Gf0 Pf; ring

theorem Pf_hasDerivAt (s : ℝ) : HasDerivAt Pf (-(cq 2 (s / 4) / 2)) s := by
  have h := (cqs_hasDerivAt 1 s).const_mul (-2)
  have e : Pf = fun s : ℝ => -2 * cq 1 (s / 4) := rfl
  rw [e]
  exact h.congr_deriv (by ring)

theorem Pf_nonneg {s : ℝ} (hs : s ≤ 4 * π ^ 2) : 0 ≤ Pf s := by
  have := cq_one_nonpos (show s / 4 ≤ π ^ 2 by linarith)
  unfold Pf; linarith

theorem four_pi_sq_ge : (81 / 4 : ℝ) ≤ 4 * π ^ 2 := by
  have := pi_gt_three
  nlinarith

theorem Pf_ge {s : ℝ} (hs : s ≤ 81 / 4) : (0.3436 : ℝ) ≤ Pf s := by
  have h1 := cq_one_monotone (show s / 4 ≤ 81 / 16 by linarith) v1_le_pi_sq
  have h2 := cq_one_v1.1
  unfold Pf; linarith

theorem slopeInt_self (j : ℕ) (g : ℝ → ℝ) (p : ℝ) :
    slopeInt j g p p = g p / ((j : ℝ) + 1) := by
  unfold slopeInt
  simp only [sub_self, mul_zero, add_zero]
  rw [intervalIntegral.integral_mul_const, integral_pow_unit]
  ring

/-- **Lower bound for `Φ`** on `s, a ≤ 81/4`. -/
theorem Phi0_ge {k a s : ℝ} (hk : 0 ≤ k) (ha : a ≤ 81 / 4) (hs : s ≤ 81 / 4) :
    k * (0.02335 * (Pf a + 0.3436)) ≤ Phi0 k a s := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun y => -(cq 2 (y / 4) / 2) := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]; exact ((cqs_continuous 2).div_const 2).neg
  have hPd : ∀ y, HasDerivAt Pf (g y) y := fun y => by rw [hg]; exact Pf_hasDerivAt y
  have hgle : ∀ y ∈ uIcc a s, g y ≤ -0.02335 := by
    intro y hy
    have hy' : y ≤ 81 / 4 := uIcc_sub_Iic ha hs hy
    have h1 := cq_two_antitone (show y / 4 ≤ 81 / 16 by linarith) v1_le_pi_sq
    have h2 := cq_two_v1
    rw [hg]; simp only; linarith
  have hS : slopeInt 0 g a s ≤ -0.02335 := by
    have := slopeInt_le 0 hgc hgle
    simpa using this
  have hPs := Pf_ge hs
  have hPa := Pf_ge ha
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

/-! ### `Ψ = 1/Φ` -/

noncomputable def Psi0 (k a s : ℝ) : ℝ := 1 / Phi0 k a s
noncomputable def Psi1 (k a s : ℝ) : ℝ := -Phi1 k a s / Phi0 k a s ^ 2
noncomputable def Psi2 (k a s : ℝ) : ℝ :=
  2 * Phi1 k a s ^ 2 / Phi0 k a s ^ 3 - Phi2 k a s / Phi0 k a s ^ 2
noncomputable def Psi3 (k a s : ℝ) : ℝ :=
  -(6 * Phi1 k a s ^ 3) / Phi0 k a s ^ 4 + 6 * Phi1 k a s * Phi2 k a s / Phi0 k a s ^ 3
    - Phi3 k a s / Phi0 k a s ^ 2

section Psi

variable {k a : ℝ} (hpos : ∀ s, 0 < Phi0 k a s)
include hpos

theorem Psi0_hasDerivAt (s : ℝ) : HasDerivAt (Psi0 k a) (Psi1 k a s) s := by
  have hne := (hpos s).ne'
  have h := (Phi0_hasDerivAt k a s).inv hne
  have e : Psi0 k a = fun s => (Phi0 k a s)⁻¹ := by funext y; unfold Psi0; rw [one_div]
  rw [e]
  refine h.congr_deriv ?_
  unfold Psi1; ring

theorem Psi1_hasDerivAt (s : ℝ) : HasDerivAt (Psi1 k a) (Psi2 k a s) s := by
  have hne := (hpos s).ne'
  have h1 : HasDerivAt (fun s => -Phi1 k a s) (-Phi2 k a s) s := (Phi1_hasDerivAt k a s).fun_neg
  have h2 : HasDerivAt (fun s => Phi0 k a s ^ 2) (2 * Phi0 k a s * Phi1 k a s) s := by
    simpa using (Phi0_hasDerivAt k a s).fun_pow 2
  have h := h1.fun_div h2 (pow_ne_zero 2 hne)
  have e : Psi1 k a = fun s => -Phi1 k a s / Phi0 k a s ^ 2 := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold Psi2
  field_simp
  ring

theorem Psi2_hasDerivAt (s : ℝ) : HasDerivAt (Psi2 k a) (Psi3 k a s) s := by
  have hne := (hpos s).ne'
  have p1 : HasDerivAt (fun s => 2 * Phi1 k a s ^ 2) (2 * (2 * Phi1 k a s * Phi2 k a s)) s := by
    have := ((Phi1_hasDerivAt k a s).fun_pow 2).const_mul 2
    simpa using this
  have p3 : HasDerivAt (fun s => Phi0 k a s ^ 3) (3 * Phi0 k a s ^ 2 * Phi1 k a s) s := by
    simpa using (Phi0_hasDerivAt k a s).fun_pow 3
  have p2 : HasDerivAt (fun s => Phi0 k a s ^ 2) (2 * Phi0 k a s * Phi1 k a s) s := by
    simpa using (Phi0_hasDerivAt k a s).fun_pow 2
  have h := (p1.fun_div p3 (pow_ne_zero 3 hne)).fun_sub
    ((Phi2_hasDerivAt k a s).fun_div p2 (pow_ne_zero 2 hne))
  have e : Psi2 k a = fun s =>
      2 * Phi1 k a s ^ 2 / Phi0 k a s ^ 3 - Phi2 k a s / Phi0 k a s ^ 2 := rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold Psi3
  field_simp
  ring

theorem Psi1_continuous : Continuous (Psi1 k a) :=
  continuous_iff_continuousAt.mpr fun s => (Psi1_hasDerivAt hpos s).continuousAt

theorem Psi2_continuous : Continuous (Psi2 k a) :=
  continuous_iff_continuousAt.mpr fun s => (Psi2_hasDerivAt hpos s).continuousAt

theorem Psi3_continuous : Continuous (Psi3 k a) := by
  have c0 := Phi0_continuous k a
  have c1 := Phi1_continuous k a
  have c2 := Phi2_continuous k a
  have c3 := Phi3_continuous k a
  have n1 : Continuous fun s => -(6 * Phi1 k a s ^ 3) := (continuous_const.mul (c1.pow 3)).neg
  have n2 : Continuous fun s => 6 * Phi1 k a s * Phi2 k a s := (continuous_const.mul c1).mul c2
  have e : Psi3 k a = fun s => -(6 * Phi1 k a s ^ 3) / Phi0 k a s ^ 4
      + 6 * Phi1 k a s * Phi2 k a s / Phi0 k a s ^ 3 - Phi3 k a s / Phi0 k a s ^ 2 := rfl
  rw [e]
  exact ((n1.div (c0.pow 4) fun s => pow_ne_zero 4 (hpos s).ne').add
    (n2.div (c0.pow 3) fun s => pow_ne_zero 3 (hpos s).ne')).sub
    (c3.div (c0.pow 2) fun s => pow_ne_zero 2 (hpos s).ne')

end Psi

/-! ### Bounds for the derivatives of `Ψ` -/

/-- Bound for `Ψ'`. -/
noncomputable def M1c (k φ₀ : ℝ) : ℝ := 48 / 47 * k / 360 / φ₀ ^ 2
/-- Bound for `Ψ''`. -/
noncomputable def M2c (k φ₀ : ℝ) : ℝ :=
  2 * (48 / 47 * k / 360) ^ 2 / φ₀ ^ 3 + 48 / 47 * k / 10080 / φ₀ ^ 2
/-- Bound for `Ψ'''`. -/
noncomputable def M3c (k φ₀ : ℝ) : ℝ :=
  6 * (48 / 47 * k / 360) ^ 3 / φ₀ ^ 4 + 6 * (48 / 47 * k / 360) * (48 / 47 * k / 10080) / φ₀ ^ 3
    + 48 / 47 * k / 302400 / φ₀ ^ 2

section PsiBounds

variable {k a φ₀ s : ℝ}

theorem Psi1_nonneg (hk : 0 ≤ k) (h0 : 0 < Phi0 k a s) (ha : a ≤ 4 * π ^ 2)
    (hs : s ≤ 4 * π ^ 2) : 0 ≤ Psi1 k a s := by
  have := Phi1_nonpos hk ha hs
  unfold Psi1
  have h2 : 0 < Phi0 k a s ^ 2 := by positivity
  exact div_nonneg (by linarith) h2.le

theorem Psi1_abs_le (hk : 0 ≤ k) (hφ : 0 < φ₀) (h0 : φ₀ ≤ Phi0 k a s) (ha : -(1 / 4) ≤ a)
    (hs : -(1 / 4) ≤ s) : |Psi1 k a s| ≤ M1c k φ₀ := by
  have b1 := Phi1_abs_le hk ha hs
  have hP : 0 < Phi0 k a s := hφ.trans_le h0
  unfold Psi1 M1c
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 2)]
  exact div_le_div₀ (by positivity) b1 (by positivity) (pow_le_pow_left₀ hφ.le h0 2)

theorem Psi2_abs_le (hk : 0 ≤ k) (hφ : 0 < φ₀) (h0 : φ₀ ≤ Phi0 k a s) (ha : -(1 / 4) ≤ a)
    (hs : -(1 / 4) ≤ s) : |Psi2 k a s| ≤ M2c k φ₀ := by
  have b1 := Phi1_abs_le hk ha hs
  have b2 := Phi2_abs_le hk ha hs
  have hP : 0 < Phi0 k a s := hφ.trans_le h0
  unfold Psi2 M2c
  have t1 : |2 * Phi1 k a s ^ 2 / Phi0 k a s ^ 3| ≤ 2 * (48 / 47 * k / 360) ^ 2 / φ₀ ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 3), abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) b1 2) (by norm_num))
      (by positivity) (pow_le_pow_left₀ hφ.le h0 3)
  have t2 : |Phi2 k a s / Phi0 k a s ^ 2| ≤ 48 / 47 * k / 10080 / φ₀ ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 2)]
    exact div_le_div₀ (by positivity) b2 (by positivity) (pow_le_pow_left₀ hφ.le h0 2)
  exact (abs_sub _ _).trans (add_le_add t1 t2)

theorem Psi3_abs_le (hk : 0 ≤ k) (hφ : 0 < φ₀) (h0 : φ₀ ≤ Phi0 k a s) (ha : -(1 / 4) ≤ a)
    (hs : -(1 / 4) ≤ s) : |Psi3 k a s| ≤ M3c k φ₀ := by
  have b1 := Phi1_abs_le hk ha hs
  have b2 := Phi2_abs_le hk ha hs
  have b3 := Phi3_abs_le hk ha hs
  have hP : 0 < Phi0 k a s := hφ.trans_le h0
  unfold Psi3 M3c
  have t1 : |-(6 * Phi1 k a s ^ 3) / Phi0 k a s ^ 4| ≤ 6 * (48 / 47 * k / 360) ^ 3 / φ₀ ^ 4 := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 4), abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) b1 3) (by norm_num))
      (by positivity) (pow_le_pow_left₀ hφ.le h0 4)
  have t2 : |6 * Phi1 k a s * Phi2 k a s / Phi0 k a s ^ 3|
      ≤ 6 * (48 / 47 * k / 360) * (48 / 47 * k / 10080) / φ₀ ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 3), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hφ.le h0 3)
    exact mul_le_mul (mul_le_mul_of_nonneg_left b1 (by norm_num)) b2 (abs_nonneg _)
      (by positivity)
  have t3 : |Phi3 k a s / Phi0 k a s ^ 2| ≤ 48 / 47 * k / 302400 / φ₀ ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Phi0 k a s ^ 2)]
    exact div_le_div₀ (by positivity) b3 (by positivity) (pow_le_pow_left₀ hφ.le h0 2)
  have h1 := abs_sub (-(6 * Phi1 k a s ^ 3) / Phi0 k a s ^ 4
    + 6 * Phi1 k a s * Phi2 k a s / Phi0 k a s ^ 3) (Phi3 k a s / Phi0 k a s ^ 2)
  have h2 := abs_add_le (-(6 * Phi1 k a s ^ 3) / Phi0 k a s ^ 4)
    (6 * Phi1 k a s * Phi2 k a s / Phi0 k a s ^ 3)
  linarith

end PsiBounds

/-! ### The divided differences of `Ψ` -/

/-- `Ψ[x, q]`. -/
noncomputable def Dt0 (k a q x : ℝ) : ℝ := slopeInt 0 (Psi1 k a) q x
noncomputable def Dt1 (k a q x : ℝ) : ℝ := slopeInt 1 (Psi2 k a) q x
noncomputable def Dt2 (k a q x : ℝ) : ℝ := slopeInt 2 (Psi3 k a) q x
/-- `Ψ[s, c, q]`. -/
noncomputable def Tf0 (k a q c s : ℝ) : ℝ := slopeInt 0 (Dt1 k a q) c s
/-- `d/ds Ψ[s, c, q]`. -/
noncomputable def Tf1 (k a q c s : ℝ) : ℝ := slopeInt 1 (Dt2 k a q) c s

section T

variable {k a q c φ₀ : ℝ} (hpos : ∀ s, 0 < Phi0 k a s)
include hpos

theorem Dt0_hasDerivAt (x : ℝ) : HasDerivAt (Dt0 k a q) (Dt1 k a q x) x :=
  slopeInt_hasDerivAt 0 (Psi1_hasDerivAt hpos) (Psi2_continuous hpos) q x

theorem Dt1_hasDerivAt (x : ℝ) : HasDerivAt (Dt1 k a q) (Dt2 k a q x) x :=
  slopeInt_hasDerivAt 1 (Psi2_hasDerivAt hpos) (Psi3_continuous hpos) q x

theorem Dt1_continuous : Continuous (Dt1 k a q) :=
  continuous_iff_continuousAt.mpr fun x => (Dt1_hasDerivAt hpos x).continuousAt

theorem Dt2_continuous : Continuous (Dt2 k a q) := by
  have h : Dt2 k a q = fun x => slopeInt 2 (Psi3 k a) q x := rfl
  rw [h]
  unfold slopeInt
  have hc := Psi3_continuous hpos
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

/-- `Ψ[x,q] (x - q) = Ψ(x) - Ψ(q)`. -/
theorem Dt0_mul (x : ℝ) : Dt0 k a q x * (x - q) = Psi0 k a x - Psi0 k a q :=
  slopeInt_zero_mul (Psi0_hasDerivAt hpos) (Psi1_continuous hpos) q x

/-- `Ψ[s,c,q] (s - c) = Ψ[s,q] - Ψ[c,q]`. -/
theorem Tf0_mul (s : ℝ) : Tf0 k a q c s * (s - c) = Dt0 k a q s - Dt0 k a q c :=
  slopeInt_zero_mul (Dt0_hasDerivAt hpos) (Dt1_continuous hpos) c s

theorem Tf0_hasDerivAt (s : ℝ) : HasDerivAt (Tf0 k a q c) (Tf1 k a q c s) s :=
  slopeInt_hasDerivAt 0 (Dt1_hasDerivAt hpos) (Dt2_continuous hpos) c s

theorem Tf0_continuous : Continuous (Tf0 k a q c) :=
  continuous_iff_continuousAt.mpr fun s => (Tf0_hasDerivAt hpos s).continuousAt

variable (hk : 0 ≤ k) (hφ : 0 < φ₀)
  (hlow : ∀ s, -(1 / 4) ≤ s → s ≤ 81 / 4 → φ₀ ≤ Phi0 k a s)
  (ha : -(1 / 4) ≤ a) (hq1 : -(1 / 4) ≤ q) (hq2 : q ≤ 81 / 4)
include hk hφ hlow ha hq1 hq2

theorem Dt0_abs_le {x : ℝ} (hx1 : -(1 / 4) ≤ x) (hx2 : x ≤ 81 / 4) :
    |Dt0 k a q x| ≤ M1c k φ₀ := by
  unfold Dt0
  have h := slopeInt_abs_le 0 (Psi1_continuous hpos) (p := q) (x := x) (M := M1c k φ₀)
    fun y hy => Psi1_abs_le hk hφ (hlow y (uIcc_sub_Ici hq1 hx1 hy) (uIcc_sub_Iic hq2 hx2 hy)) ha
      (uIcc_sub_Ici hq1 hx1 hy)
  simpa using h

theorem Dt1_abs_le {x : ℝ} (hx1 : -(1 / 4) ≤ x) (hx2 : x ≤ 81 / 4) :
    |Dt1 k a q x| ≤ M2c k φ₀ / 2 := by
  unfold Dt1
  have h := slopeInt_abs_le 1 (Psi2_continuous hpos) (p := q) (x := x) (M := M2c k φ₀)
    fun y hy => Psi2_abs_le hk hφ (hlow y (uIcc_sub_Ici hq1 hx1 hy) (uIcc_sub_Iic hq2 hx2 hy)) ha
      (uIcc_sub_Ici hq1 hx1 hy)
  norm_num at h ⊢
  linarith

theorem Dt2_abs_le {x : ℝ} (hx1 : -(1 / 4) ≤ x) (hx2 : x ≤ 81 / 4) :
    |Dt2 k a q x| ≤ M3c k φ₀ / 3 := by
  unfold Dt2
  have h := slopeInt_abs_le 2 (Psi3_continuous hpos) (p := q) (x := x) (M := M3c k φ₀)
    fun y hy => Psi3_abs_le hk hφ (hlow y (uIcc_sub_Ici hq1 hx1 hy) (uIcc_sub_Iic hq2 hx2 hy)) ha
      (uIcc_sub_Ici hq1 hx1 hy)
  norm_num at h ⊢
  linarith

variable (hc1 : -(1 / 4) ≤ c) (hc2 : c ≤ 81 / 4)
include hc1 hc2

/-- **Bound for the second divided difference.** -/
theorem Tf0_abs_le {s : ℝ} (hs1 : -(1 / 4) ≤ s) (hs2 : s ≤ 81 / 4) :
    |Tf0 k a q c s| ≤ M2c k φ₀ / 2 := by
  unfold Tf0
  have h := slopeInt_abs_le 0 (Dt1_continuous hpos) (p := c) (x := s) (M := M2c k φ₀ / 2)
    fun y hy => Dt1_abs_le hpos hk hφ hlow ha hq1 hq2 (uIcc_sub_Ici hc1 hs1 hy)
      (uIcc_sub_Iic hc2 hs2 hy)
  simpa using h

/-- **Bound for its derivative.** -/
theorem Tf1_abs_le {s : ℝ} (hs1 : -(1 / 4) ≤ s) (hs2 : s ≤ 81 / 4) :
    |Tf1 k a q c s| ≤ M3c k φ₀ / 6 := by
  unfold Tf1
  have h := slopeInt_abs_le 1 (Dt2_continuous hpos) (p := c) (x := s) (M := M3c k φ₀ / 3)
    fun y hy => Dt2_abs_le hpos hk hφ hlow ha hq1 hq2 (uIcc_sub_Ici hc1 hs1 hy)
      (uIcc_sub_Iic hc2 hs2 hy)
  norm_num at h ⊢
  linarith

end T

end LatticeFracture

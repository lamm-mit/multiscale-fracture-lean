/-
# Sharp tail bounds of the kernel factor for glue `k/10`

On the tail `s ≥ 20.25` the two parts of `T (s - c)(s + β²) = Ψ - D s - C₀` have opposite signs,
and so have the two groups of `T' X² = (Ψ' X - Ψ X') + (D (s² + c β²) + C₀ X')`; using the signs
instead of the triangle inequality gives bounds about three times sharper than `tail_T`,
`tail_T1`.
-/
import LatticeFracture.WienerHopf.SupNear

namespace LatticeFracture

open Set Real

/-- A quotient with denominator in `[0.69, 1]`. -/
theorem quot_bounds {y j n np s2 m : ℝ} (hj1 : 0.69 ≤ j) (hj2 : j ≤ 1) (h : y * j = n)
    (hnp : 0 ≤ np) (hs2 : 0 ≤ s2) (hm : 0 ≤ m) (hu : n ≤ np - s2) (hl : -m ≤ n) :
    -m ≤ 0.69 * y ∧ 0.69 * y ≤ np - 0.69 * s2 := by
  constructor
  · rcases le_total 0 y with hy | hy
    · linarith
    · have h1 : y * j ≤ 0.69 * y := by
        nlinarith [mul_nonneg (neg_nonneg.mpr hy) (sub_nonneg.mpr hj1)]
      linarith
  · rcases le_total 0 y with hy | hy
    · have h1 : 0.69 * y ≤ y * j := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hj1)]
      linarith
    · have h1 : y ≤ y * j := by
        nlinarith [mul_nonneg (neg_nonneg.mpr hy) (sub_nonneg.mpr hj2)]
      linarith

/-- Algebra of the sharp tail bound of `T`. -/
theorem tail_T_alg {k J Ψ T D C a s X : ℝ} (hk : 0 < k) (hJ1 : 0.69 * k ≤ J) (hJ2 : J ≤ k)
    (hΨJ : Ψ * J = s - a) (hΨ0 : 0 ≤ Ψ) (id0 : T * X = Ψ - D * s - C) (hX0 : 0 < X)
    (hD0 : 0 ≤ D) (hD1 : D * k ≤ 0.82) (hC0 : 0 ≤ C) (hC1 : C * k ≤ 16.4)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 5.29) (hs : 20.25 ≤ s) :
    |T| * X * k ≤ 1.4493 * s := by
  have e : |T| * X * k = |T * X * k| := by
    rw [abs_mul, abs_mul, abs_of_pos hX0, abs_of_pos hk]
  rw [e, id0, abs_le]
  have h1 : Ψ * (0.69 * k) ≤ Ψ * J := mul_le_mul_of_nonneg_left hJ1 hΨ0
  have h2 : Ψ * J ≤ Ψ * k := mul_le_mul_of_nonneg_left hJ2 hΨ0
  have h3 : 0 ≤ D * s * k := by positivity
  have h4 : 0 ≤ C * k := by positivity
  have h5 : D * k * s ≤ 0.82 * s := mul_le_mul_of_nonneg_right hD1 (by linarith)
  have e1 : (Ψ - D * s - C) * k = Ψ * k - D * k * s - C * k := by ring
  have e2 : Ψ * (0.69 * k) = 0.69 * (Ψ * k) := by ring
  have e3 : D * s * k = D * k * s := by ring
  rw [e1]
  rw [e2] at h1
  rw [e3] at h3
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
/-- Algebra of the sharp tail bound of `T'`. -/
theorem tail_T1_alg {k J Ψ Ψ' u T T' D C a c q s G X w : ℝ}
    (hk : 0 < k) (hJ1 : 0.69 * k ≤ J) (hJ2 : J ≤ k)
    (hΨJ : Ψ * J = s - a) (hΨ'J : Ψ' * J = 1 + u) (hu : |u| ≤ 0.69 * G)
    (id0 : T * X = Ψ - D * s - C) (id1 : T' * X + T * w = Ψ' - D)
    (hX : X = (s - c) * (s + q)) (hw : w = 2 * s - c + q)
    (hD0 : 0 ≤ D) (hD1 : D * k ≤ 0.82) (hC0 : 0 ≤ C) (hC1 : C * k ≤ 16.4)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 5.29) (hc0 : 0 ≤ c) (hc1 : c ≤ 5.07) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1.1) (hqc : q ≤ c) (hs : 20.25 ≤ s) :
    |T'| * X ^ 2 * k ≤ G * (s ^ 2 + 1.1 * s) + 1.4493 * s ^ 2 + 15.9 * s := by
  have hs0 : 0 ≤ s := by linarith
  have hX0 : 0 < X := by rw [hX]; exact mul_pos (by linarith) (by linarith)
  have hcs : 0 ≤ c * s := mul_nonneg hc0 hs0
  have hcq : 0 ≤ c * q := mul_nonneg hc0 hq0
  have hqs : q * s ≤ 1.1 * s := mul_le_mul_of_nonneg_right hq1 hs0
  have hXle : X ≤ s ^ 2 + 1.1 * s := by rw [hX]; nlinarith
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have hw2 : w ≤ 2 * s := by rw [hw]; linarith
  have hG0 : 0 ≤ G := by have := (abs_nonneg u).trans hu; linarith
  have e : s * w - X = s ^ 2 + c * q := by rw [hX, hw]; ring
  have e2 : X - (s - a) * w = -s ^ 2 + 2 * a * s - c * q - a * c + a * q := by rw [hX, hw]; ring
  have hP : T' * X ^ 2 = (Ψ' * X - Ψ * w) + (D * (s ^ 2 + c * q) + C * w) := by
    linear_combination X * id1 - w * id0 + D * e
  obtain ⟨j, hj⟩ : ∃ j : ℝ, J = j * k := ⟨J / k, by field_simp⟩
  have hj1 : 0.69 ≤ j := by
    rw [hj] at hJ1; exact le_of_mul_le_mul_right hJ1 hk
  have hj2 : j ≤ 1 := by
    rw [hj] at hJ2
    have : j * k ≤ 1 * k := by linarith
    exact le_of_mul_le_mul_right this hk
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (Ψ' * X - Ψ * w) * k := ⟨_, rfl⟩
  have hyj : y * j = X + u * X - (s - a) * w := by
    rw [hy]; rw [hj] at hΨJ hΨ'J
    linear_combination X * hΨ'J - w * hΨJ
  have huX : |u * X| ≤ 0.69 * G * X := by
    rw [abs_mul, abs_of_pos hX0]; exact mul_le_mul_of_nonneg_right hu hX0.le
  obtain ⟨hl, hr⟩ := abs_le.mp huX
  have has : a * s ≤ 5.29 * s := mul_le_mul_of_nonneg_right ha1 hs0
  have has0 : 0 ≤ a * s := mul_nonneg ha0 hs0
  have haq : a * q ≤ 5.29 * 1.1 := mul_le_mul ha1 hq1 hq0 (by norm_num)
  have haq0 : 0 ≤ a * q := mul_nonneg ha0 hq0
  have hcq1 : c * q ≤ 5.07 * 1.1 := mul_le_mul hc1 hq1 hq0 (by norm_num)
  have hac : a * c ≤ 5.29 * 5.07 := mul_le_mul ha1 hc1 hc0 (by norm_num)
  have hac0 : 0 ≤ a * c := mul_nonneg ha0 hc0
  have hGX : G * X ≤ G * (s ^ 2 + 1.1 * s) := mul_le_mul_of_nonneg_left hXle hG0
  have hGX0 : 0 ≤ G * X := mul_nonneg hG0 hX0.le
  obtain ⟨q1, q2⟩ := quot_bounds (np := 2 * a * s + a * q + 0.69 * G * X) (s2 := s ^ 2)
    (m := s ^ 2 + c * q + a * c + 0.69 * G * X) hj1 hj2 hyj (by linarith) (by positivity)
    (by positivity) (by linarith) (by linarith)
  have d1 : D * k * (s ^ 2 + c * q) ≤ 0.82 * (s ^ 2 + c * q) :=
    mul_le_mul_of_nonneg_right hD1 (by positivity)
  have d0 : 0 ≤ D * k * (s ^ 2 + c * q) := by positivity
  have c1 : C * k * w ≤ 16.4 * w := mul_le_mul_of_nonneg_right hC1 hw0
  have c0 : 0 ≤ C * k * w := by positivity
  have ePk : T' * X ^ 2 * k = y + D * k * (s ^ 2 + c * q) + C * k * w := by
    rw [hP, hy]; ring
  have ss : 20.25 * s ≤ s ^ 2 := by nlinarith
  have eA : |T'| * X ^ 2 * k = |T' * X ^ 2 * k| := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hX0 2), abs_of_pos hk]
  rw [eA, ePk, abs_le]
  have r1 : G * (s ^ 2 + 1.1 * s) = G * s ^ 2 + 1.1 * (G * s) := by ring
  have r2 : 0.69 * G * X = 0.69 * (G * X) := by ring
  have r3 : 2 * a * s = 2 * (a * s) := by ring
  rw [r1] at hGX ⊢
  rw [r2, r3] at q2
  rw [r2] at q1
  constructor <;> linarith

section sup

variable {k b kp ξ₁ ζ₁ β : ℝ} (S : SupKData k b kp ξ₁ ζ₁ β)
include S

/-- The slope `D = Ψ[ζ₁², -β²]` is at most `0.82/k`. -/
theorem SupKData.Dc_le : Dc k ξ₁ ζ₁ β * k ≤ 0.82 := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have hc := S.zeta_sq_le
  have hq := S.beta_sq_le
  have h := Dt0_abs_leG (Uu := 529 / 100) hpos hk.le (by norm_num : (0 : ℝ) ≤ 11 / 10)
    (show (0 : ℝ) < 0.0611 * k by positivity)
    (fun s _ hs => S.Phi0_lowA hs) (show -(11 / 10) ≤ ξ₁ ^ 2 by nlinarith [sq_nonneg ξ₁])
    (show -(11 / 10) ≤ -β ^ 2 by linarith) (show -β ^ 2 ≤ 529 / 100 by nlinarith [sq_nonneg β])
    (show -(11 / 10) ≤ ζ₁ ^ 2 by nlinarith [sq_nonneg ζ₁]) (show ζ₁ ^ 2 ≤ 529 / 100 by linarith)
  have hE := exp_gen_le
  have hE0 : 0 < exp ((11 / 10 : ℝ) / 12) := exp_pos _
  have e : M1cG (11 / 10) k (0.0611 * k) * k = exp ((11 / 10 : ℝ) / 12) * (1 / 360 / 0.0611 ^ 2) := by
    unfold M1cG; field_simp
  have h1 : Dc k ξ₁ ζ₁ β ≤ M1cG (11 / 10) k (0.0611 * k) := (le_abs_self _).trans h
  have h2 := mul_le_mul_of_nonneg_right h1 hk.le
  rw [e] at h2
  have h3 : exp ((11 / 10 : ℝ) / 12) * (1 / 360 / 0.0611 ^ 2) ≤ 1.101 * (1 / 360 / 0.0611 ^ 2) :=
    mul_le_mul_of_nonneg_right hE (by norm_num)
  have h4 : (1.101 : ℝ) * (1 / 360 / 0.0611 ^ 2) ≤ 0.82 := by norm_num
  linarith

/-- The constant `C₀ = Ψ(c) - c D` is at most `16.4/k`. -/
theorem SupKData.C0_le :
    (Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) - ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β) * k ≤ 16.4 := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have hD0 := S.Dc_bounds.1
  have h1 := S.Phi0_lowA (s := ζ₁ ^ 2) (by linarith [S.zeta_sq_le])
  have h2 : Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) * k ≤ 16.4 := by
    unfold Psi0
    rw [one_div, inv_mul_le_iff₀ (hpos _)]
    nlinarith
  have h3 : 0 ≤ ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β * k := by positivity
  nlinarith

/-- **Sharp tail bound for `T`.** -/
theorem SupKData.tail_Ts {s : ℝ} (hs : 81 / 4 ≤ s) :
    |Tk k ξ₁ ζ₁ β s| ≤ 1.4493 * (s + 6.8) / (k * s ^ 2) := by
  have hk := S.kd.hk
  obtain ⟨hJ, hP, hP0, -⟩ := S.tail_Psi hs
  obtain ⟨hX, hX3⟩ := S.tail_den hs
  have hs0 : 0 < s := by linarith
  have hG : 0 ≤ Gf0 k s := by rw [Gf0_eq_Pf]; exact mul_nonneg hk.le (mul_self_nonneg _)
  have hJ2 : b - Gf0 k s ≤ k := by linarith [S.hb2]
  have h := tail_T_alg hk hJ hJ2 hP hP0 (S.Tk_mul s) hX S.Dc_bounds.1 S.Dc_le
    S.Psi0_c_bounds.1 S.C0_le (sq_nonneg ξ₁) (by linarith [S.xi_sq_le_a]) (by linarith)
  rw [le_div_iff₀ (by positivity)]
  have h1 : |Tk k ξ₁ ζ₁ β s| * s ^ 3
      ≤ |Tk k ξ₁ ζ₁ β s| * ((s - ζ₁ ^ 2) * (s + β ^ 2) * (s + 6.8)) :=
    mul_le_mul_of_nonneg_left hX3 (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ s + 6.8 by linarith)
  have h3 : |Tk k ξ₁ ζ₁ β s| * (k * s ^ 2) * s ≤ 1.4493 * (s + 6.8) * s := by nlinarith
  exact le_of_mul_le_mul_right h3 hs0

/-- **Sharp tail bound for `T'`.** -/
theorem SupKData.tail_T1s {t : ℝ} (ht : 9 / 2 ≤ t) :
    |Tk1 k ξ₁ ζ₁ β (t ^ 2)|
      ≤ (1.4493 + 6.068 / t + 17.4 / t ^ 2) * (t ^ 2 + 6.8) ^ 2 / (k * t ^ 8) := by
  have hk := S.kd.hk
  have ht0 : 0 < t := by linarith
  have hs : (81 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
  have hs0 : (0 : ℝ) < t ^ 2 := by positivity
  obtain ⟨hJ, hP, hP0, hP1⟩ := S.tail_Psi hs
  obtain ⟨hX, hX3⟩ := S.tail_den hs
  obtain ⟨hD0, -⟩ := S.Dc_bounds
  have hG := Gf1_tail hk.le ht
  have hG0 : 0 ≤ Gf0 k (t ^ 2) := by rw [Gf0_eq_Pf]; exact mul_nonneg hk.le (mul_self_nonneg _)
  have hJ2 : b - Gf0 k (t ^ 2) ≤ k := by linarith [S.hb2]
  have hu : |Psi0 k (ξ₁ ^ 2) (t ^ 2) * Gf1 k (t ^ 2)| ≤ 0.69 * (6.068 / t) := by
    rw [abs_mul, abs_of_nonneg hP0]
    have h2 : Psi0 k (ξ₁ ^ 2) (t ^ 2) * |Gf1 k (t ^ 2)|
        ≤ t ^ 2 / (0.69 * k) * (26 / 9 * k / t ^ 3) :=
      mul_le_mul hP1 hG (abs_nonneg _) (by positivity)
    have e2 : t ^ 2 / (0.69 * k) * (26 / 9 * k / t ^ 3) = (26 / 9 / 0.69) / t := by
      field_simp
    have e3 : (0.69 : ℝ) * (6.068 / t) = (0.69 * 6.068) / t := by ring
    have h3 : (26 / 9 / 0.69 : ℝ) / t ≤ (0.69 * 6.068) / t :=
      div_le_div_of_nonneg_right (by norm_num) ht0.le
    rw [e3]; linarith
  have hqc : β ^ 2 ≤ ζ₁ ^ 2 := by
    have e2 := S.kd.Dt0_c S.root
    have : 0 ≤ kp * Dc k ξ₁ ζ₁ β := mul_nonneg S.kd.hkp.le hD0
    unfold Dc at this
    nlinarith [sq_nonneg ξ₁]
  have key := tail_T1_alg (G := 6.068 / t) hk hJ hJ2 hP (S.Psi1_mul (t ^ 2)) hu (S.Tk_mul (t ^ 2))
    (S.Tk1_mul (t ^ 2)) rfl rfl hD0 S.Dc_le S.Psi0_c_bounds.1 S.C0_le (sq_nonneg ξ₁)
    (by linarith [S.xi_sq_le_a]) (sq_nonneg ζ₁) (by linarith [S.zeta_sq_le]) (sq_nonneg β)
    (by linarith [S.beta_sq_le]) hqc (by linarith)
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = (t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2) := ⟨_, rfl⟩
  rw [← hXd] at key hX hX3
  -- majorant of the right side
  have m1 : 6.068 / t * ((t ^ 2) ^ 2 + 1.1 * t ^ 2) + 1.4493 * (t ^ 2) ^ 2 + 15.9 * t ^ 2
      ≤ (1.4493 + 6.068 / t + 17.4 / t ^ 2) * t ^ 4 := by
    have e : (1.4493 + 6.068 / t + 17.4 / t ^ 2) * t ^ 4
        = 1.4493 * t ^ 4 + 6.068 * t ^ 3 + 17.4 * t ^ 2 := by field_simp
    have e' : 6.068 / t * ((t ^ 2) ^ 2 + 1.1 * t ^ 2) = 6.068 * t ^ 3 + 6.6748 * t := by
      field_simp; ring
    rw [e, e']
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht)]
  have hB0 : 0 ≤ 1.4493 + 6.068 / t + 17.4 / t ^ 2 := by positivity
  have h6 : (t ^ 2) ^ 3 * (t ^ 2) ^ 3 ≤ (X * (t ^ 2 + 6.8)) * (X * (t ^ 2 + 6.8)) :=
    mul_le_mul hX3 hX3 (by positivity) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have h7 : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (k * t ^ 8) * t ^ 4
      ≤ (1.4493 + 6.068 / t + 17.4 / t ^ 2) * (t ^ 2 + 6.8) ^ 2 * t ^ 4 := by
    calc |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (k * t ^ 8) * t ^ 4
        = |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * k * ((t ^ 2) ^ 3 * (t ^ 2) ^ 3) := by ring
      _ ≤ |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * k * ((X * (t ^ 2 + 6.8)) * (X * (t ^ 2 + 6.8))) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * X ^ 2 * k * (t ^ 2 + 6.8) ^ 2 := by ring
      _ ≤ (6.068 / t * ((t ^ 2) ^ 2 + 1.1 * t ^ 2) + 1.4493 * (t ^ 2) ^ 2 + 15.9 * t ^ 2)
            * (t ^ 2 + 6.8) ^ 2 := mul_le_mul_of_nonneg_right key (by positivity)
      _ ≤ (1.4493 + 6.068 / t + 17.4 / t ^ 2) * t ^ 4 * (t ^ 2 + 6.8) ^ 2 :=
          mul_le_mul_of_nonneg_right m1 (by positivity)
      _ = (1.4493 + 6.068 / t + 17.4 / t ^ 2) * (t ^ 2 + 6.8) ^ 2 * t ^ 4 := by ring
  exact le_of_mul_le_mul_right h7 (by positivity)

end sup

end LatticeFracture

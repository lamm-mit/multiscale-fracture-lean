/-
# A speed piece with rational ends: enclosures of the primitive quantities

`PieceB k b kp ξ₁ ζ₁ β bl bu`: glue `k/10` and `bl k ≤ b ≤ bu k`.  Each enclosure (roots
`ξ₁`, `ζ₁`, glue exponent `β`, frequencies, trigonometric values, the wave phase) follows
from inequalities between rational numbers, written with the Taylor polynomials `cosU`,
`cosL`, `sinU`, `sinL`; a generated file per piece discharges them by `norm_num`.
-/
import LatticeFracture.Analytic.Beta975
import LatticeFracture.Analytic.Freq975

namespace LatticeFracture

open Set Real

/-- Upper Taylor polynomial of the cosine (`x ≥ 0`). -/
noncomputable def cosU (x : ℝ) : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320

/-- Lower Taylor polynomial of the cosine (`x ≥ 0`). -/
noncomputable def cosL (x : ℝ) : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720

/-- Upper Taylor polynomial of the sine (`x ≥ 0`). -/
noncomputable def sinU (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880

/-- Lower Taylor polynomial of the sine (`x ≥ 0`). -/
noncomputable def sinL (x : ℝ) : ℝ := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

theorem cos_le_cosU {x : ℝ} (hx : 0 ≤ x) : cos x ≤ cosU x := cos_le_octic hx
theorem cosL_le_cos {x : ℝ} (hx : 0 ≤ x) : cosL x ≤ cos x := cos_ge_sextic hx
theorem sin_le_sinU {x : ℝ} (hx : 0 ≤ x) : sin x ≤ sinU x := sin_le_nonic hx
theorem sinL_le_sin {x : ℝ} (hx : 0 ≤ x) : sinL x ≤ sin x := sin_ge_septic hx

/-- Trigonometric values between rational points of `[0, 1.57]`. -/
theorem trig_encl {x A B : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ x) (h2 : x ≤ B) (h3 : B ≤ 157 / 100) :
    cosL B ≤ cos x ∧ cos x ≤ cosU A ∧ sinL A ≤ sin x ∧ sin x ≤ sinU B := by
  obtain ⟨t1, t2, t3, t4⟩ := trig_between h0 h1 h2 h3
  have hB : 0 ≤ B := by linarith
  exact ⟨(cosL_le_cos hB).trans t1, t2.trans (cos_le_cosU h0), (sinL_le_sin h0).trans t3,
    t4.trans (sin_le_sinU hB)⟩

/-- The data of a speed piece. -/
structure PieceB (k b kp ξ₁ ζ₁ β bl bu : ℝ) : Prop where
  S : SupKData k b kp ξ₁ ζ₁ β
  hb1 : bl * k ≤ b
  hb2 : b ≤ bu * k

variable {k b kp ξ₁ ζ₁ β bl bu : ℝ}

theorem PieceB.xi_gt (P : PieceB k b kp ξ₁ ζ₁ β bl bu) {x : ℝ} (hx : 0 ≤ x)
    (h : bu * x ^ 2 < 2 * (1 - cosU x)) : x < ξ₁ := by
  have hk := P.S.kd.hk
  refine P.S.kd.xi_gt ?_
  have a1 := mul_le_mul_of_nonneg_right P.hb2 (sq_nonneg x)
  have a2 := mul_le_mul_of_nonneg_left (cos_le_cosU hx) hk.le
  nlinarith [mul_pos hk (sub_pos.mpr h)]

theorem PieceB.xi_lt (P : PieceB k b kp ξ₁ ζ₁ β bl bu) {x : ℝ} (hx : 0 < x)
    (h : 2 * (1 - cosL x) < bl * x ^ 2) : ξ₁ < x := by
  have hk := P.S.kd.hk
  refine P.S.kd.xi_lt hx ?_
  have a1 := mul_le_mul_of_nonneg_right P.hb1 (sq_nonneg x)
  have a2 := mul_le_mul_of_nonneg_left (cosL_le_cos hx.le) hk.le
  nlinarith [mul_pos hk (sub_pos.mpr h)]

theorem PieceB.zeta_gt (P : PieceB k b kp ξ₁ ζ₁ β bl bu) {x : ℝ} (hx : 0 ≤ x)
    (h : bu * x ^ 2 < 1 / 10 + 2 * (1 - cosU x)) : x < ζ₁ := by
  have hk := P.S.kd.hk
  have hN := P.S.hN
  refine P.S.kd.zeta_gt ?_
  have a1 := mul_le_mul_of_nonneg_right P.hb2 (sq_nonneg x)
  have a2 := mul_le_mul_of_nonneg_left (cos_le_cosU hx) hk.le
  nlinarith [mul_pos hk (sub_pos.mpr h)]

theorem PieceB.zeta_lt (P : PieceB k b kp ξ₁ ζ₁ β bl bu) {x : ℝ} (hx : 0 ≤ x)
    (h : 1 / 10 + 2 * (1 - cosL x) < bl * x ^ 2) : ζ₁ < x := by
  have hk := P.S.kd.hk
  have hN := P.S.hN
  refine P.S.kd.zeta_lt hx ?_
  have a1 := mul_le_mul_of_nonneg_right P.hb1 (sq_nonneg x)
  have a2 := mul_le_mul_of_nonneg_left (cosL_le_cos hx) hk.le
  nlinarith [mul_pos hk (sub_pos.mpr h)]

theorem PieceB.beta_gt (P : PieceB k b kp ξ₁ ζ₁ β bl bu) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (h : 2 * (x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 360) - bl * x ^ 2 < 1 / 10) : x < β := by
  have hk := P.S.kd.hk
  have hN := P.S.hN
  refine P.S.beta_gt_of hx ?_
  have a1 := mul_le_mul_of_nonneg_right P.hb1 (sq_nonneg x)
  have a2 := mul_le_mul_of_nonneg_left (cosh_le_sextic1 hx hx1) hk.le
  nlinarith [mul_pos hk (sub_pos.mpr h)]

theorem PieceB.beta_lt (P : PieceB k b kp ξ₁ ζ₁ β bl bu) {x : ℝ} (hx : 0 ≤ x)
    (h : 1 / 10 < 2 * (x ^ 2 / 2 + x ^ 4 / 24) - bu * x ^ 2) : β < x := by
  have hk := P.S.kd.hk
  have hN := P.S.hN
  refine P.S.beta_lt_of hx ?_
  have a1 := mul_le_mul_of_nonneg_right P.hb2 (sq_nonneg x)
  have a2 := mul_le_mul_of_nonneg_left (cosh_sub_one_ge_quartic x) hk.le
  nlinarith [mul_pos hk (sub_pos.mpr h)]

/-- A frequency `b ω² = c k` is at least `A` if `bu A² ≤ c`. -/
theorem PieceB.freq_ge (P : PieceB k b kp ξ₁ ζ₁ β bl bu) {ω c A : ℝ} (hω : 0 < ω)
    (hω2 : b * ω ^ 2 = c * k) (hA : 0 ≤ A) (h : bu * A ^ 2 ≤ c) : A ≤ ω := by
  have hk := P.S.kd.hk
  by_contra hc
  have hc' : ω < A := not_le.mp hc
  have h1 : ω ^ 2 < A ^ 2 := by nlinarith
  have h2 : b * ω ^ 2 ≤ bu * k * ω ^ 2 := mul_le_mul_of_nonneg_right P.hb2 (sq_nonneg ω)
  have hbu : 0 < bu * k := lt_of_lt_of_le P.S.kd.hb P.hb2
  have h3 : bu * k * ω ^ 2 < bu * k * A ^ 2 := mul_lt_mul_of_pos_left h1 hbu
  have h4 : bu * A ^ 2 * k ≤ c * k := mul_le_mul_of_nonneg_right h hk.le
  nlinarith

/-- A frequency `b ω² = c k` is at most `B` if `c ≤ bl B²`. -/
theorem PieceB.freq_le (P : PieceB k b kp ξ₁ ζ₁ β bl bu) {ω c B : ℝ} (hω : 0 < ω)
    (hω2 : b * ω ^ 2 = c * k) (hB : 0 < B) (hbl : 0 < bl) (h : c ≤ bl * B ^ 2) : ω ≤ B := by
  have hk := P.S.kd.hk
  by_contra hc
  have hc' : B < ω := not_le.mp hc
  have h1 : B ^ 2 < ω ^ 2 := by nlinarith
  have h2 : bl * k * ω ^ 2 ≤ b * ω ^ 2 := mul_le_mul_of_nonneg_right P.hb1 (sq_nonneg ω)
  have h3 : bl * k * B ^ 2 < bl * k * ω ^ 2 := mul_lt_mul_of_pos_left h1 (mul_pos hbl hk)
  have h4 : c * k ≤ bl * B ^ 2 * k := mul_le_mul_of_nonneg_right h hk.le
  nlinarith

/-- **The phase of the wave**: `arctan(ξ₁/β)` between rational points, plus a deviation of at
most `0.079`. -/
theorem PieceB.chi_encl (P : PieceB k b kp ξ₁ ζ₁ β bl bu) {xl xu βl βu tA tB : ℝ}
    (x1 : xl < ξ₁) (x2 : ξ₁ < xu) (b1 : βl < β) (b2 : β < βu) (hxl : 0 ≤ xl) (hβl : 0 < βl)
    (hA0 : 0 ≤ tA) (hA1 : tA ≤ 157 / 100) (hB0 : 0 ≤ tB) (hB1 : tB ≤ 157 / 100)
    (hcA : 0 < cosL tA) (hA : sinU tA * βu ≤ xl * cosL tA)
    (hsB : 0 ≤ sinL tB) (hB : xu * cosU tB ≤ sinL tB * βl) :
    ∃ θ : ℝ, |θ| ≤ 0.079 ∧ waveChi k b kp ξ₁ ζ₁ β = arctan (ξ₁ / β) + θ
      ∧ tA < arctan (ξ₁ / β) ∧ arctan (ξ₁ / β) < tB := by
  obtain ⟨θ, hθ, hχ⟩ := P.S.waveChi_eq
  have hβ := P.S.hβ
  have hξ := P.S.kd.hξ
  have hπ := Real.pi_gt_d2
  refine ⟨θ, hθ, hχ, ?_, ?_⟩
  · have hc0 : 0 < cos tA := lt_of_lt_of_le hcA (cosL_le_cos hA0)
    have hq1 : tan tA < ξ₁ / β := by
      rw [tan_eq_sin_div_cos, div_lt_div_iff₀ hc0 hβ]
      have s1 := sin_le_sinU hA0
      have c1 := cosL_le_cos hA0
      have hs0 : 0 ≤ sin tA := sin_nonneg_of_nonneg_of_le_pi hA0 (by linarith)
      calc sin tA * β ≤ sin tA * βu := mul_le_mul_of_nonneg_left b2.le hs0
        _ ≤ sinU tA * βu := mul_le_mul_of_nonneg_right s1 (by linarith)
        _ ≤ xl * cosL tA := hA
        _ ≤ xl * cos tA := mul_le_mul_of_nonneg_left c1 hxl
        _ < ξ₁ * cos tA := mul_lt_mul_of_pos_right x1 hc0
    have := arctan_strictMono hq1
    rwa [arctan_tan (by linarith) (by linarith)] at this
  · have hc0 : 0 < cos tB := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hq2 : ξ₁ / β < tan tB := by
      rw [tan_eq_sin_div_cos, div_lt_div_iff₀ hβ hc0]
      have s1 := sinL_le_sin hB0
      have c1 := cos_le_cosU hB0
      calc ξ₁ * cos tB < xu * cos tB := mul_lt_mul_of_pos_right x2 hc0
        _ ≤ xu * cosU tB := mul_le_mul_of_nonneg_left c1 (by linarith)
        _ ≤ sinL tB * βl := hB
        _ ≤ sin tB * βl := mul_le_mul_of_nonneg_right s1 hβl.le
        _ ≤ sin tB * β := mul_le_mul_of_nonneg_left b1.le (hsB.trans s1)
    have := arctan_strictMono hq2
    rwa [arctan_tan (by linarith) (by linarith)] at this

end LatticeFracture

/-
# Sharper envelopes for the reduced kernel beyond the near zone

Under `SoftData` (which now only asks `200 k_p ≤ k`), with `s = t²` and `T(s) = Ψ[s, ζ₁², -β²]`:

* `0 ≤ Ψ' ≤ 7.693/k` on `-1/4 ≤ s ≤ 39`, hence by the mean value theorem
  `|T| (s + β²) ≤ 7.693/k` on `81/4 ≤ s ≤ 39` (the old tail bound used `Ψ ≤ s/(0.13 k)` there,
  which loses the cancellation `Ψ(s) - Ψ(c)`);
* for `s ≥ 39` the chain symbol satisfies `G ≤ 0.0585 k`, so `J = b - G ≥ 0.1915 k`;
* the resulting bounds for `T` and `T'` on `s ≥ 81/4`.
-/
import LatticeFracture.WienerHopf.SoftEnv

namespace LatticeFracture

open Set Real

theorem thirtynine_le : (39 : ℝ) ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_d2]

/-- Far from the origin the chain symbol is small: `G(t²) ≤ 0.0585 k` for `t ≥ 6.2`. -/
theorem Gf0_le_far {k t : ℝ} (hk : 0 ≤ k) (ht : 6.2 ≤ t) : Gf0 k (t ^ 2) ≤ 0.0585 * k := by
  have ht0 : 0 < t := by linarith
  have h := Gf0_sq k t
  have key : 1 - cos t ≤ 0.02925 * t ^ 2 := by
    rcases le_total t 8.28 with h1 | h1
    · have hp1 := Real.pi_gt_d4
      have hp2 := Real.pi_lt_d4
      have hc : cos t = cos (t - 2 * π) := by rw [Real.cos_sub_two_pi]
      have h2 := Real.one_sub_sq_div_two_le_cos (x := t - 2 * π)
      have h3 : |t - 2 * π| ≤ 0.2418 * t := by
        rw [abs_le]; constructor <;> linarith
      have h4 : (t - 2 * π) ^ 2 ≤ (0.2418 * t) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [hc]
      nlinarith
    · have := Real.neg_one_le_cos t
      nlinarith
  have h5 : t ^ 2 * Gf0 k (t ^ 2) ≤ t ^ 2 * (0.0585 * k) := by
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left key hk]
  exact le_of_mul_le_mul_left h5 (by positivity)

theorem Gf0_le_far' {k s : ℝ} (hk : 0 ≤ k) (hs : 39 ≤ s) : Gf0 k s ≤ 0.0585 * k := by
  have hs0 : 0 ≤ s := by linarith
  have e : s = Real.sqrt s ^ 2 := (Real.sq_sqrt hs0).symm
  rw [e]
  refine Gf0_le_far hk ?_
  refine Real.le_sqrt_of_sq_le ?_
  norm_num; linarith

/-- `|log(1+x)| ≤ 1.006 |x|` for `|x| ≤ 0.00595`. -/
theorem abs_log_one_add_le2 {x : ℝ} (hx : |x| ≤ 0.00595) :
    |Real.log (1 + x)| ≤ 1.006 * |x| ∧ 0 < 1 + x ∧ 1 / (1 + x) ≤ 1.006 := by
  have h := abs_le.mp hx
  have hpos : 0 < 1 + x := by linarith
  have h1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have h2 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hpos
  have h3 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  have h4 : 1 / (1 + x) ≤ 1.006 := by rw [div_le_iff₀ hpos]; nlinarith
  refine ⟨?_, hpos, h4⟩
  rw [h3] at h2
  rcases le_total 0 x with hx0 | hx0
  · have : 0 ≤ x / (1 + x) := by positivity
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hx0]; linarith
  · have h5 : x * 1.006 ≤ x / (1 + x) := by
      rw [le_div_iff₀ hpos]
      nlinarith [mul_nonneg (neg_nonneg.mpr hx0) (show (0 : ℝ) ≤ 1.006 * (1 + x) - 1 by linarith)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hx0]; linarith

variable {k b kp ξ₁ ζ₁ β : ℝ}

section mid

variable (S : SoftData k b kp ξ₁ ζ₁ β)
include S

/-- `0 ≤ Ψ' ≤ 7.693/k` up to `s = 39`. -/
theorem SoftData.Psi1_range {θ : ℝ} (h1 : -(1 / 4) ≤ θ) (h2 : θ ≤ 39) :
    0 ≤ Psi1 k (ξ₁ ^ 2) θ ∧ Psi1 k (ξ₁ ^ 2) θ ≤ 7.693 / k := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have ha := S.xi_sq_le
  have h39 := thirtynine_le
  have h0 : 0 ≤ Psi1 k (ξ₁ ^ 2) θ :=
    Psi1_nonneg hk.le (hpos θ) (by linarith) (by linarith)
  refine ⟨h0, ?_⟩
  rcases le_total θ (81 / 4) with h | h
  · have hφ : (0 : ℝ) < 0.01969 * k := by positivity
    have h3 := Psi1_abs_le hk.le hφ (S.Phi0_low h)
      (show -(1 / 4) ≤ ξ₁ ^ 2 by nlinarith [sq_nonneg ξ₁]) h1
    have h4 := M1c_soft hk
    have h5 : (7.32 : ℝ) / k ≤ 7.693 / k := div_le_div_of_nonneg_right (by norm_num) hk.le
    exact (le_abs_self _).trans (h3.trans (h4.trans h5))
  · obtain ⟨hJ, -, hP0, -⟩ := S.tail_Psi h
    have e := S.Psi1_mul θ
    have hG := Gf1_nonpos hk.le (show θ ≤ 4 * π ^ 2 by linarith)
    have h3 : Psi0 k (ξ₁ ^ 2) θ * Gf1 k θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP0 hG
    have h4 : Psi1 k (ξ₁ ^ 2) θ * (0.13 * k) ≤ Psi1 k (ξ₁ ^ 2) θ * (b - Gf0 k θ) :=
      mul_le_mul_of_nonneg_left hJ h0
    rw [le_div_iff₀ hk]
    linarith

/-- The denominator beyond the near zone, with an adjustable constant. -/
theorem SoftData.den_gen {s X : ℝ} (hs : 81 / 4 ≤ s) (hX : 0 ≤ X)
    (h : 16.02 * (s + X) ≤ X * s) :
    0 < (s - ζ₁ ^ 2) * (s + β ^ 2) ∧ s ^ 3 ≤ (s - ζ₁ ^ 2) * (s + β ^ 2) * (s + X) := by
  have hc := S.zeta_sq_le
  have hc0 : 0 ≤ ζ₁ ^ 2 := sq_nonneg _
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg _
  have h1 : 0 < s - ζ₁ ^ 2 := by linarith
  have h2 : s ^ 2 ≤ (s - ζ₁ ^ 2) * (s + X) := by
    nlinarith [mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ s + X by linarith)]
  refine ⟨by positivity, ?_⟩
  have h3 : s * s ^ 2 ≤ (s + β ^ 2) * ((s - ζ₁ ^ 2) * (s + X)) :=
    mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  nlinarith

/-- Middle zone: `|T| (s + β²) ≤ 7.693/k`. -/
theorem SoftData.mid_T {s : ℝ} (hs1 : 81 / 4 ≤ s) (hs2 : s ≤ 39) :
    |Tk k ξ₁ ζ₁ β s| * (s + β ^ 2) ≤ 7.693 / k := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have hc := S.zeta_sq_le
  have hc0 : 0 ≤ ζ₁ ^ 2 := sq_nonneg _
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg _
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  have hcs : ζ₁ ^ 2 < s := by linarith
  obtain ⟨θ, hθ, hθe⟩ := exists_hasDerivAt_eq_slope (Psi0 k (ξ₁ ^ 2)) (Psi1 k (ξ₁ ^ 2)) hcs
    (fun x _ => (Psi0_hasDerivAt hpos x).continuousAt.continuousWithinAt)
    (fun x _ => Psi0_hasDerivAt hpos x)
  obtain ⟨r0, r1⟩ := S.Psi1_range (θ := θ) (by linarith [hθ.1]) (by linarith [hθ.2])
  have hsc : 0 < s - ζ₁ ^ 2 := by linarith
  have e1 : Psi0 k (ξ₁ ^ 2) s - Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2)
      = Psi1 k (ξ₁ ^ 2) θ * (s - ζ₁ ^ 2) := by
    rw [hθe]; field_simp
  have id := S.Tk_mul s
  have e2 : Tk k ξ₁ ζ₁ β s * (s + β ^ 2) * (s - ζ₁ ^ 2)
      = (Psi1 k (ξ₁ ^ 2) θ - Dc k ξ₁ ζ₁ β) * (s - ζ₁ ^ 2) := by
    linear_combination id + e1
  have e3 : Tk k ξ₁ ζ₁ β s * (s + β ^ 2) = Psi1 k (ξ₁ ^ 2) θ - Dc k ξ₁ ζ₁ β :=
    mul_right_cancel₀ hsc.ne' e2
  have h73 : (7.32 : ℝ) / k ≤ 7.693 / k := div_le_div_of_nonneg_right (by norm_num) hk.le
  rw [← abs_of_pos (show 0 < s + β ^ 2 by linarith), ← abs_mul, e3, abs_le]
  constructor <;> linarith

/-- Middle zone: `|T'| (s - c)(s + β²) ≤ 23.079/k`. -/
theorem SoftData.mid_T1 {s : ℝ} (hs1 : 81 / 4 ≤ s) (hs2 : s ≤ 39) :
    |Tk1 k ξ₁ ζ₁ β s| * ((s - ζ₁ ^ 2) * (s + β ^ 2)) ≤ 23.079 / k := by
  have hk := S.kd.hk
  have hc := S.zeta_sq_le
  have hc0 : 0 ≤ ζ₁ ^ 2 := sq_nonneg _
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg _
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  obtain ⟨r0, r1⟩ := S.Psi1_range (θ := s) (by linarith) hs2
  have hT := S.mid_T hs1 hs2
  have id := S.Tk1_mul s
  have hX : 0 < (s - ζ₁ ^ 2) * (s + β ^ 2) :=
    mul_pos (by linarith) (by linarith)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 2 * s - ζ₁ ^ 2 + β ^ 2 := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have hw1 : w ≤ 2 * (s + β ^ 2) := by rw [hw]; linarith
  rw [← hw] at id
  have a1 : |Tk k ξ₁ ζ₁ β s * w| ≤ 15.386 / k := by
    rw [abs_mul, abs_of_nonneg hw0]
    calc |Tk k ξ₁ ζ₁ β s| * w ≤ |Tk k ξ₁ ζ₁ β s| * (2 * (s + β ^ 2)) :=
          mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
      _ = 2 * (|Tk k ξ₁ ζ₁ β s| * (s + β ^ 2)) := by ring
      _ ≤ 2 * (7.693 / k) := by linarith
      _ = 15.386 / k := by ring
  have h73 : (7.32 : ℝ) / k ≤ 7.693 / k := div_le_div_of_nonneg_right (by norm_num) hk.le
  have a2 : |Psi1 k (ξ₁ ^ 2) s - Dc k ξ₁ ζ₁ β| ≤ 7.693 / k := by
    rw [abs_le]; constructor <;> linarith
  rw [← abs_of_pos hX, ← abs_mul]
  have e : Tk1 k ξ₁ ζ₁ β s * ((s - ζ₁ ^ 2) * (s + β ^ 2))
      = Psi1 k (ξ₁ ^ 2) s - Dc k ξ₁ ζ₁ β - Tk k ξ₁ ζ₁ β s * w := by linarith
  rw [e]
  have a3 := abs_sub (Psi1 k (ξ₁ ^ 2) s - Dc k ξ₁ ζ₁ β) (Tk k ξ₁ ζ₁ β s * w)
  have e5 : (23.079 : ℝ) / k = 7.693 / k + 15.386 / k := by ring
  rw [e5]; linarith

/-- Far zone: `J ≥ 0.1915 k` and `0 ≤ Ψ ≤ 5.222 s / k`. -/
theorem SoftData.far_Psi {s : ℝ} (hs : 39 ≤ s) :
    0.1915 * k ≤ b - Gf0 k s ∧ 0 ≤ Psi0 k (ξ₁ ^ 2) s ∧ Psi0 k (ξ₁ ^ 2) s ≤ 5.222 * s / k := by
  have hk := S.kd.hk
  have h1 := Gf0_le_far' hk.le hs
  have hJ : 0.1915 * k ≤ b - Gf0 k s := by linarith [S.hb4]
  obtain ⟨-, hP, h0, -⟩ := S.tail_Psi (s := s) (by linarith)
  refine ⟨hJ, h0, ?_⟩
  have h2 : Psi0 k (ξ₁ ^ 2) s * (0.1915 * k) ≤ Psi0 k (ξ₁ ^ 2) s * (b - Gf0 k s) :=
    mul_le_mul_of_nonneg_left hJ h0
  rw [le_div_iff₀ hk]
  nlinarith [sq_nonneg ξ₁]

/-- Far zone: `|T| (s - c)(s + β²) ≤ (7.32 s + 50.8)/k`. -/
theorem SoftData.far_T {s : ℝ} (hs : 39 ≤ s) :
    |Tk k ξ₁ ζ₁ β s| * ((s - ζ₁ ^ 2) * (s + β ^ 2)) ≤ (7.32 * s + 50.8) / k := by
  have hk := S.kd.hk
  obtain ⟨hJ, hP0, hP1⟩ := S.far_Psi hs
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  obtain ⟨hC0, hC1⟩ := S.Psi0_c_bounds
  have hc := S.zeta_sq_le
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg _
  have hX : 0 < (s - ζ₁ ^ 2) * (s + β ^ 2) := mul_pos (by linarith) (by linarith)
  have id := S.Tk_mul s
  have hs0 : 0 < s := by linarith
  have hc0 : 0 ≤ ζ₁ ^ 2 := sq_nonneg _
  have u1 : 5.222 * s / k ≤ (7.32 * s + 50.8) / k :=
    div_le_div_of_nonneg_right (by linarith) hk.le
  have u2 : Dc k ξ₁ ζ₁ β * s ≤ 7.32 * s / k := by
    have := mul_le_mul_of_nonneg_right hD1 hs0.le
    calc Dc k ξ₁ ζ₁ β * s ≤ 7.32 / k * s := this
      _ = 7.32 * s / k := by ring
  have u3 : 7.32 * s / k + 50.8 / k = (7.32 * s + 50.8) / k := by ring
  have hcD : 0 ≤ ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β := mul_nonneg hc0 hD0
  have hDs : 0 ≤ Dc k ξ₁ ζ₁ β * s := mul_nonneg hD0 hs0.le
  rw [← abs_of_pos hX, ← abs_mul, id, abs_le]
  constructor <;> linarith

/-- Beyond the near zone: `|T| ≤ (7.693 s + 50.8)(s + 27.2)/(k s³)`. -/
theorem SoftData.tail2_T {s : ℝ} (hs : 81 / 4 ≤ s) :
    |Tk k ξ₁ ζ₁ β s| ≤ (7.693 * s + 50.8) * (s + 27.2) / (k * s ^ 3) := by
  have hk := S.kd.hk
  have hs0 : 0 < s := by linarith
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg _
  rw [le_div_iff₀ (by positivity)]
  rcases le_total s 39 with h | h
  · have h1 := S.mid_T hs h
    have h2 : |Tk k ξ₁ ζ₁ β s| * s ≤ 7.693 / k :=
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans h1
    calc |Tk k ξ₁ ζ₁ β s| * (k * s ^ 3) = |Tk k ξ₁ ζ₁ β s| * s * (k * s ^ 2) := by ring
      _ ≤ 7.693 / k * (k * s ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 7.693 * s ^ 2 := by field_simp
      _ ≤ (7.693 * s + 50.8) * (s + 27.2) := by nlinarith
  · obtain ⟨hX, hX3⟩ := S.den_gen (s := s) (X := 27.2) (by linarith) (by norm_num) (by linarith)
    have hB := S.far_T h
    calc |Tk k ξ₁ ζ₁ β s| * (k * s ^ 3)
        ≤ |Tk k ξ₁ ζ₁ β s| * (k * ((s - ζ₁ ^ 2) * (s + β ^ 2) * (s + 27.2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX3 hk.le) (abs_nonneg _)
      _ = |Tk k ξ₁ ζ₁ β s| * ((s - ζ₁ ^ 2) * (s + β ^ 2)) * (k * (s + 27.2)) := by ring
      _ ≤ (7.32 * s + 50.8) / k * (k * (s + 27.2)) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (7.32 * s + 50.8) * (s + 27.2) := by field_simp
      _ ≤ (7.693 * s + 50.8) * (s + 27.2) := by nlinarith

/-- Everywhere on the real axis `|T| ≤ 1.19/k`. -/
theorem SoftData.T_abs_le {s : ℝ} (hs : -(1 / 4) ≤ s) : |Tk k ξ₁ ζ₁ β s| ≤ 1.19 / k := by
  have hk := S.kd.hk
  rcases le_total s (81 / 4) with h | h
  · exact (S.near hs h).1.trans (div_le_div_of_nonneg_right (by norm_num) hk.le)
  · refine (S.tail2_T h).trans ?_
    have hs0 : 0 < s := by linarith
    rw [div_le_div_iff₀ (by positivity) hk]
    have hd : 0 ≤ s - 81 / 4 := by linarith
    have : (7.693 * s + 50.8) * (s + 27.2) ≤ 1.19 * s ^ 3 := by
      nlinarith [mul_nonneg hd hd, mul_nonneg (mul_nonneg hd hd) hd]
    nlinarith

/-- Far zone bound for `Ψ'`. -/
theorem SoftData.far_Psi1 {t : ℝ} (ht : 9 / 2 ≤ t) (hs : 39 ≤ t ^ 2) :
    |Psi1 k (ξ₁ ^ 2) (t ^ 2)| ≤ (5.222 + 78.78 / t) / k := by
  have hk := S.kd.hk
  have ht0 : 0 < t := by linarith
  obtain ⟨hJ, hP0, hP1⟩ := S.far_Psi hs
  have hG := Gf1_tail hk.le ht
  have e := S.Psi1_mul (t ^ 2)
  have hJ0 : 0 < b - Gf0 k (t ^ 2) := by linarith [mul_pos (by norm_num : (0 : ℝ) < 0.1915) hk]
  have h1 : |Psi1 k (ξ₁ ^ 2) (t ^ 2)| * (b - Gf0 k (t ^ 2)) ≤ 1 + 15.086 / t := by
    rw [← abs_of_pos hJ0, ← abs_mul, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hP0]
    have h2 : Psi0 k (ξ₁ ^ 2) (t ^ 2) * |Gf1 k (t ^ 2)|
        ≤ 5.222 * t ^ 2 / k * (26 / 9 * k / t ^ 3) :=
      mul_le_mul hP1 hG (abs_nonneg _) (by positivity)
    have e2 : 5.222 * t ^ 2 / k * (26 / 9 * k / t ^ 3) = (5.222 * (26 / 9)) / t := by
      field_simp
    have h3 : (5.222 * (26 / 9) : ℝ) / t ≤ 15.086 / t :=
      div_le_div_of_nonneg_right (by norm_num) ht0.le
    linarith
  have h4 : |Psi1 k (ξ₁ ^ 2) (t ^ 2)| * (0.1915 * k) ≤ 1 + 15.086 / t :=
    (mul_le_mul_of_nonneg_left hJ (abs_nonneg _)).trans h1
  rw [le_div_iff₀ hk]
  have h5 : (0 : ℝ) ≤ 1 / t := by positivity
  have e3 : (15.086 : ℝ) / t = 15.086 * (1 / t) := by ring
  have e4 : (78.78 : ℝ) / t = 78.78 * (1 / t) := by ring
  rw [e3] at h4
  rw [e4]
  nlinarith

/-- Far zone bound for `T'`. -/
theorem SoftData.far_T1 {t : ℝ} (ht : 9 / 2 ≤ t) (hs : 39 ≤ t ^ 2) :
    |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2))
      ≤ (27.182 + 78.78 / t + 499.808 / t ^ 2 + 2763.52 / t ^ 4) / k := by
  have hk := S.kd.hk
  have ht0 : 0 < t := by linarith
  have hs0 : (0 : ℝ) < t ^ 2 := by positivity
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  have hT := S.far_T hs
  have hP := S.far_Psi1 ht hs
  have id := S.Tk1_mul (t ^ 2)
  have hc := S.zeta_sq_le
  have hc0 : 0 ≤ ζ₁ ^ 2 := sq_nonneg _
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg _
  have hX : 0 < (t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2) := mul_pos (by linarith) (by linarith)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 2 * t ^ 2 - ζ₁ ^ 2 + β ^ 2 := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have hw1 : w ≤ 2 * (t ^ 2 + β ^ 2) := by rw [hw]; linarith
  rw [← hw] at id
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = t ^ 2 := ⟨_, rfl⟩
  rw [← hsd] at hT hs hs0 hX hw1 id ⊢
  have h2 : s ^ 2 ≤ (s - ζ₁ ^ 2) * (s + 27.2) := by
    nlinarith [mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ s + 27.2 by linarith)]
  have a0 : |Tk k ξ₁ ζ₁ β s| * (s + β ^ 2) * s ^ 2 ≤ (7.32 * s + 50.8) / k * (s + 27.2) := by
    calc |Tk k ξ₁ ζ₁ β s| * (s + β ^ 2) * s ^ 2
        ≤ |Tk k ξ₁ ζ₁ β s| * (s + β ^ 2) * ((s - ζ₁ ^ 2) * (s + 27.2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = |Tk k ξ₁ ζ₁ β s| * ((s - ζ₁ ^ 2) * (s + β ^ 2)) * (s + 27.2) := by ring
      _ ≤ (7.32 * s + 50.8) / k * (s + 27.2) := mul_le_mul_of_nonneg_right hT (by linarith)
  have a0' : |Tk k ξ₁ ζ₁ β s| * (s + β ^ 2) ≤ (7.32 * s + 50.8) / k * (s + 27.2) / s ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact a0
  have a1 : |Tk k ξ₁ ζ₁ β s * w| ≤ (14.64 + 499.808 / s + 2763.52 / s ^ 2) / k := by
    rw [abs_mul, abs_of_nonneg hw0]
    calc |Tk k ξ₁ ζ₁ β s| * w ≤ |Tk k ξ₁ ζ₁ β s| * (2 * (s + β ^ 2)) :=
          mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
      _ = 2 * (|Tk k ξ₁ ζ₁ β s| * (s + β ^ 2)) := by ring
      _ ≤ 2 * ((7.32 * s + 50.8) / k * (s + 27.2) / s ^ 2) := by linarith
      _ = (14.64 + 499.808 / s + 2763.52 / s ^ 2) / k := by field_simp; ring
  have a2 : |Dc k ξ₁ ζ₁ β| ≤ 7.32 / k := by rw [abs_of_nonneg hD0]; exact hD1
  rw [← abs_of_pos hX, ← abs_mul]
  have e : Tk1 k ξ₁ ζ₁ β s * ((s - ζ₁ ^ 2) * (s + β ^ 2))
      = Psi1 k (ξ₁ ^ 2) s - Dc k ξ₁ ζ₁ β - Tk k ξ₁ ζ₁ β s * w := by linarith
  rw [e]
  have a3 := abs_sub (Psi1 k (ξ₁ ^ 2) s - Dc k ξ₁ ζ₁ β) (Tk k ξ₁ ζ₁ β s * w)
  have a4 := abs_sub (Psi1 k (ξ₁ ^ 2) s) (Dc k ξ₁ ζ₁ β)
  have e5 : (27.182 + 78.78 / t + 499.808 / s + 2763.52 / t ^ 4) / k
      = (5.222 + 78.78 / t) / k + 7.32 / k + (14.64 + 499.808 / s + 2763.52 / s ^ 2) / k := by
    rw [hsd]; field_simp; ring
  rw [e5]
  rw [← hsd] at hP
  linarith

/-- Beyond the near zone: the bound for `2 t T'(t²)` as a sum of inverse powers. -/
theorem SoftData.tail2_T1 {t : ℝ} (ht : 9 / 2 ≤ t) :
    |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t)
      ≤ (54.364 / t ^ 3 + 157.56 / t ^ 4 + 3554.166 / t ^ 5 + 4285.632 / t ^ 6
          + 32716.5952 / t ^ 7 + 150335.488 / t ^ 9) / k := by
  have hk := S.kd.hk
  have ht0 : 0 < t := by linarith
  have hs : (81 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
  have hs0 : (0 : ℝ) < t ^ 2 := by positivity
  rcases le_total (t ^ 2) 39 with h | h
  · obtain ⟨hX, hX3⟩ := S.den_gen (s := t ^ 2) (X := 77) hs (by norm_num) (by linarith)
    have h1 := S.mid_T1 hs h
    have key : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3 ≤ 23.079 / k * (t ^ 2 + 77) := by
      calc |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3
          ≤ |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2) * (t ^ 2 + 77)) :=
            mul_le_mul_of_nonneg_left hX3 (abs_nonneg _)
        _ = |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2)) * (t ^ 2 + 77) := by
            ring
        _ ≤ 23.079 / k * (t ^ 2 + 77) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have k2 : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t) ≤ 23.079 / k * (t ^ 2 + 77) * (2 * t) / (t ^ 2) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t) * (t ^ 2) ^ 3
          = |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3 * (2 * t) := by ring
        _ ≤ 23.079 / k * (t ^ 2 + 77) * (2 * t) := mul_le_mul_of_nonneg_right key (by positivity)
    refine k2.trans ?_
    have e : (54.364 / t ^ 3 + 157.56 / t ^ 4 + 3554.166 / t ^ 5 + 4285.632 / t ^ 6
          + 32716.5952 / t ^ 7 + 150335.488 / t ^ 9) / k
        = 23.079 / k * (t ^ 2 + 77) * (2 * t) / (t ^ 2) ^ 3
          + (8.206 / t ^ 3 + 157.56 / t ^ 4 + 4285.632 / t ^ 6
            + 32716.5952 / t ^ 7 + 150335.488 / t ^ 9) / k := by
      field_simp; ring
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨hX, hX3⟩ := S.den_gen (s := t ^ 2) (X := 27.2) hs (by norm_num) (by linarith)
    have h1 := S.far_T1 ht h
    obtain ⟨B, hB⟩ : ∃ B : ℝ,
        B = (27.182 + 78.78 / t + 499.808 / t ^ 2 + 2763.52 / t ^ 4) / k := ⟨_, rfl⟩
    rw [← hB] at h1
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have key : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3 ≤ B * (t ^ 2 + 27.2) := by
      calc |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3
          ≤ |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2) * (t ^ 2 + 27.2)) :=
            mul_le_mul_of_nonneg_left hX3 (abs_nonneg _)
        _ = |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2)) * (t ^ 2 + 27.2) := by
            ring
        _ ≤ B * (t ^ 2 + 27.2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have k2 : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t) ≤ B * (t ^ 2 + 27.2) * (2 * t) / (t ^ 2) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (2 * t) * (t ^ 2) ^ 3
          = |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3 * (2 * t) := by ring
        _ ≤ B * (t ^ 2 + 27.2) * (2 * t) := mul_le_mul_of_nonneg_right key (by positivity)
    refine k2.trans ?_
    have e : (54.364 / t ^ 3 + 157.56 / t ^ 4 + 3554.166 / t ^ 5 + 4285.632 / t ^ 6
          + 32716.5952 / t ^ 7 + 150335.488 / t ^ 9) / k
        = B * (t ^ 2 + 27.2) * (2 * t) / (t ^ 2) ^ 3 + 1075.8492 / t ^ 5 / k := by
      rw [hB]; field_simp; ring
    rw [e]
    exact le_add_of_nonneg_right (by positivity)

end mid

end LatticeFracture

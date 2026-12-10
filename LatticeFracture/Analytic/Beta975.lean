/-
# The decay rate ahead of the tip and the phase on `0.974 ≤ w/c ≤ 0.976`

`β` is the positive root of `2k(cosh x - 1) - b x² = k_p`; the left side is increasing.
On the interval: `0.90 < β < 0.921`, and the phase of the wave lies in `(0.611, 0.802)`.
-/
import LatticeFracture.Analytic.Phase
import LatticeFracture.Analytic.Piece975
import LatticeFracture.WienerHopf.SoftBounds
import LatticeFracture.WienerHopf.WeakFactor

namespace LatticeFracture

open Set Real

variable {k b kp ξ₁ ζ₁ β : ℝ}

theorem sinh_le_cubic1 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : sinh x ≤ x + x ^ 3 / 3 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y + y ^ 3 / 3 - sinh y)
      (1 + 3 * y ^ 2 / 3 - cosh y) y := fun y => by
    have h1 := ((hasDerivAt_id' y).add ((hasDerivAt_pow 3 y).div_const 3)).sub (hasDerivAt_sinh y)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := 1) hd (by simp) (fun y hy hy1 => by
    have := cosh_sub_one_le_sq (x := y) (by rw [abs_of_pos hy]; exact hy1.le); linarith) hx hx1
  linarith

theorem cosh_le_quartic1 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    cosh x - 1 ≤ x ^ 2 / 2 + x ^ 4 / 12 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ 2 / 2 + y ^ 4 / 12 - (cosh y - 1))
      (2 * y / 2 + 4 * y ^ 3 / 12 - sinh y) y := fun y => by
    have h1 := (((hasDerivAt_pow 2 y).div_const 2).add ((hasDerivAt_pow 4 y).div_const 12)).sub
      ((hasDerivAt_cosh y).sub_const 1)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := 1) hd (by simp) (fun y hy hy1 => by
    have := sinh_le_cubic1 hy.le hy1.le; linarith) hx hx1
  linarith

theorem sinh_le_quintic1 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    sinh x ≤ x + x ^ 3 / 6 + x ^ 5 / 60 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y + y ^ 3 / 6 + y ^ 5 / 60 - sinh y)
      (1 + 3 * y ^ 2 / 6 + 5 * y ^ 4 / 60 - cosh y) y := fun y => by
    have h1 := (((hasDerivAt_id' y).add ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 60)).sub (hasDerivAt_sinh y)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := 1) hd (by simp) (fun y hy hy1 => by
    have := cosh_le_quartic1 hy.le hy1.le; linarith) hx hx1
  linarith

theorem cosh_le_sextic1 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    cosh x - 1 ≤ x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 360 := by
  have hd : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 360 - (cosh y - 1))
      (2 * y / 2 + 4 * y ^ 3 / 24 + 6 * y ^ 5 / 360 - sinh y) y := fun y => by
    have h1 := ((((hasDerivAt_pow 2 y).div_const 2).add ((hasDerivAt_pow 4 y).div_const 24)).add
      ((hasDerivAt_pow 6 y).div_const 360)).sub ((hasDerivAt_cosh y).sub_const 1)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := 1) hd (by simp) (fun y hy hy1 => by
    have := sinh_le_quintic1 hy.le hy1.le; linarith) hx hx1
  linarith

/-- The dispersion function ahead of the tip is increasing. -/
theorem glue_disp_strictMono (hk : 0 < k) (hbk : b < k) :
    StrictMonoOn (fun x : ℝ => 2 * k * (cosh x - 1) - b * x ^ 2) (Ici 0) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * k * (cosh x - 1) - b * x ^ 2)
      (2 * k * sinh x - b * (2 * x)) x := fun x => by
    have h1 := (((hasDerivAt_cosh x).sub_const 1).const_mul (2 * k)).sub
      ((hasDerivAt_pow 2 x).const_mul b)
    exact h1.congr_deriv (by norm_num)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hd x).deriv]
  have hs : x ≤ sinh x := self_le_sinh_iff.mpr (le_of_lt hx)
  have hx' : (0 : ℝ) < x := hx
  nlinarith

theorem SupKData.beta_lt_of (S : SupKData k b kp ξ₁ ζ₁ β) {x : ℝ} (hx : 0 ≤ x)
    (h : kp < 2 * k * (cosh x - 1) - b * x ^ 2) : β < x := by
  by_contra hc
  have hle : x ≤ β := not_lt.mp hc
  have hm := (glue_disp_strictMono S.kd.hk S.kd.hbk).monotoneOn (mem_Ici.mpr hx)
    (mem_Ici.mpr S.hβ.le) hle
  have hr := S.root
  linarith

theorem SupKData.beta_gt_of (S : SupKData k b kp ξ₁ ζ₁ β) {x : ℝ} (hx : 0 ≤ x)
    (h : 2 * k * (cosh x - 1) - b * x ^ 2 < kp) : x < β := by
  by_contra hc
  have hle : β ≤ x := not_lt.mp hc
  have hm := (glue_disp_strictMono S.kd.hk S.kd.hbk).monotoneOn (mem_Ici.mpr S.hβ.le)
    (mem_Ici.mpr hx) hle
  have hr := S.root
  linarith

theorem Piece975.beta_bounds (P : Piece975 k b kp ξ₁ ζ₁ β) :
    90 / 100 < β ∧ β < 921 / 1000 := by
  have hk := P.S.kd.hk
  have hN := P.S.hN
  have h1 := P.hb1
  have h2 := P.hb2
  constructor
  · refine P.S.beta_gt_of (by norm_num) ?_
    have hc := cosh_le_sextic1 (x := 90 / 100) (by norm_num) (by norm_num)
    norm_num at hc ⊢
    nlinarith
  · refine P.S.beta_lt_of (by norm_num) ?_
    have hc := cosh_sub_one_ge_quartic (921 / 1000)
    norm_num at hc ⊢
    nlinarith

/-- **The phase of the wave on the interval.** -/
theorem Piece975.chi_bounds (P : Piece975 k b kp ξ₁ ζ₁ β) :
    611 / 1000 < waveChi k b kp ξ₁ ζ₁ β ∧ waveChi k b kp ξ₁ ζ₁ β < 802 / 1000 := by
  obtain ⟨θ, hθ, hχ⟩ := P.S.waveChi_eq
  obtain ⟨b1, b2⟩ := P.beta_bounds
  have x1 := P.xi_gt
  have x2 := P.xi_lt
  have hβ := P.S.hβ
  have hθ' := abs_le.mp hθ
  norm_num at hθ'
  have hπ := Real.pi_gt_three
  -- arctan (ξ₁/β) between 0.6905 and 0.7225
  have hq1 : tan (6905 / 10000) < ξ₁ / β := by
    have hc := cos_ge_sextic (x := 6905 / 10000) (by norm_num)
    have hs := sin_le_nonic (x := 6905 / 10000) (by norm_num)
    have hc0 : 0 < cos (6905 / 10000) := by norm_num at hc; linarith
    rw [tan_eq_sin_div_cos, div_lt_div_iff₀ hc0 hβ]
    norm_num at hc hs
    nlinarith
  have hq2 : ξ₁ / β < tan (7225 / 10000) := by
    have hc := cos_le_octic (x := 7225 / 10000) (by norm_num)
    have hs := sin_ge_septic (x := 7225 / 10000) (by norm_num)
    have hc0 : 0 < cos (7225 / 10000) :=
      cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [tan_eq_sin_div_cos, div_lt_div_iff₀ hβ hc0]
    norm_num at hc hs
    nlinarith
  have a1 : 6905 / 10000 < arctan (ξ₁ / β) := by
    have := arctan_strictMono hq1
    rwa [arctan_tan (by linarith) (by linarith)] at this
  have a2 : arctan (ξ₁ / β) < 7225 / 10000 := by
    have := arctan_strictMono hq2
    rwa [arctan_tan (by linarith) (by linarith)] at this
  rw [hχ]
  constructor <;> linarith

end LatticeFracture

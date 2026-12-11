/-
# Sharp near-zone bounds of the kernel factor for glue `k/10`

Lower bounds of `Φ` on the zones `s ≤ 5.29` and `s ≤ 10.24`, and bounds of `T = Ψ[s, ζ₁², -β²]`
and `T'` from the node formula (`RecipDiff`): only the values of `Φ` at the three nodes enter,
and the two fixed nodes lie in the first zone, where `Φ ≥ 0.0611 k`.
-/
import LatticeFracture.WienerHopf.SupTail
import LatticeFracture.WienerHopf.RecipDiff

namespace LatticeFracture

open Set Real

/-- **Lower bound for `Φ`** on `s, a ≤ Uu` from the values of `cq 2`, `cq 1` at `Uu/4`. -/
theorem Phi0_geU {k a s Uu γ π₀ : ℝ} (hk : 0 ≤ k) (hU : Uu / 4 ≤ π ^ 2) (hγ0 : 0 ≤ γ)
    (hγ : 2 * γ ≤ cq 2 (Uu / 4)) (hπ0 : 0 ≤ π₀) (hπ : π₀ ≤ -2 * cq 1 (Uu / 4))
    (ha : a ≤ Uu) (hs : s ≤ Uu) : k * (γ * (Pf a + π₀)) ≤ Phi0 k a s := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun y => -(cq 2 (y / 4) / 2) := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]; exact ((cqs_continuous 2).div_const 2).neg
  have hPd : ∀ y, HasDerivAt Pf (g y) y := fun y => by rw [hg]; exact Pf_hasDerivAt y
  have hgle : ∀ y ∈ uIcc a s, g y ≤ -γ := by
    intro y hy
    have hy' : y ≤ Uu := uIcc_sub_Iic ha hs hy
    have h1 := cq_two_antitone (show y / 4 ≤ Uu / 4 by linarith) hU
    rw [hg]; simp only; linarith
  have hS : slopeInt 0 g a s ≤ -γ := by
    have := slopeInt_le 0 hgc hgle
    simpa using this
  have hP : ∀ {y : ℝ}, y ≤ Uu → π₀ ≤ Pf y := fun {y} hy => by
    have h1 := cq_one_monotone (show y / 4 ≤ Uu / 4 by linarith) hU
    unfold Pf
    linarith
  have hPs := hP hs
  have hPa := hP ha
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
  have h3 : 0 ≤ k * (Pf a + Pf s) := mul_nonneg hk (by linarith)
  have h4 : k * (Pf a + Pf s) * γ ≤ k * (Pf a + Pf s) * (-slopeInt 0 g a s) :=
    mul_le_mul_of_nonneg_left (by linarith) h3
  have h5 : 0 ≤ k * γ * (Pf s - π₀) := mul_nonneg (mul_nonneg hk hγ0) (by linarith)
  nlinarith

/-! ### Values at `1.15²` and `1.6²` -/

theorem cq_vals_a : (0.0722 : ℝ) ≤ cq 2 (529 / 400) ∧ (0.7936 : ℝ) ≤ -2 * cq 1 (529 / 400)
    ∧ -2 * cq 1 (529 / 400) ≤ 0.87 := by
  have h2 := cq_two_sq (23 / 20)
  have h1 := cq_one_sq (23 / 20)
  have hs := sin_ge_septic (x := 23 / 20) (by norm_num)
  have hc := cos_le_quartic (x := 23 / 20) (by norm_num)
  have hs1 := sin_le_one (23 / 20)
  rw [show ((23 : ℝ) / 20) ^ 2 = 529 / 400 by norm_num] at h1 h2
  norm_num at hs hc h1 h2
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem cq_vals_b : (0.0616 : ℝ) ≤ cq 2 (64 / 25) ∧ (0.6246 : ℝ) ≤ -2 * cq 1 (64 / 25) := by
  have h2 := cq_two_sq (8 / 5)
  have h1 := cq_one_sq (8 / 5)
  have hs := sin_ge_septic (x := 8 / 5) (by norm_num)
  have hc := cos_le_quartic (x := 8 / 5) (by norm_num)
  rw [show ((8 : ℝ) / 5) ^ 2 = 64 / 25 by norm_num] at h1 h2
  norm_num at hs hc h1 h2
  refine ⟨by nlinarith, by nlinarith⟩

theorem four_le_pi_sq : (4 : ℝ) ≤ π ^ 2 := by
  have := pi_gt_three
  nlinarith

/-! ### Numeric form of the node bounds -/

theorem node_num0 {k E fs fn C : ℝ} (hk : 0 < k) (hE0 : 0 ≤ E) (hE : E ≤ 1.101) (hfs : 0 < fs)
    (hfn : 0 < fn)
    (hC : (1.101 : ℝ) ^ 2 * (1 / 360 ^ 2 / (fs * fn ^ 2)) + 1.101 * (1 / 20160 / (fs * fn)) ≤ C) :
    (E * k / 360) ^ 2 / (fs * k * (fn * k) ^ 2) + (E * k / 20160) / (fs * k * (fn * k))
      ≤ C / k := by
  have e : (E * k / 360) ^ 2 / (fs * k * (fn * k) ^ 2) + (E * k / 20160) / (fs * k * (fn * k))
      = (E ^ 2 * (1 / 360 ^ 2 / (fs * fn ^ 2)) + E * (1 / 20160 / (fs * fn))) / k := by
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hk.le
  have h2 : E ^ 2 ≤ 1.101 ^ 2 := pow_le_pow_left₀ hE0 hE 2
  have b1 := mul_le_mul_of_nonneg_right h2
    (show (0 : ℝ) ≤ 1 / 360 ^ 2 / (fs * fn ^ 2) by positivity)
  have b2 := mul_le_mul_of_nonneg_right hE (show (0 : ℝ) ≤ 1 / 20160 / (fs * fn) by positivity)
  linarith

theorem node_num1 {k E fs fn C : ℝ} (hk : 0 < k) (hE0 : 0 ≤ E) (hE : E ≤ 1.101) (hfs : 0 < fs)
    (hfn : 0 < fn)
    (hC : (1.101 : ℝ) ^ 2 * (1 / (360 * 20160) / (fs * fn ^ 2))
      + 1.101 * (1 / 1814400 / (fs * fn))
      + 1.101 ^ 3 * (1 / 360 ^ 3 / (fs ^ 2 * fn ^ 2))
      + 1.101 ^ 2 * (1 / (360 * 20160) / (fs ^ 2 * fn)) ≤ C) :
    (E * k / 360) * (E * k / 20160) / (fs * k * (fn * k) ^ 2)
      + (E * k / 1814400) / (fs * k * (fn * k))
      + (E * k / 360) ^ 3 / ((fs * k) ^ 2 * (fn * k) ^ 2)
      + (E * k / 360) * (E * k / 20160) / ((fs * k) ^ 2 * (fn * k)) ≤ C / k := by
  have e : (E * k / 360) * (E * k / 20160) / (fs * k * (fn * k) ^ 2)
      + (E * k / 1814400) / (fs * k * (fn * k))
      + (E * k / 360) ^ 3 / ((fs * k) ^ 2 * (fn * k) ^ 2)
      + (E * k / 360) * (E * k / 20160) / ((fs * k) ^ 2 * (fn * k))
      = (E ^ 2 * (1 / (360 * 20160) / (fs * fn ^ 2)) + E * (1 / 1814400 / (fs * fn))
        + E ^ 3 * (1 / 360 ^ 3 / (fs ^ 2 * fn ^ 2))
        + E ^ 2 * (1 / (360 * 20160) / (fs ^ 2 * fn))) / k := by
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hk.le
  have h2 : E ^ 2 ≤ 1.101 ^ 2 := pow_le_pow_left₀ hE0 hE 2
  have h3 : E ^ 3 ≤ 1.101 ^ 3 := pow_le_pow_left₀ hE0 hE 3
  have b1 := mul_le_mul_of_nonneg_right h2
    (show (0 : ℝ) ≤ 1 / (360 * 20160) / (fs * fn ^ 2) by positivity)
  have b2 := mul_le_mul_of_nonneg_right hE (show (0 : ℝ) ≤ 1 / 1814400 / (fs * fn) by positivity)
  have b3 := mul_le_mul_of_nonneg_right h3
    (show (0 : ℝ) ≤ 1 / 360 ^ 3 / (fs ^ 2 * fn ^ 2) by positivity)
  have b4 := mul_le_mul_of_nonneg_right h2
    (show (0 : ℝ) ≤ 1 / (360 * 20160) / (fs ^ 2 * fn) by positivity)
  linarith

section sup

variable {k b kp ξ₁ ζ₁ β : ℝ} (S : SupKData k b kp ξ₁ ζ₁ β)
include S

/-- The wave number satisfies `ξ₁² ≤ 5.29`. -/
theorem SupKData.xi_sq_le_a : ξ₁ ^ 2 ≤ 529 / 100 := by
  by_contra hc
  push Not at hc
  have h1 := S.Pf_a_ge
  have h2 := S.xi_sq_le
  have h3 := cq_one_monotone (show (529 / 400 : ℝ) ≤ ξ₁ ^ 2 / 4 by linarith)
    (show ξ₁ ^ 2 / 4 ≤ π ^ 2 by linarith [four_le_pi_sq])
  have h4 := cq_vals_a.2.2
  unfold Pf at h1
  linarith

/-- `Φ ≥ 0.0611 k` on `s ≤ 5.29`. -/
theorem SupKData.Phi0_lowA {s : ℝ} (hs : s ≤ 529 / 100) : 0.0611 * k ≤ Phi0 k (ξ₁ ^ 2) s := by
  have hk := S.kd.hk
  have hv := cq_vals_a
  have h1 := Phi0_geU (k := k) (a := ξ₁ ^ 2) (Uu := 529 / 100) (γ := 0.0361) (π₀ := 0.7936) hk.le
    (by have := four_le_pi_sq; norm_num; linarith) (by norm_num)
    (by rw [show (529 / 100 : ℝ) / 4 = 529 / 400 by norm_num]; linarith [hv.1]) (by norm_num)
    (by rw [show (529 / 100 : ℝ) / 4 = 529 / 400 by norm_num]; exact hv.2.1)
    S.xi_sq_le_a hs
  have h2 := S.Pf_a_ge
  nlinarith [mul_nonneg hk.le (show (0 : ℝ) ≤ Pf (ξ₁ ^ 2) - 9 / 10 by linarith)]

/-- `Φ ≥ 0.0469 k` on `s ≤ 10.24`. -/
theorem SupKData.Phi0_lowB {s : ℝ} (hs : s ≤ 256 / 25) : 0.0469 * k ≤ Phi0 k (ξ₁ ^ 2) s := by
  have hk := S.kd.hk
  have hv := cq_vals_b
  have h1 := Phi0_geU (k := k) (a := ξ₁ ^ 2) (Uu := 256 / 25) (γ := 0.0308) (π₀ := 0.6246) hk.le
    (by have := four_le_pi_sq; norm_num; linarith) (by norm_num)
    (by rw [show (256 / 25 : ℝ) / 4 = 64 / 25 by norm_num]; linarith [hv.1]) (by norm_num)
    (by rw [show (256 / 25 : ℝ) / 4 = 64 / 25 by norm_num]; exact hv.2)
    (by linarith [S.xi_sq_le_a]) hs
  have h2 := S.Pf_a_ge
  nlinarith [mul_nonneg hk.le (show (0 : ℝ) ≤ Pf (ξ₁ ^ 2) - 9 / 10 by linarith)]

/-- **Node bound of `T`, `T'`** at a point `s` where `Φ(s) ≥ fs·k`. -/
theorem SupKData.near_node {s fs C0 C1 : ℝ} (hfs : 0 < fs) (hs1 : -(11 / 10) ≤ s)
    (hΦ : fs * k ≤ Phi0 k (ξ₁ ^ 2) s)
    (hC0 : (1.101 : ℝ) ^ 2 * (1 / 360 ^ 2 / (fs * 0.0611 ^ 2))
      + 1.101 * (1 / 20160 / (fs * 0.0611)) ≤ C0)
    (hC1 : (1.101 : ℝ) ^ 2 * (1 / (360 * 20160) / (fs * 0.0611 ^ 2))
      + 1.101 * (1 / 1814400 / (fs * 0.0611))
      + 1.101 ^ 3 * (1 / 360 ^ 3 / (fs ^ 2 * 0.0611 ^ 2))
      + 1.101 ^ 2 * (1 / (360 * 20160) / (fs ^ 2 * 0.0611)) ≤ C1) :
    |Tk k ξ₁ ζ₁ β s| ≤ C0 / k ∧ |Tk1 k ξ₁ ζ₁ β s| ≤ C1 / k := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have hc := S.zeta_sq_le
  have hq := S.beta_sq_le
  have hβ := S.hβ
  have ha' : -(11 / 10) ≤ ξ₁ ^ 2 := by nlinarith [sq_nonneg ξ₁]
  have hq1 : -(11 / 10) ≤ -β ^ 2 := by linarith
  have hc1 : -(11 / 10) ≤ ζ₁ ^ 2 := by nlinarith [sq_nonneg ζ₁]
  have hqc : -β ^ 2 ≠ ζ₁ ^ 2 := by
    have : 0 < β ^ 2 := by positivity
    have := sq_nonneg ζ₁
    intro h; linarith
  have hn1 : 0.0611 * k ≤ Phi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) := S.Phi0_lowA (by linarith)
  have hn2 : 0.0611 * k ≤ Phi0 k (ξ₁ ^ 2) (-β ^ 2) := S.Phi0_lowA (by nlinarith [sq_nonneg β])
  have hQ : (0 : ℝ) ≤ 11 / 10 := by norm_num
  have t0 := Tf0_abs_le_node hpos hk.le hQ ha' hq1 hc1 hqc (φs := fs * k) (φn := 0.0611 * k)
    (by positivity) (by positivity) hs1 hΦ hn1 hn2
  have t1 := Tf1_abs_le_node hpos hk.le hQ ha' hq1 hc1 hqc (φs := fs * k) (φn := 0.0611 * k)
    (by positivity) (by positivity) hs1 hΦ hn1 hn2
  have hE := exp_gen_le
  have hE0 : 0 ≤ exp ((11 / 10 : ℝ) / 12) := (exp_pos _).le
  have n0 := node_num0 hk hE0 hE hfs (by norm_num : (0 : ℝ) < 0.0611) hC0
  have n1 := node_num1 hk hE0 hE hfs (by norm_num : (0 : ℝ) < 0.0611) hC1
  unfold Tk Tk1
  exact ⟨t0.trans n0, t1.trans n1⟩

/-- Zone `s ≤ 5.29` (`t ≤ 2.3`). -/
theorem SupKData.nearA {s : ℝ} (hs1 : -(11 / 10) ≤ s) (hs2 : s ≤ 529 / 100) :
    |Tk k ξ₁ ζ₁ β s| ≤ 0.0557 / k ∧ |Tk1 k ξ₁ ζ₁ β s| ≤ 0.00369 / k :=
  S.near_node (fs := 0.0611) (by norm_num) hs1 (S.Phi0_lowA hs2) (by norm_num) (by norm_num)

/-- Zone `s ≤ 10.24` (`t ≤ 3.2`). -/
theorem SupKData.nearB {s : ℝ} (hs1 : -(11 / 10) ≤ s) (hs2 : s ≤ 256 / 25) :
    |Tk k ξ₁ ζ₁ β s| ≤ 0.0725 / k ∧ |Tk1 k ξ₁ ζ₁ β s| ≤ 0.0059 / k :=
  S.near_node (fs := 0.0469) (by norm_num) hs1 (S.Phi0_lowB hs2) (by norm_num) (by norm_num)

/-- Zone `s ≤ 16.81` (`t ≤ 4.1`). -/
theorem SupKData.nearC {s : ℝ} (hs1 : -(11 / 10) ≤ s) (hs2 : s ≤ 1681 / 100) :
    |Tk k ξ₁ ζ₁ β s| ≤ 0.0961 / k ∧ |Tk1 k ξ₁ ζ₁ β s| ≤ 0.00986 / k :=
  S.near_node (fs := 0.03538) (by norm_num) hs1 (S.Phi0_low hs2) (by norm_num) (by norm_num)

/-- Zone `s ≤ 20.25` (`t ≤ 4.5`). -/
theorem SupKData.nearD {s : ℝ} (hs1 : -(11 / 10) ≤ s) (hs2 : s ≤ 81 / 4) :
    |Tk k ξ₁ ζ₁ β s| ≤ 0.1173 / k ∧ |Tk1 k ξ₁ ζ₁ β s| ≤ 0.01426 / k :=
  S.near_node (fs := 0.029) (by norm_num) hs1 (S.Phi0_low2 hs2) (by norm_num) (by norm_num)

end sup

end LatticeFracture

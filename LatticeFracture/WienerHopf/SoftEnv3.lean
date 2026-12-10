/-
# Envelopes of the reduced kernel for the glue threshold `k/100`

`SoftData3` is `SoftData` with `100 k_p ≤ k`.  Then `β² ≤ 7/20` and `ζ₁² ≤ 16.04`.  The near
zone is split: on `s ≤ 1681/100` (`t ≤ 4.1`) the lower bound `Φ ≥ 0.02476 k` gives
`|T| ≤ 0.623/k`, `|T'| ≤ 0.0826/k`; on `s ≤ 81/4` one has `|T| ≤ 1.205/k`, `|T'| ≤ 0.1958/k`.
The tail bounds are those of `SoftEnv` (generated from it by substitution).
-/
import LatticeFracture.WienerHopf.SoftEnv
import LatticeFracture.WienerHopf.SoftPsi3

namespace LatticeFracture

open Set

/-- The hypotheses of the explicit soft-glue regime with threshold `k/100`. -/
structure SoftData3 (k b kp ξ₁ ζ₁ β : ℝ) : Prop where
  kd : KernelData k b kp ξ₁ ζ₁
  hβ : 0 < β
  root : kp = 2 * k * (Real.cosh β - 1) - b * β ^ 2
  hb4 : k / 4 ≤ b
  hN : 100 * kp ≤ k

variable {k b kp ξ₁ ζ₁ β : ℝ}

theorem M1c3_softa (hk : 0 < k) : M1c3 k (0.02476 * k) ≤ 4.67 / k := by
  have e : M1c3 k (0.02476 * k) = (34 / 33 / 360 / 0.02476 ^ 2) / k := by
    unfold M1c3; field_simp
  rw [e]; exact div_le_div_of_nonneg_right (by norm_num) hk.le

theorem M2c3_softa (hk : 0 < k) : M2c3 k (0.02476 * k) ≤ 1.246 / k := by
  have e : M2c3 k (0.02476 * k) = (2 * (34 / 33 / 360) ^ 2 / 0.02476 ^ 3 + 34 / 33 / 10080 / 0.02476 ^ 2) / k := by
    unfold M2c3; field_simp
  rw [e]; exact div_le_div_of_nonneg_right (by norm_num) hk.le

theorem M3c3_softa (hk : 0 < k) : M3c3 k (0.02476 * k) ≤ 0.4956 / k := by
  have e : M3c3 k (0.02476 * k) = (6 * (34 / 33 / 360) ^ 3 / 0.02476 ^ 4 + 6 * (34 / 33 / 360) * (34 / 33 / 10080) / 0.02476 ^ 3 + 34 / 33 / 302400 / 0.02476 ^ 2) / k := by
    unfold M3c3; field_simp
  rw [e]; exact div_le_div_of_nonneg_right (by norm_num) hk.le

theorem M2c3_softb (hk : 0 < k) : M2c3 k (0.01969 * k) ≤ 2.41 / k := by
  have e : M2c3 k (0.01969 * k) = (2 * (34 / 33 / 360) ^ 2 / 0.01969 ^ 3 + 34 / 33 / 10080 / 0.01969 ^ 2) / k := by
    unfold M2c3; field_simp
  rw [e]; exact div_le_div_of_nonneg_right (by norm_num) hk.le

theorem M3c3_softb (hk : 0 < k) : M3c3 k (0.01969 * k) ≤ 1.1748 / k := by
  have e : M3c3 k (0.01969 * k) = (6 * (34 / 33 / 360) ^ 3 / 0.01969 ^ 4 + 6 * (34 / 33 / 360) * (34 / 33 / 10080) / 0.01969 ^ 3 + 34 / 33 / 302400 / 0.01969 ^ 2) / k := by
    unfold M3c3; field_simp
  rw [e]; exact div_le_div_of_nonneg_right (by norm_num) hk.le

section soft

variable (S : SoftData3 k b kp ξ₁ ζ₁ β)
include S

theorem SoftData3.beta_sq_le : β ^ 2 ≤ 7 / 20 := by
  have h1 := beta_fourth_le S.kd.hk S.kd.hbk S.root
  have h2 := S.hN
  have hk := S.kd.hk
  have h3 : β ^ 4 ≤ 3 / 25 := by
    have : k * β ^ 4 ≤ k * (3 / 25) := by linarith
    exact le_of_mul_le_mul_left this hk
  by_contra hc
  push_neg at hc
  nlinarith [sq_nonneg β]

theorem SoftData3.xi_sq_le : ξ₁ ^ 2 ≤ 16 := S.kd.xi_sq_le_sixteen S.hb4

theorem SoftData3.zeta_sq_le : ζ₁ ^ 2 ≤ 16.04 := by
  have h1 := S.kd.zeta_sq_le
  have hk := S.kd.hk
  have h2 := mul_nonneg (sub_nonneg.mpr S.hb4) (sq_nonneg ζ₁)
  have h3 := S.hN
  have : k * ζ₁ ^ 2 ≤ k * 16.04 := by nlinarith
  exact le_of_mul_le_mul_left this hk

theorem SoftData3.zeta_sq_le' (h4 : 400 * kp ≤ k) : ζ₁ ^ 2 ≤ 16.01 := by
  have h1 := S.kd.zeta_sq_le
  have hk := S.kd.hk
  have h2 := mul_nonneg (sub_nonneg.mpr S.hb4) (sq_nonneg ζ₁)
  have : k * ζ₁ ^ 2 ≤ k * 16.01 := by nlinarith
  exact le_of_mul_le_mul_left this hk

theorem SoftData3.Pf_a_ge : 1 / 2 ≤ Pf (ξ₁ ^ 2) := by
  have h1 := S.kd.Gf0_a
  rw [Gf0_eq_Pf] at h1
  have hk := S.kd.hk
  have ha := S.xi_sq_le
  have h0 : 0 ≤ Pf (ξ₁ ^ 2) := Pf_nonneg (by linarith [four_pi_sq_ge])
  have hb := S.hb4
  by_contra hc
  push_neg at hc
  have : Pf (ξ₁ ^ 2) * Pf (ξ₁ ^ 2) < 1 / 4 := by nlinarith
  nlinarith

theorem SoftData3.Phi0_low {s : ℝ} (hs : s ≤ 81 / 4) : 0.01969 * k ≤ Phi0 k (ξ₁ ^ 2) s := by
  have hk := S.kd.hk
  have h1 := Phi0_ge (k := k) hk.le (show ξ₁ ^ 2 ≤ 81 / 4 by linarith [S.xi_sq_le]) hs
  have h2 := S.Pf_a_ge
  nlinarith [mul_nonneg hk.le (show (0 : ℝ) ≤ Pf (ξ₁ ^ 2) - 1 / 2 by linarith)]

/-- Sharper lower bound of `Φ` on `s ≤ 1681/100`. -/
theorem SoftData3.Phi0_low3 {s : ℝ} (hs : s ≤ 1681 / 100) :
    0.02476 * k ≤ Phi0 k (ξ₁ ^ 2) s := by
  have hk := S.kd.hk
  have h1 := Phi0_ge3 (k := k) hk.le (show ξ₁ ^ 2 ≤ 1681 / 100 by linarith [S.xi_sq_le]) hs
  have h2 := S.Pf_a_ge
  nlinarith [mul_nonneg hk.le (show (0 : ℝ) ≤ Pf (ξ₁ ^ 2) - 1 / 2 by linarith)]

theorem SoftData3.Dc_bounds3 : 0 ≤ Dc k ξ₁ ζ₁ β ∧ Dc k ξ₁ ζ₁ β ≤ 4.67 / k := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have ha := S.xi_sq_le
  have hc := S.zeta_sq_le
  have hq := S.beta_sq_le
  have hc0 : 0 ≤ ζ₁ ^ 2 := sq_nonneg _
  constructor
  · unfold Dc Dt0
    have h := slopeInt_ge 0 (Psi1_continuous hpos) (p := -β ^ 2) (x := ζ₁ ^ 2) (m := 0)
      fun y hy => Psi1_nonneg hk.le (hpos y) (by linarith [four_pi_sq_ge])
        (by
          have := uIcc_sub_Iic (show -β ^ 2 ≤ 81 / 4 by nlinarith [sq_nonneg β])
            (show ζ₁ ^ 2 ≤ 81 / 4 by linarith) hy
          linarith [four_pi_sq_ge])
    simpa using h
  · have h := Dt0_abs_le3 (Uu := 1681 / 100) hpos hk.le
      (show (0 : ℝ) < 0.02476 * k by positivity)
      (fun s _ hs => S.Phi0_low3 hs) (show -(7 / 20) ≤ ξ₁ ^ 2 by nlinarith [sq_nonneg ξ₁])
      (show -(7 / 20) ≤ -β ^ 2 by linarith) (show -β ^ 2 ≤ 1681 / 100 by nlinarith [sq_nonneg β])
      (show -(7 / 20) ≤ ζ₁ ^ 2 by linarith) (show ζ₁ ^ 2 ≤ 1681 / 100 by linarith)
    exact (le_abs_self _).trans (h.trans (M1c3_softa hk))

theorem SoftData3.Dc_bounds : 0 ≤ Dc k ξ₁ ζ₁ β ∧ Dc k ξ₁ ζ₁ β ≤ 7.32 / k := by
  have hk := S.kd.hk
  obtain ⟨h0, h1⟩ := S.Dc_bounds3
  refine ⟨h0, h1.trans (div_le_div_of_nonneg_right (by norm_num) hk.le)⟩

/-- `k_p Ψ(c) = c (c - a)`. -/
theorem SoftData3.Psi0_c : kp * Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) = ζ₁ ^ 2 * (ζ₁ ^ 2 - ξ₁ ^ 2) := by
  have hpos := S.kd.Phi0_pos
  have e5 := S.kd.Phi0_c
  have p1 : Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) * Phi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) = 1 := by
    unfold Psi0; field_simp [(hpos _).ne']
  linear_combination (-Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2)) * e5 + ζ₁ ^ 2 * (ζ₁ ^ 2 - ξ₁ ^ 2) * p1

theorem SoftData3.Psi0_c_bounds :
    0 ≤ Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) - ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β ∧
      Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) ≤ 50.8 / k := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hpos := S.kd.Phi0_pos
  constructor
  · have e1 := S.Psi0_c
    have e2 := S.kd.Dt0_c S.root
    have e3 : kp * (Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) - ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β) = ζ₁ ^ 2 * β ^ 2 := by
      unfold Dc; linear_combination e1 - ζ₁ ^ 2 * e2
    have h4 : 0 ≤ ζ₁ ^ 2 * β ^ 2 := by positivity
    rw [← e3] at h4
    exact nonneg_of_mul_nonneg_right h4 hkp
  · have h1 := S.Phi0_low (s := ζ₁ ^ 2) (by linarith [S.zeta_sq_le])
    unfold Psi0
    rw [div_le_div_iff₀ (hpos _) hk]
    nlinarith

/-- Near zone up to `81/4`: `|T| ≤ 1.205/k` and `|T'| ≤ 0.1958/k`. -/
theorem SoftData3.near {s : ℝ} (hs1 : -(7 / 20) ≤ s) (hs2 : s ≤ 81 / 4) :
    |Tk k ξ₁ ζ₁ β s| ≤ 1.205 / k ∧ |Tk1 k ξ₁ ζ₁ β s| ≤ 0.1958 / k := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have ha := S.xi_sq_le
  have hc := S.zeta_sq_le
  have hq := S.beta_sq_le
  have hφ : (0 : ℝ) < 0.01969 * k := by positivity
  have hlow : ∀ s, -(7 / 20) ≤ s → s ≤ 81 / 4 → 0.01969 * k ≤ Phi0 k (ξ₁ ^ 2) s :=
    fun s _ hs => S.Phi0_low hs
  have ha' : -(7 / 20) ≤ ξ₁ ^ 2 := by nlinarith [sq_nonneg ξ₁]
  have hq1 : -(7 / 20) ≤ -β ^ 2 := by linarith
  have hq2 : -β ^ 2 ≤ 81 / 4 := by nlinarith [sq_nonneg β]
  have hc1 : -(7 / 20) ≤ ζ₁ ^ 2 := by nlinarith [sq_nonneg ζ₁]
  have hc2 : ζ₁ ^ 2 ≤ 81 / 4 := by linarith
  have h1 := Tf0_abs_le3 hpos hk.le hφ hlow ha' hq1 hq2 hc1 hc2 hs1 hs2
  have h2 := Tf1_abs_le3 hpos hk.le hφ hlow ha' hq1 hq2 hc1 hc2 hs1 hs2
  have m2 := M2c3_softb hk
  have m3 := M3c3_softb hk
  have e1 : (1.205 : ℝ) / k = 2.41 / k / 2 := by ring
  have e2 : (0.1958 : ℝ) / k = 1.1748 / k / 6 := by ring
  unfold Tk Tk1
  constructor
  · rw [e1]; linarith
  · rw [e2]; linarith

/-- Inner near zone up to `1681/100` (`t ≤ 4.1`): `|T| ≤ 0.623/k` and `|T'| ≤ 0.0826/k`. -/
theorem SoftData3.near3 {s : ℝ} (hs1 : -(7 / 20) ≤ s) (hs2 : s ≤ 1681 / 100) :
    |Tk k ξ₁ ζ₁ β s| ≤ 0.623 / k ∧ |Tk1 k ξ₁ ζ₁ β s| ≤ 0.0826 / k := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have ha := S.xi_sq_le
  have hc := S.zeta_sq_le
  have hq := S.beta_sq_le
  have hφ : (0 : ℝ) < 0.02476 * k := by positivity
  have hlow : ∀ s, -(7 / 20) ≤ s → s ≤ 1681 / 100 → 0.02476 * k ≤ Phi0 k (ξ₁ ^ 2) s :=
    fun s _ hs => S.Phi0_low3 hs
  have ha' : -(7 / 20) ≤ ξ₁ ^ 2 := by nlinarith [sq_nonneg ξ₁]
  have hq1 : -(7 / 20) ≤ -β ^ 2 := by linarith
  have hq2 : -β ^ 2 ≤ 1681 / 100 := by nlinarith [sq_nonneg β]
  have hc1 : -(7 / 20) ≤ ζ₁ ^ 2 := by nlinarith [sq_nonneg ζ₁]
  have hc2 : ζ₁ ^ 2 ≤ 1681 / 100 := by linarith
  have h1 := Tf0_abs_le3 hpos hk.le hφ hlow ha' hq1 hq2 hc1 hc2 hs1 hs2
  have h2 := Tf1_abs_le3 hpos hk.le hφ hlow ha' hq1 hq2 hc1 hc2 hs1 hs2
  have m2 := M2c3_softa hk
  have m3 := M3c3_softa hk
  have e1 : (0.623 : ℝ) / k = 1.246 / k / 2 := by ring
  have e2 : (0.0826 : ℝ) / k = 0.4956 / k / 6 := by ring
  unfold Tk Tk1
  constructor
  · rw [e1]; linarith
  · rw [e2]; linarith

/-- `T(s) (s - c)(s + β²) = Ψ(s) - D s - (Ψ(c) - c D)`. -/
theorem SoftData3.Tk_mul (s : ℝ) :
    Tk k ξ₁ ζ₁ β s * ((s - ζ₁ ^ 2) * (s + β ^ 2))
      = Psi0 k (ξ₁ ^ 2) s - Dc k ξ₁ ζ₁ β * s
        - (Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) - ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β) := by
  have hpos := S.kd.Phi0_pos
  have e1 := Tf0_mul hpos (q := -β ^ 2) (c := ζ₁ ^ 2) s
  have e2 := Dt0_mul hpos (q := -β ^ 2) s
  have e3 := Dt0_mul hpos (q := -β ^ 2) (ζ₁ ^ 2)
  unfold Tk Dc
  linear_combination (s - -β ^ 2) * e1 + e2 - e3

/-- Differentiated form. -/
theorem SoftData3.Tk1_mul (s : ℝ) :
    Tk1 k ξ₁ ζ₁ β s * ((s - ζ₁ ^ 2) * (s + β ^ 2))
        + Tk k ξ₁ ζ₁ β s * (2 * s - ζ₁ ^ 2 + β ^ 2)
      = Psi1 k (ξ₁ ^ 2) s - Dc k ξ₁ ζ₁ β := by
  have hpos := S.kd.Phi0_pos
  have hT : HasDerivAt (Tk k ξ₁ ζ₁ β) (Tk1 k ξ₁ ζ₁ β s) s := Tf0_hasDerivAt hpos s
  have hp : HasDerivAt (fun s : ℝ => (s - ζ₁ ^ 2) * (s + β ^ 2))
      (1 * (s + β ^ 2) + (s - ζ₁ ^ 2) * 1) s :=
    ((hasDerivAt_id' s).sub_const _).fun_mul ((hasDerivAt_id' s).add_const _)
  have h1 := hT.fun_mul hp
  have h2 : HasDerivAt (fun s : ℝ => Psi0 k (ξ₁ ^ 2) s - Dc k ξ₁ ζ₁ β * s
      - (Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) - ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β))
      (Psi1 k (ξ₁ ^ 2) s - Dc k ξ₁ ζ₁ β * 1) s :=
    ((Psi0_hasDerivAt hpos s).fun_sub ((hasDerivAt_id' s).const_mul _)).sub_const _
  have e : (fun s : ℝ => Tk k ξ₁ ζ₁ β s * ((s - ζ₁ ^ 2) * (s + β ^ 2)))
      = fun s : ℝ => Psi0 k (ξ₁ ^ 2) s - Dc k ξ₁ ζ₁ β * s
      - (Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) - ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β) := funext S.Tk_mul
  rw [e] at h1
  have := h1.unique h2
  linarith

/-- Tail: `J = b - G ≥ 0.13 k` and `0 ≤ Ψ ≤ s/(0.13 k)`. -/
theorem SoftData3.tail_Psi {s : ℝ} (hs : 81 / 4 ≤ s) :
    0.13 * k ≤ b - Gf0 k s ∧ Psi0 k (ξ₁ ^ 2) s * (b - Gf0 k s) = s - ξ₁ ^ 2 ∧
      0 ≤ Psi0 k (ξ₁ ^ 2) s ∧ Psi0 k (ξ₁ ^ 2) s ≤ s / (0.13 * k) := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have h1 := Gf0_le_tail hk.le hs
  have hJ : 0.13 * k ≤ b - Gf0 k s := by linarith [S.hb4]
  have hm := S.kd.Phi0_mul' s
  have hP : Psi0 k (ξ₁ ^ 2) s * (b - Gf0 k s) = s - ξ₁ ^ 2 := by
    rw [← hm]; unfold Psi0; field_simp [(hpos s).ne']
  have h0 : 0 ≤ Psi0 k (ξ₁ ^ 2) s := by unfold Psi0; exact (one_div_pos.mpr (hpos s)).le
  refine ⟨hJ, hP, h0, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ξ₁, mul_nonneg h0 (sub_nonneg.mpr hJ)]

/-- The denominator on the tail. -/
theorem SoftData3.tail_den (h4 : 400 * kp ≤ k) {s : ℝ} (hs : 81 / 4 ≤ s) :
    0 < (s - ζ₁ ^ 2) * (s + β ^ 2) ∧ s ^ 3 ≤ (s - ζ₁ ^ 2) * (s + β ^ 2) * (s + 76.5) := by
  have hc := S.zeta_sq_le' h4
  have hc0 : 0 ≤ ζ₁ ^ 2 := sq_nonneg _
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg _
  have h1 : 0 < s - ζ₁ ^ 2 := by linarith
  have h2 : s ^ 2 ≤ (s - ζ₁ ^ 2) * (s + 76.5) := by nlinarith
  refine ⟨by positivity, ?_⟩
  have h3 : s * s ^ 2 ≤ (s + β ^ 2) * ((s - ζ₁ ^ 2) * (s + 76.5)) :=
    mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  nlinarith

/-- Tail bound for `T`. -/
theorem SoftData3.tail_T (h4 : 400 * kp ≤ k) {s : ℝ} (hs : 81 / 4 ≤ s) :
    |Tk k ξ₁ ζ₁ β s| ≤ (7.7 * s + 50.8) * (s + 76.5) / (k * s ^ 3) := by
  have hk := S.kd.hk
  obtain ⟨hJ, -, hP0, hP1⟩ := S.tail_Psi hs
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  obtain ⟨hC0, hC1⟩ := S.Psi0_c_bounds
  obtain ⟨hX, hX3⟩ := S.tail_den h4 hs
  have id := S.Tk_mul s
  have hs0 : 0 < s := by linarith
  have hc0 : 0 ≤ ζ₁ ^ 2 := sq_nonneg _
  have u1 : s / (0.13 * k) ≤ (7.7 * s + 50.8) / k := by
    rw [div_le_div_iff₀ (by positivity) hk]; nlinarith
  have u2 : Dc k ξ₁ ζ₁ β * s ≤ 7.32 * s / k := by
    have := mul_le_mul_of_nonneg_right hD1 hs0.le
    calc Dc k ξ₁ ζ₁ β * s ≤ 7.32 / k * s := this
      _ = 7.32 * s / k := by ring
  have u3 : 7.32 * s / k + 50.8 / k ≤ (7.7 * s + 50.8) / k := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hk.le
  have hcD : 0 ≤ ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β := mul_nonneg hc0 hD0
  have hDs : 0 ≤ Dc k ξ₁ ζ₁ β * s := mul_nonneg hD0 hs0.le
  have hB : |Tk k ξ₁ ζ₁ β s| * ((s - ζ₁ ^ 2) * (s + β ^ 2)) ≤ (7.7 * s + 50.8) / k := by
    rw [← abs_of_pos hX, ← abs_mul, id, abs_le]
    constructor <;> linarith
  have hs3 : 0 < s ^ 3 := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc |Tk k ξ₁ ζ₁ β s| * (k * s ^ 3)
      ≤ |Tk k ξ₁ ζ₁ β s| * (k * ((s - ζ₁ ^ 2) * (s + β ^ 2) * (s + 76.5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX3 hk.le) (abs_nonneg _)
    _ = |Tk k ξ₁ ζ₁ β s| * ((s - ζ₁ ^ 2) * (s + β ^ 2)) * (k * (s + 76.5)) := by ring
    _ ≤ (7.7 * s + 50.8) / k * (k * (s + 76.5)) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
    _ = (7.7 * s + 50.8) * (s + 76.5) := by field_simp

/-- On the tail `Ψ' J = 1 + Ψ G'`. -/
theorem SoftData3.Psi1_mul (s : ℝ) :
    Psi1 k (ξ₁ ^ 2) s * (b - Gf0 k s) = 1 + Psi0 k (ξ₁ ^ 2) s * Gf1 k s := by
  have hpos := S.kd.Phi0_pos
  have h1 : HasDerivAt (fun s : ℝ => Phi0 k (ξ₁ ^ 2) s * (s - ξ₁ ^ 2))
      (Phi1 k (ξ₁ ^ 2) s * (s - ξ₁ ^ 2) + Phi0 k (ξ₁ ^ 2) s * 1) s :=
    (Phi0_hasDerivAt k (ξ₁ ^ 2) s).fun_mul ((hasDerivAt_id' s).sub_const _)
  have h2 : HasDerivAt (fun s : ℝ => b - Gf0 k s) (-Gf1 k s) s :=
    (Gf0_hasDerivAt k s).const_sub b
  have e : (fun s : ℝ => Phi0 k (ξ₁ ^ 2) s * (s - ξ₁ ^ 2)) = fun s : ℝ => b - Gf0 k s :=
    funext S.kd.Phi0_mul'
  rw [e] at h1
  have E1 := h2.unique h1
  have hm := S.kd.Phi0_mul' s
  have hne := (hpos s).ne'
  rw [← hm]
  unfold Psi1 Psi0
  field_simp
  linarith

/-- Tail bound for `Ψ'`. -/
theorem SoftData3.tail_Psi1 {t : ℝ} (ht : 9 / 2 ≤ t) :
    |Psi1 k (ξ₁ ^ 2) (t ^ 2)| ≤ (7.693 + 171 / t) / k := by
  have hk := S.kd.hk
  have ht0 : 0 < t := by linarith
  have hs : (81 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
  obtain ⟨hJ, -, hP0, hP1⟩ := S.tail_Psi hs
  have hG := Gf1_tail hk.le ht
  have e := S.Psi1_mul (t ^ 2)
  have hJ0 : 0 < b - Gf0 k (t ^ 2) := by linarith [mul_pos (by norm_num : (0 : ℝ) < 0.13) hk]
  have h1 : |Psi1 k (ξ₁ ^ 2) (t ^ 2)| * (b - Gf0 k (t ^ 2)) ≤ 1 + 22.223 / t := by
    rw [← abs_of_pos hJ0, ← abs_mul, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hP0]
    have h2 : Psi0 k (ξ₁ ^ 2) (t ^ 2) * |Gf1 k (t ^ 2)|
        ≤ t ^ 2 / (0.13 * k) * (26 / 9 * k / t ^ 3) :=
      mul_le_mul hP1 hG (abs_nonneg _) (by positivity)
    have e2 : t ^ 2 / (0.13 * k) * (26 / 9 * k / t ^ 3) = (26 / 9 / 0.13) / t := by
      field_simp
    have h3 : (26 / 9 / 0.13 : ℝ) / t ≤ 22.223 / t :=
      div_le_div_of_nonneg_right (by norm_num) ht0.le
    linarith
  have h4 : |Psi1 k (ξ₁ ^ 2) (t ^ 2)| * (0.13 * k) ≤ 1 + 22.223 / t :=
    (mul_le_mul_of_nonneg_left hJ (abs_nonneg _)).trans h1
  rw [le_div_iff₀ hk]
  have h5 : (0 : ℝ) ≤ 1 / t := by positivity
  have e3 : (22.223 : ℝ) / t = 22.223 * (1 / t) := by ring
  have e4 : (171 : ℝ) / t = 171 * (1 / t) := by ring
  rw [e3] at h4
  rw [e4]
  nlinarith

/-- Tail bound for `T'`. -/
theorem SoftData3.tail_T1 (h4 : 400 * kp ≤ k) {t : ℝ} (ht : 9 / 2 ≤ t) :
    |Tk1 k ξ₁ ζ₁ β (t ^ 2)|
      ≤ ((15.013 + 171 / t) + 2 * (7.7 * t ^ 2 + 50.8) * (t ^ 2 + 76.5) / t ^ 4)
          * (t ^ 2 + 76.5) / (k * t ^ 6) := by
  have hk := S.kd.hk
  have ht0 : 0 < t := by linarith
  have hs : (81 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
  have hs0 : (0 : ℝ) < t ^ 2 := by positivity
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  obtain ⟨hX, hX3⟩ := S.tail_den h4 hs
  have hT := S.tail_T h4 hs
  have hP := S.tail_Psi1 ht
  have id := S.Tk1_mul (t ^ 2)
  have hc := S.zeta_sq_le
  have hc0 : 0 ≤ ζ₁ ^ 2 := sq_nonneg _
  have hq := S.beta_sq_le
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg _
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 2 * t ^ 2 - ζ₁ ^ 2 + β ^ 2 := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have hw1 : w ≤ 2 * t ^ 2 := by
    rw [hw]
    -- `β² ≤ c` since `c - a - β² = k_p D ≥ 0`
    have e2 := S.kd.Dt0_c S.root
    have : 0 ≤ kp * Dc k ξ₁ ζ₁ β := mul_nonneg S.kd.hkp.le hD0
    unfold Dc at this
    nlinarith [sq_nonneg ξ₁]
  rw [← hw] at id
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (15.013 + 171 / t) / k
      + (7.7 * t ^ 2 + 50.8) * (t ^ 2 + 76.5) / (k * (t ^ 2) ^ 3) * (2 * t ^ 2) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have h1 : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2)) ≤ B := by
    rw [← abs_of_pos hX, ← abs_mul]
    have e : Tk1 k ξ₁ ζ₁ β (t ^ 2) * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2))
        = Psi1 k (ξ₁ ^ 2) (t ^ 2) - Dc k ξ₁ ζ₁ β - Tk k ξ₁ ζ₁ β (t ^ 2) * w := by linarith
    rw [e]
    have a1 : |Tk k ξ₁ ζ₁ β (t ^ 2) * w|
        ≤ (7.7 * t ^ 2 + 50.8) * (t ^ 2 + 76.5) / (k * (t ^ 2) ^ 3) * (2 * t ^ 2) := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul hT hw1 hw0 (by positivity)
    have a2 : |Dc k ξ₁ ζ₁ β| ≤ 7.32 / k := by rw [abs_of_nonneg hD0]; exact hD1
    have a3 := abs_sub (Psi1 k (ξ₁ ^ 2) (t ^ 2) - Dc k ξ₁ ζ₁ β) (Tk k ξ₁ ζ₁ β (t ^ 2) * w)
    have a4 := abs_sub (Psi1 k (ξ₁ ^ 2) (t ^ 2)) (Dc k ξ₁ ζ₁ β)
    have e5 : (15.013 + 171 / t) / k = (7.693 + 171 / t) / k + 7.32 / k := by ring
    rw [hB, e5]
    linarith
  have key : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3 ≤ B * (t ^ 2 + 76.5) := by
    calc |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3
        ≤ |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2) * (t ^ 2 + 76.5)) :=
          mul_le_mul_of_nonneg_left hX3 (abs_nonneg _)
      _ = |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2)) * (t ^ 2 + 76.5) := by
          ring
      _ ≤ B * (t ^ 2 + 76.5) := mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e6 : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (k * t ^ 6)
      = k * (|Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3) := by ring
  rw [e6]
  have e7 : ((15.013 + 171 / t) + 2 * (7.7 * t ^ 2 + 50.8) * (t ^ 2 + 76.5) / t ^ 4)
      * (t ^ 2 + 76.5) = k * (B * (t ^ 2 + 76.5)) := by
    rw [hB]; field_simp
  rw [e7]
  exact mul_le_mul_of_nonneg_left key hk.le

end soft

end LatticeFracture

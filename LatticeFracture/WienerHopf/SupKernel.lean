/-
# The reduced kernel of the supersonic crack: glue `k/10`, near zone

`SupKData` collects the hypotheses of the tip problem of the supersonic crack: the harmonic crack
with glue stiffness `k_p = k/10` at speeds `0.81 k ≤ m w² ≤ 0.98 k` (Mach 1.8 to 1.98 against the soft
wake with `k₁ = k/4`).  Then `β ≤ 1`, `ξ₁² ≤ 16`, `ζ₁² ≤ 5.07`, and on the near zone
`s ≤ 1681/100` (`t ≤ 4.1`) the lower bound `Φ ≥ 0.03538 k` gives
`|T| ≤ 0.255/k`, `|T'| ≤ 0.0263/k`, so the reduced kernel `1 - k_p T` stays within `2.55 %` of 1.
-/
import LatticeFracture.WienerHopf.SoftEnv3
import LatticeFracture.WienerHopf.SoftGen

namespace LatticeFracture

open Set Real

/-- The hypotheses of the tip problem of the supersonic crack (glue `k/10`). -/
structure SupKData (k b kp ξ₁ ζ₁ β : ℝ) : Prop where
  kd : KernelData k b kp ξ₁ ζ₁
  hβ : 0 < β
  root : kp = 2 * k * (Real.cosh β - 1) - b * β ^ 2
  hb : 81 / 100 * k ≤ b
  hb2 : b ≤ 49 / 50 * k
  hN : 10 * kp = k

variable {k b kp ξ₁ ζ₁ β : ℝ}

theorem exp_gen_le : exp ((11 / 10 : ℝ) / 12) ≤ 1.101 := by
  have h := add_one_le_exp (-((11 / 10 : ℝ) / 12))
  have e : exp ((11 / 10 : ℝ) / 12) = (exp (-((11 / 10 : ℝ) / 12)))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [e, inv_le_comm₀ (exp_pos _) (by norm_num)]
  refine le_trans ?_ h
  norm_num

theorem M2cG_sup (hk : 0 < k) : M2cG (11 / 10) k (0.03538 * k) ≤ 0.51 / k := by
  have hE := exp_gen_le
  have hE0 : 0 < exp ((11 / 10 : ℝ) / 12) := exp_pos _
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = exp ((11 / 10 : ℝ) / 12) := ⟨_, rfl⟩
  rw [← hEd] at hE hE0
  have e : M2cG (11 / 10) k (0.03538 * k)
      = (2 * (E / 360) ^ 2 / 0.03538 ^ 3 + E / 10080 / 0.03538 ^ 2) / k := by
    unfold M2cG; rw [← hEd]; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hk.le
  have h2 : E ^ 2 ≤ 1.101 ^ 2 := pow_le_pow_left₀ hE0.le hE 2
  have a1 : 2 * (E / 360) ^ 2 / 0.03538 ^ 3 = E ^ 2 * (2 / 360 ^ 2 / 0.03538 ^ 3) := by ring
  have a2 : E / 10080 / 0.03538 ^ 2 = E * (1 / 10080 / 0.03538 ^ 2) := by ring
  rw [a1, a2]
  have b1 : E ^ 2 * (2 / 360 ^ 2 / 0.03538 ^ 3) ≤ 1.101 ^ 2 * (2 / 360 ^ 2 / 0.03538 ^ 3) :=
    mul_le_mul_of_nonneg_right h2 (by norm_num)
  have b2 : E * (1 / 10080 / 0.03538 ^ 2) ≤ 1.101 * (1 / 10080 / 0.03538 ^ 2) :=
    mul_le_mul_of_nonneg_right hE (by norm_num)
  have b3 : (1.101 : ℝ) ^ 2 * (2 / 360 ^ 2 / 0.03538 ^ 3) + 1.101 * (1 / 10080 / 0.03538 ^ 2)
      ≤ 0.51 := by norm_num
  linarith

theorem M3cG_sup (hk : 0 < k) : M3cG (11 / 10) k (0.03538 * k) ≤ 0.1578 / k := by
  have hE := exp_gen_le
  have hE0 : 0 < exp ((11 / 10 : ℝ) / 12) := exp_pos _
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = exp ((11 / 10 : ℝ) / 12) := ⟨_, rfl⟩
  rw [← hEd] at hE hE0
  have e : M3cG (11 / 10) k (0.03538 * k)
      = (6 * (E / 360) ^ 3 / 0.03538 ^ 4 + 6 * (E / 360) * (E / 10080) / 0.03538 ^ 3
        + E / 302400 / 0.03538 ^ 2) / k := by
    unfold M3cG; rw [← hEd]; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hk.le
  have h2 : E ^ 2 ≤ 1.101 ^ 2 := pow_le_pow_left₀ hE0.le hE 2
  have h3 : E ^ 3 ≤ 1.101 ^ 3 := pow_le_pow_left₀ hE0.le hE 3
  have a1 : 6 * (E / 360) ^ 3 / 0.03538 ^ 4 = E ^ 3 * (6 / 360 ^ 3 / 0.03538 ^ 4) := by ring
  have a2 : 6 * (E / 360) * (E / 10080) / 0.03538 ^ 3
      = E ^ 2 * (6 / 360 / 10080 / 0.03538 ^ 3) := by ring
  have a3 : E / 302400 / 0.03538 ^ 2 = E * (1 / 302400 / 0.03538 ^ 2) := by ring
  rw [a1, a2, a3]
  have b1 : E ^ 3 * (6 / 360 ^ 3 / 0.03538 ^ 4) ≤ 1.101 ^ 3 * (6 / 360 ^ 3 / 0.03538 ^ 4) :=
    mul_le_mul_of_nonneg_right h3 (by norm_num)
  have b2 : E ^ 2 * (6 / 360 / 10080 / 0.03538 ^ 3)
      ≤ 1.101 ^ 2 * (6 / 360 / 10080 / 0.03538 ^ 3) :=
    mul_le_mul_of_nonneg_right h2 (by norm_num)
  have b3 : E * (1 / 302400 / 0.03538 ^ 2) ≤ 1.101 * (1 / 302400 / 0.03538 ^ 2) :=
    mul_le_mul_of_nonneg_right hE (by norm_num)
  have b4 : (1.101 : ℝ) ^ 3 * (6 / 360 ^ 3 / 0.03538 ^ 4)
      + 1.101 ^ 2 * (6 / 360 / 10080 / 0.03538 ^ 3) + 1.101 * (1 / 302400 / 0.03538 ^ 2)
      ≤ 0.1578 := by norm_num
  linarith

section sup

variable (S : SupKData k b kp ξ₁ ζ₁ β)
include S

theorem SupKData.beta_sq_le : β ^ 2 ≤ 11 / 10 := by
  have h1 := beta_fourth_le S.kd.hk S.kd.hbk S.root
  have h2 := S.hN
  have hk := S.kd.hk
  have h3 : β ^ 4 ≤ 6 / 5 := by
    have : k * β ^ 4 ≤ k * (6 / 5) := by linarith
    exact le_of_mul_le_mul_left this hk
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg β]

theorem SupKData.beta_le_one : β ≤ 1 := by
  have h1 := cosh_sub_one_ge_quartic β
  have h2 := S.hN
  have hk := S.kd.hk
  have hr := S.root
  have hb2 := S.hb2
  have hβ := S.hβ
  by_contra hc
  push Not at hc
  have h3 : 1 < β ^ 2 := by nlinarith
  have h4 : 1 < β ^ 4 := by nlinarith
  have h5 : 2 * k * (β ^ 2 / 2 + β ^ 4 / 24) ≤ 2 * k * (Real.cosh β - 1) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith [mul_pos hk (sub_pos.mpr h3), mul_pos hk (sub_pos.mpr h4),
    mul_nonneg (sub_nonneg.mpr hb2) (sq_nonneg β)]

theorem SupKData.xi_sq_le : ξ₁ ^ 2 ≤ 16 :=
  S.kd.xi_sq_le_sixteen (by have := S.hb; have := S.kd.hk; linarith)

theorem SupKData.zeta_sq_le : ζ₁ ^ 2 ≤ 5.07 := by
  have h1 := S.kd.zeta_sq_le
  have hk := S.kd.hk
  have h2 := mul_nonneg (sub_nonneg.mpr S.hb) (sq_nonneg ζ₁)
  have h3 := S.hN
  have : k * ζ₁ ^ 2 ≤ k * 5.07 := by nlinarith
  exact le_of_mul_le_mul_left this hk

theorem SupKData.Pf_a_ge : 9 / 10 ≤ Pf (ξ₁ ^ 2) := by
  have h1 := S.kd.Gf0_a
  rw [Gf0_eq_Pf] at h1
  have hk := S.kd.hk
  have ha := S.xi_sq_le
  have h0 : 0 ≤ Pf (ξ₁ ^ 2) := Pf_nonneg (by linarith [four_pi_sq_ge])
  have hb := S.hb
  by_contra hc
  push Not at hc
  have : Pf (ξ₁ ^ 2) * Pf (ξ₁ ^ 2) < 81 / 100 := by nlinarith
  nlinarith

/-- Lower bound of `Φ` on `s ≤ 1681/100`. -/
theorem SupKData.Phi0_low {s : ℝ} (hs : s ≤ 1681 / 100) :
    0.03538 * k ≤ Phi0 k (ξ₁ ^ 2) s := by
  have hk := S.kd.hk
  have h1 := Phi0_ge3 (k := k) hk.le (show ξ₁ ^ 2 ≤ 1681 / 100 by linarith [S.xi_sq_le]) hs
  have h2 := S.Pf_a_ge
  nlinarith [mul_nonneg hk.le (show (0 : ℝ) ≤ Pf (ξ₁ ^ 2) - 9 / 10 by linarith)]

/-- **Near zone** `t ≤ 4.1`: `|T| ≤ 0.255/k` and `|T'| ≤ 0.0263/k`. -/
theorem SupKData.near {s : ℝ} (hs1 : -(11 / 10) ≤ s) (hs2 : s ≤ 1681 / 100) :
    |Tk k ξ₁ ζ₁ β s| ≤ 0.255 / k ∧ |Tk1 k ξ₁ ζ₁ β s| ≤ 0.0263 / k := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have ha := S.xi_sq_le
  have hc := S.zeta_sq_le
  have hq := S.beta_sq_le
  have hφ : (0 : ℝ) < 0.03538 * k := by positivity
  have hlow : ∀ s, -(11 / 10) ≤ s → s ≤ 1681 / 100 → 0.03538 * k ≤ Phi0 k (ξ₁ ^ 2) s :=
    fun s _ hs => S.Phi0_low hs
  have ha' : -(11 / 10) ≤ ξ₁ ^ 2 := by nlinarith [sq_nonneg ξ₁]
  have hq1 : -(11 / 10) ≤ -β ^ 2 := by linarith
  have hq2 : -β ^ 2 ≤ 1681 / 100 := by nlinarith [sq_nonneg β]
  have hc1 : -(11 / 10) ≤ ζ₁ ^ 2 := by nlinarith [sq_nonneg ζ₁]
  have hc2 : ζ₁ ^ 2 ≤ 1681 / 100 := by linarith
  have h1 := Tf0_abs_leG hpos hk.le (by norm_num : (0 : ℝ) ≤ 11 / 10) hφ hlow ha' hq1 hq2 hc1 hc2
    hs1 hs2
  have h2 := Tf1_abs_leG hpos hk.le (by norm_num : (0 : ℝ) ≤ 11 / 10) hφ hlow ha' hq1 hq2 hc1 hc2
    hs1 hs2
  have m2 := M2cG_sup hk
  have m3 := M3cG_sup hk
  have e1 : (0.255 : ℝ) / k = 0.51 / k / 2 := by ring
  have e2 : (0.0263 : ℝ) / k = 0.1578 / k / 6 := by ring
  unfold Tk Tk1
  constructor
  · rw [e1]; linarith
  · rw [e2]; linarith

/-- On the near zone the reduced kernel `1 - k_p T` is within `2.55 %` of 1. -/
theorem SupKData.near_kernel {s : ℝ} (hs1 : -(11 / 10) ≤ s) (hs2 : s ≤ 1681 / 100) :
    |kp * Tk k ξ₁ ζ₁ β s| ≤ 0.0255 := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have h := (S.near hs1 hs2).1
  rw [abs_mul, abs_of_pos hkp]
  have e : kp = k / 10 := by have := S.hN; linarith
  calc kp * |Tk k ξ₁ ζ₁ β s| ≤ kp * (0.255 / k) := mul_le_mul_of_nonneg_left h hkp.le
    _ = 0.0255 := by rw [e]; field_simp; norm_num

end sup

end LatticeFracture

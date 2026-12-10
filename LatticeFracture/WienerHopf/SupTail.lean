/-
# The reduced kernel of the supersonic crack: outer near zone and tail

Continuation of `SupKernel` for glue `k/10` and `m w² ≥ 0.81 k`: on `s ≤ 81/4` (`t ≤ 4.5`)
`|T| ≤ 0.4485/k`, `|T'| ≤ 0.05487/k`; the slope `D = Ψ[ζ₁², -β²]` lies in `[0, 2.444/k]`; on the
tail `s ≥ 81/4` the identity `T (s - c)(s + β²) = Ψ(s) - D s - (Ψ(c) - c D)` gives
`|T| ≤ (2.444 s + 28.27)(s + 6.8)/(k s³)` and the corresponding bound for `T'`.
-/
import LatticeFracture.WienerHopf.SupKernel

namespace LatticeFracture

open Set Real

variable {k b kp ξ₁ ζ₁ β : ℝ}

theorem M1cG_sup (hk : 0 < k) : M1cG (11 / 10) k (0.03538 * k) ≤ 2.444 / k := by
  have hE := exp_gen_le
  have hE0 : 0 < exp ((11 / 10 : ℝ) / 12) := exp_pos _
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = exp ((11 / 10 : ℝ) / 12) := ⟨_, rfl⟩
  rw [← hEd] at hE hE0
  have e : M1cG (11 / 10) k (0.03538 * k) = (E / 360 / 0.03538 ^ 2) / k := by
    unfold M1cG; rw [← hEd]; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hk.le
  have h2 : E ^ 2 ≤ 1.101 ^ 2 := pow_le_pow_left₀ hE0.le hE 2
  have h3 : E ^ 3 ≤ 1.101 ^ 3 := pow_le_pow_left₀ hE0.le hE 3
  have h1 : E ^ 1 ≤ 1.101 ^ 1 := by simpa using hE
  have a : E / 360 / 0.03538 ^ 2 = E ^ 1 * (1 / 360 / 0.03538 ^ 2) := by ring
  rw [a]
  have b0 : E ^ 1 * (1 / 360 / 0.03538 ^ 2) ≤ 1.101 ^ 1 * (1 / 360 / 0.03538 ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (by norm_num)
  have bb : (1.101 : ℝ) ^ 1 * (1 / 360 / 0.03538 ^ 2) ≤ 2.444 := by norm_num
  linarith

theorem M2cG_sup2 (hk : 0 < k) : M2cG (11 / 10) k (0.029 * k) ≤ 0.897 / k := by
  have hE := exp_gen_le
  have hE0 : 0 < exp ((11 / 10 : ℝ) / 12) := exp_pos _
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = exp ((11 / 10 : ℝ) / 12) := ⟨_, rfl⟩
  rw [← hEd] at hE hE0
  have e : M2cG (11 / 10) k (0.029 * k) = (2 * (E / 360) ^ 2 / 0.029 ^ 3 + E / 10080 / 0.029 ^ 2) / k := by
    unfold M2cG; rw [← hEd]; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hk.le
  have h2 : E ^ 2 ≤ 1.101 ^ 2 := pow_le_pow_left₀ hE0.le hE 2
  have h3 : E ^ 3 ≤ 1.101 ^ 3 := pow_le_pow_left₀ hE0.le hE 3
  have h1 : E ^ 1 ≤ 1.101 ^ 1 := by simpa using hE
  have a : 2 * (E / 360) ^ 2 / 0.029 ^ 3 + E / 10080 / 0.029 ^ 2 = E ^ 2 * (2 / 360 ^ 2 / 0.029 ^ 3) + E ^ 1 * (1 / 10080 / 0.029 ^ 2) := by ring
  rw [a]
  have b0 : E ^ 2 * (2 / 360 ^ 2 / 0.029 ^ 3) ≤ 1.101 ^ 2 * (2 / 360 ^ 2 / 0.029 ^ 3) :=
    mul_le_mul_of_nonneg_right h2 (by norm_num)
  have b1 : E ^ 1 * (1 / 10080 / 0.029 ^ 2) ≤ 1.101 ^ 1 * (1 / 10080 / 0.029 ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (by norm_num)
  have bb : (1.101 : ℝ) ^ 2 * (2 / 360 ^ 2 / 0.029 ^ 3) + (1.101 : ℝ) ^ 1 * (1 / 10080 / 0.029 ^ 2) ≤ 0.897 := by norm_num
  linarith

theorem M3cG_sup2 (hk : 0 < k) : M3cG (11 / 10) k (0.029 * k) ≤ 0.3292 / k := by
  have hE := exp_gen_le
  have hE0 : 0 < exp ((11 / 10 : ℝ) / 12) := exp_pos _
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = exp ((11 / 10 : ℝ) / 12) := ⟨_, rfl⟩
  rw [← hEd] at hE hE0
  have e : M3cG (11 / 10) k (0.029 * k) = (6 * (E / 360) ^ 3 / 0.029 ^ 4 + 6 * (E / 360) * (E / 10080) / 0.029 ^ 3 + E / 302400 / 0.029 ^ 2) / k := by
    unfold M3cG; rw [← hEd]; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hk.le
  have h2 : E ^ 2 ≤ 1.101 ^ 2 := pow_le_pow_left₀ hE0.le hE 2
  have h3 : E ^ 3 ≤ 1.101 ^ 3 := pow_le_pow_left₀ hE0.le hE 3
  have h1 : E ^ 1 ≤ 1.101 ^ 1 := by simpa using hE
  have a : 6 * (E / 360) ^ 3 / 0.029 ^ 4 + 6 * (E / 360) * (E / 10080) / 0.029 ^ 3 + E / 302400 / 0.029 ^ 2 = E ^ 3 * (6 / 360 ^ 3 / 0.029 ^ 4) + E ^ 2 * (6 / 360 / 10080 / 0.029 ^ 3) + E ^ 1 * (1 / 302400 / 0.029 ^ 2) := by ring
  rw [a]
  have b0 : E ^ 3 * (6 / 360 ^ 3 / 0.029 ^ 4) ≤ 1.101 ^ 3 * (6 / 360 ^ 3 / 0.029 ^ 4) :=
    mul_le_mul_of_nonneg_right h3 (by norm_num)
  have b1 : E ^ 2 * (6 / 360 / 10080 / 0.029 ^ 3) ≤ 1.101 ^ 2 * (6 / 360 / 10080 / 0.029 ^ 3) :=
    mul_le_mul_of_nonneg_right h2 (by norm_num)
  have b2 : E ^ 1 * (1 / 302400 / 0.029 ^ 2) ≤ 1.101 ^ 1 * (1 / 302400 / 0.029 ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (by norm_num)
  have bb : (1.101 : ℝ) ^ 3 * (6 / 360 ^ 3 / 0.029 ^ 4) + (1.101 : ℝ) ^ 2 * (6 / 360 / 10080 / 0.029 ^ 3) + (1.101 : ℝ) ^ 1 * (1 / 302400 / 0.029 ^ 2) ≤ 0.3292 := by norm_num
  linarith

section sup

variable (S : SupKData k b kp ξ₁ ζ₁ β)
include S

theorem SupKData.Phi0_low2 {s : ℝ} (hs : s ≤ 81 / 4) : 0.029 * k ≤ Phi0 k (ξ₁ ^ 2) s := by
  have hk := S.kd.hk
  have h1 := Phi0_ge (k := k) hk.le (show ξ₁ ^ 2 ≤ 81 / 4 by linarith [S.xi_sq_le]) hs
  have h2 := S.Pf_a_ge
  nlinarith [mul_nonneg hk.le (show (0 : ℝ) ≤ Pf (ξ₁ ^ 2) - 9 / 10 by linarith)]

/-- Outer near zone `t ≤ 4.5`: `|T| ≤ 0.4485/k` and `|T'| ≤ 0.05487/k`. -/
theorem SupKData.near2 {s : ℝ} (hs1 : -(11 / 10) ≤ s) (hs2 : s ≤ 81 / 4) :
    |Tk k ξ₁ ζ₁ β s| ≤ 0.4485 / k ∧ |Tk1 k ξ₁ ζ₁ β s| ≤ 0.05487 / k := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have ha := S.xi_sq_le
  have hc := S.zeta_sq_le
  have hq := S.beta_sq_le
  have hφ : (0 : ℝ) < 0.029 * k := by positivity
  have hlow : ∀ s, -(11 / 10) ≤ s → s ≤ 81 / 4 → 0.029 * k ≤ Phi0 k (ξ₁ ^ 2) s :=
    fun s _ hs => S.Phi0_low2 hs
  have ha' : -(11 / 10) ≤ ξ₁ ^ 2 := by nlinarith [sq_nonneg ξ₁]
  have hq1 : -(11 / 10) ≤ -β ^ 2 := by linarith
  have hq2 : -β ^ 2 ≤ 81 / 4 := by nlinarith [sq_nonneg β]
  have hc1 : -(11 / 10) ≤ ζ₁ ^ 2 := by nlinarith [sq_nonneg ζ₁]
  have hc2 : ζ₁ ^ 2 ≤ 81 / 4 := by linarith
  have h1 := Tf0_abs_leG hpos hk.le (by norm_num : (0 : ℝ) ≤ 11 / 10) hφ hlow ha' hq1 hq2 hc1 hc2
    hs1 hs2
  have h2 := Tf1_abs_leG hpos hk.le (by norm_num : (0 : ℝ) ≤ 11 / 10) hφ hlow ha' hq1 hq2 hc1 hc2
    hs1 hs2
  have m2 := M2cG_sup2 hk
  have m3 := M3cG_sup2 hk
  have e1 : (0.4485 : ℝ) / k = 0.897 / k / 2 := by ring
  have e2 : (0.05487 : ℝ) / k ≥ 0.3292 / k / 6 := by
    rw [ge_iff_le, div_div, div_le_div_iff₀ (by positivity) hk]; nlinarith
  unfold Tk Tk1
  constructor
  · rw [e1]; linarith
  · linarith

/-- The slope `D = Ψ[ζ₁², -β²]` lies in `[0, 2.444/k]`. -/
theorem SupKData.Dc_bounds : 0 ≤ Dc k ξ₁ ζ₁ β ∧ Dc k ξ₁ ζ₁ β ≤ 2.444 / k := by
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
  · have h := Dt0_abs_leG (Uu := 1681 / 100) hpos hk.le (by norm_num : (0 : ℝ) ≤ 11 / 10)
      (show (0 : ℝ) < 0.03538 * k by positivity)
      (fun s _ hs => S.Phi0_low hs) (show -(11 / 10) ≤ ξ₁ ^ 2 by nlinarith [sq_nonneg ξ₁])
      (show -(11 / 10) ≤ -β ^ 2 by linarith) (show -β ^ 2 ≤ 1681 / 100 by nlinarith [sq_nonneg β])
      (show -(11 / 10) ≤ ζ₁ ^ 2 by linarith) (show ζ₁ ^ 2 ≤ 1681 / 100 by linarith)
    exact (le_abs_self _).trans (h.trans (M1cG_sup hk))

/-- `k_p Ψ(c) = c (c - a)`. -/
theorem SupKData.Psi0_c : kp * Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) = ζ₁ ^ 2 * (ζ₁ ^ 2 - ξ₁ ^ 2) := by
  have hpos := S.kd.Phi0_pos
  have e5 := S.kd.Phi0_c
  have p1 : Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) * Phi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) = 1 := by
    unfold Psi0; field_simp [(hpos _).ne']
  linear_combination (-Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2)) * e5 + ζ₁ ^ 2 * (ζ₁ ^ 2 - ξ₁ ^ 2) * p1


/-- `T(s) (s - c)(s + β²) = Ψ(s) - D s - (Ψ(c) - c D)`. -/
theorem SupKData.Tk_mul (s : ℝ) :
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
theorem SupKData.Tk1_mul (s : ℝ) :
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



/-- On the tail `Ψ' J = 1 + Ψ G'`. -/
theorem SupKData.Psi1_mul (s : ℝ) :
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


theorem SupKData.Psi0_c_bounds :
    0 ≤ Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) - ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β ∧
      Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) ≤ 28.27 / k := by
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

/-- Tail: `J = b - G ≥ 0.69 k` and `0 ≤ Ψ ≤ s/(0.69 k)`. -/
theorem SupKData.tail_Psi {s : ℝ} (hs : 81 / 4 ≤ s) :
    0.69 * k ≤ b - Gf0 k s ∧ Psi0 k (ξ₁ ^ 2) s * (b - Gf0 k s) = s - ξ₁ ^ 2 ∧
      0 ≤ Psi0 k (ξ₁ ^ 2) s ∧ Psi0 k (ξ₁ ^ 2) s ≤ s / (0.69 * k) := by
  have hk := S.kd.hk
  have hpos := S.kd.Phi0_pos
  have h1 := Gf0_le_tail hk.le hs
  have hJ : 0.69 * k ≤ b - Gf0 k s := by linarith [S.hb]
  have hm := S.kd.Phi0_mul' s
  have hP : Psi0 k (ξ₁ ^ 2) s * (b - Gf0 k s) = s - ξ₁ ^ 2 := by
    rw [← hm]; unfold Psi0; field_simp [(hpos s).ne']
  have h0 : 0 ≤ Psi0 k (ξ₁ ^ 2) s := by unfold Psi0; exact (one_div_pos.mpr (hpos s)).le
  refine ⟨hJ, hP, h0, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ξ₁, mul_nonneg h0 (sub_nonneg.mpr hJ)]

/-- The denominator on the tail. -/
theorem SupKData.tail_den {s : ℝ} (hs : 81 / 4 ≤ s) :
    0 < (s - ζ₁ ^ 2) * (s + β ^ 2) ∧ s ^ 3 ≤ (s - ζ₁ ^ 2) * (s + β ^ 2) * (s + 6.8) := by
  have hc := S.zeta_sq_le
  have hc0 : 0 ≤ ζ₁ ^ 2 := sq_nonneg _
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg _
  have h1 : 0 < s - ζ₁ ^ 2 := by linarith
  have h2 : s ^ 2 ≤ (s - ζ₁ ^ 2) * (s + 6.8) := by nlinarith
  refine ⟨by positivity, ?_⟩
  have h3 : s * s ^ 2 ≤ (s + β ^ 2) * ((s - ζ₁ ^ 2) * (s + 6.8)) :=
    mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  nlinarith

/-- Tail bound for `T`. -/
theorem SupKData.tail_T {s : ℝ} (hs : 81 / 4 ≤ s) :
    |Tk k ξ₁ ζ₁ β s| ≤ (2.444 * s + 28.27) * (s + 6.8) / (k * s ^ 3) := by
  have hk := S.kd.hk
  obtain ⟨hJ, -, hP0, hP1⟩ := S.tail_Psi hs
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  obtain ⟨hC0, hC1⟩ := S.Psi0_c_bounds
  obtain ⟨hX, hX3⟩ := S.tail_den hs
  have id := S.Tk_mul s
  have hs0 : 0 < s := by linarith
  have hc0 : 0 ≤ ζ₁ ^ 2 := sq_nonneg _
  have u1 : s / (0.69 * k) ≤ (2.444 * s + 28.27) / k := by
    rw [div_le_div_iff₀ (by positivity) hk]; nlinarith
  have u2 : Dc k ξ₁ ζ₁ β * s ≤ 2.444 * s / k := by
    have := mul_le_mul_of_nonneg_right hD1 hs0.le
    calc Dc k ξ₁ ζ₁ β * s ≤ 2.444 / k * s := this
      _ = 2.444 * s / k := by ring
  have u3 : 2.444 * s / k + 28.27 / k = (2.444 * s + 28.27) / k := by ring
  have hcD : 0 ≤ ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β := mul_nonneg hc0 hD0
  have hDs : 0 ≤ Dc k ξ₁ ζ₁ β * s := mul_nonneg hD0 hs0.le
  have hB : |Tk k ξ₁ ζ₁ β s| * ((s - ζ₁ ^ 2) * (s + β ^ 2)) ≤ (2.444 * s + 28.27) / k := by
    rw [← abs_of_pos hX, ← abs_mul, id, abs_le]
    constructor <;> linarith
  have hs3 : 0 < s ^ 3 := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc |Tk k ξ₁ ζ₁ β s| * (k * s ^ 3)
      ≤ |Tk k ξ₁ ζ₁ β s| * (k * ((s - ζ₁ ^ 2) * (s + β ^ 2) * (s + 6.8))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX3 hk.le) (abs_nonneg _)
    _ = |Tk k ξ₁ ζ₁ β s| * ((s - ζ₁ ^ 2) * (s + β ^ 2)) * (k * (s + 6.8)) := by ring
    _ ≤ (2.444 * s + 28.27) / k * (k * (s + 6.8)) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
    _ = (2.444 * s + 28.27) * (s + 6.8) := by field_simp

/-- Tail bound for `Ψ'`. -/
theorem SupKData.tail_Psi1 {t : ℝ} (ht : 9 / 2 ≤ t) :
    |Psi1 k (ξ₁ ^ 2) (t ^ 2)| ≤ (1.4493 + 6.068 / t) / k := by
  have hk := S.kd.hk
  have ht0 : 0 < t := by linarith
  have hs : (81 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
  obtain ⟨hJ, -, hP0, hP1⟩ := S.tail_Psi hs
  have hG := Gf1_tail hk.le ht
  have e := S.Psi1_mul (t ^ 2)
  have hJ0 : 0 < b - Gf0 k (t ^ 2) := by linarith [mul_pos (by norm_num : (0 : ℝ) < 0.69) hk]
  have h1 : |Psi1 k (ξ₁ ^ 2) (t ^ 2)| * (b - Gf0 k (t ^ 2)) ≤ 1 + 4.1868 / t := by
    rw [← abs_of_pos hJ0, ← abs_mul, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hP0]
    have h2 : Psi0 k (ξ₁ ^ 2) (t ^ 2) * |Gf1 k (t ^ 2)|
        ≤ t ^ 2 / (0.69 * k) * (26 / 9 * k / t ^ 3) :=
      mul_le_mul hP1 hG (abs_nonneg _) (by positivity)
    have e2 : t ^ 2 / (0.69 * k) * (26 / 9 * k / t ^ 3) = (26 / 9 / 0.69) / t := by
      field_simp
    have h3 : (26 / 9 / 0.69 : ℝ) / t ≤ 4.1868 / t :=
      div_le_div_of_nonneg_right (by norm_num) ht0.le
    linarith
  have h4 : |Psi1 k (ξ₁ ^ 2) (t ^ 2)| * (0.69 * k) ≤ 1 + 4.1868 / t :=
    (mul_le_mul_of_nonneg_left hJ (abs_nonneg _)).trans h1
  rw [le_div_iff₀ hk]
  have h5 : (0 : ℝ) ≤ 1 / t := by positivity
  have e3 : (4.1868 : ℝ) / t = 4.1868 * (1 / t) := by ring
  have e4 : (6.068 : ℝ) / t = 6.068 * (1 / t) := by ring
  rw [e3] at h4
  rw [e4]
  nlinarith

/-- Tail bound for `T'`. -/
theorem SupKData.tail_T1 {t : ℝ} (ht : 9 / 2 ≤ t) :
    |Tk1 k ξ₁ ζ₁ β (t ^ 2)|
      ≤ ((3.8933 + 6.068 / t) + 2 * (2.444 * t ^ 2 + 28.27) * (t ^ 2 + 6.8) / t ^ 4)
          * (t ^ 2 + 6.8) / (k * t ^ 6) := by
  have hk := S.kd.hk
  have ht0 : 0 < t := by linarith
  have hs : (81 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
  have hs0 : (0 : ℝ) < t ^ 2 := by positivity
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  obtain ⟨hX, hX3⟩ := S.tail_den hs
  have hT := S.tail_T hs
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
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (3.8933 + 6.068 / t) / k
      + (2.444 * t ^ 2 + 28.27) * (t ^ 2 + 6.8) / (k * (t ^ 2) ^ 3) * (2 * t ^ 2) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have h1 : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2)) ≤ B := by
    rw [← abs_of_pos hX, ← abs_mul]
    have e : Tk1 k ξ₁ ζ₁ β (t ^ 2) * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2))
        = Psi1 k (ξ₁ ^ 2) (t ^ 2) - Dc k ξ₁ ζ₁ β - Tk k ξ₁ ζ₁ β (t ^ 2) * w := by linarith
    rw [e]
    have a1 : |Tk k ξ₁ ζ₁ β (t ^ 2) * w|
        ≤ (2.444 * t ^ 2 + 28.27) * (t ^ 2 + 6.8) / (k * (t ^ 2) ^ 3) * (2 * t ^ 2) := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul hT hw1 hw0 (by positivity)
    have a2 : |Dc k ξ₁ ζ₁ β| ≤ 2.444 / k := by rw [abs_of_nonneg hD0]; exact hD1
    have a3 := abs_sub (Psi1 k (ξ₁ ^ 2) (t ^ 2) - Dc k ξ₁ ζ₁ β) (Tk k ξ₁ ζ₁ β (t ^ 2) * w)
    have a4 := abs_sub (Psi1 k (ξ₁ ^ 2) (t ^ 2)) (Dc k ξ₁ ζ₁ β)
    have e5 : (3.8933 + 6.068 / t) / k = (1.4493 + 6.068 / t) / k + 2.444 / k := by ring
    rw [hB, e5]
    linarith
  have key : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3 ≤ B * (t ^ 2 + 6.8) := by
    calc |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3
        ≤ |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2) * (t ^ 2 + 6.8)) :=
          mul_le_mul_of_nonneg_left hX3 (abs_nonneg _)
      _ = |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * ((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2)) * (t ^ 2 + 6.8) := by
          ring
      _ ≤ B * (t ^ 2 + 6.8) := mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e6 : |Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (k * t ^ 6)
      = k * (|Tk1 k ξ₁ ζ₁ β (t ^ 2)| * (t ^ 2) ^ 3) := by ring
  rw [e6]
  have e7 : ((3.8933 + 6.068 / t) + 2 * (2.444 * t ^ 2 + 28.27) * (t ^ 2 + 6.8) / t ^ 4)
      * (t ^ 2 + 6.8) = k * (B * (t ^ 2 + 6.8)) := by
    rw [hB]; field_simp
  rw [e7]
  exact mul_le_mul_of_nonneg_left key hk.le

end sup

end LatticeFracture

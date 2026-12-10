/-
# Numeric tools for the analytic supersonic proof: sharper Taylor bounds and root location

* `cos_le_octic`, `sin_le_nonic`: the next Taylor bounds after `cos_ge_sextic`, `sin_ge_septic`.
* `KernelData.xi_gt/_lt`, `KernelData.zeta_gt/_lt`: the wave number `ξ₁` of the free chain and
  the root `ζ₁` of the bonded chain are located by the sign of the dispersion function at a
  trial point.
-/
import LatticeFracture.WienerHopf.SoftG3
import LatticeFracture.WienerHopf.Kernel

namespace LatticeFracture

open Set Real

theorem cos_le_octic {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have hd : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - cos y)
      (-(2 * y / 2) + 4 * y ^ 3 / 24 - 6 * y ^ 5 / 720 + 8 * y ^ 7 / 40320 + sin y) y := fun y => by
    have h1 := (((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720)).add
      ((hasDerivAt_pow 8 y).div_const 40320)).sub (hasDerivAt_cos y)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := x) hd (by simp) (fun y hy _ => by
    have := sin_ge_septic hy.le; linarith) hx le_rfl
  linarith

theorem sin_le_nonic {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have hd : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - sin y)
      (1 - 3 * y ^ 2 / 6 + 5 * y ^ 4 / 120 - 7 * y ^ 6 / 5040 + 9 * y ^ 8 / 362880 - cos y) y :=
    fun y => by
    have h1 := (((((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).sub ((hasDerivAt_pow 7 y).div_const 5040)).add
      ((hasDerivAt_pow 9 y).div_const 362880)).sub (hasDerivAt_sin y)
    exact h1.congr_deriv (by norm_num)
  have := nonneg_of_deriv_nonneg (L := x) hd (by simp) (fun y hy _ => by
    have := cos_le_octic hy.le; linarith) hx le_rfl
  linarith

variable {k b kp ξ₁ ζ₁ : ℝ}

/-- A trial point with positive dispersion function lies left of the wave number. -/
theorem KernelData.xi_gt (h : KernelData k b kp ξ₁ ζ₁) {x : ℝ}
    (hx : 0 < 2 * k * (1 - cos x) - b * x ^ 2) : x < ξ₁ := by
  by_contra hc
  rcases eq_or_lt_of_le (not_lt.mp hc) with e | l
  · rw [← e] at hx; linarith [h.free_root]
  · linarith [h.free_neg x l]

/-- A positive trial point with negative dispersion function lies right of the wave number. -/
theorem KernelData.xi_lt (h : KernelData k b kp ξ₁ ζ₁) {x : ℝ} (hx0 : 0 < x)
    (hx : 2 * k * (1 - cos x) - b * x ^ 2 < 0) : ξ₁ < x := by
  by_contra hc
  rcases eq_or_lt_of_le (not_lt.mp hc) with e | l
  · rw [e] at hx; linarith [h.free_root]
  · linarith [h.free_pos x hx0 l]

theorem KernelData.zeta_gt (h : KernelData k b kp ξ₁ ζ₁) {x : ℝ}
    (hx : 0 < kp + (2 * k * (1 - cos x) - b * x ^ 2)) : x < ζ₁ := by
  by_contra hc
  rcases eq_or_lt_of_le (not_lt.mp hc) with e | l
  · rw [← e] at hx; linarith [h.bond_root]
  · linarith [h.bond_neg x l]

theorem KernelData.zeta_lt (h : KernelData k b kp ξ₁ ζ₁) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : kp + (2 * k * (1 - cos x) - b * x ^ 2) < 0) : ζ₁ < x := by
  by_contra hc
  rcases eq_or_lt_of_le (not_lt.mp hc) with e | l
  · rw [e] at hx; linarith [h.bond_root]
  · linarith [h.bond_pos x hx0 l]

end LatticeFracture

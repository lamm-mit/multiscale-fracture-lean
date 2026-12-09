/-
# Explicit bounds for soft glue (`k_p ≤ k`)

First explicit (constant-free) estimates on the roots of the lattice symbols in the regime
`k/4 ≤ m w² < k`, `0 < k_p ≤ k`.  They replace compactness constants in the admissibility
argument.

* `sinh_ge_cubic`, `cosh_sub_one_ge_quartic`: `sinh y ≥ y + y³/6`, `cosh x - 1 ≥ x²/2 + x⁴/24`.
* `beta_fourth_le`: the decay rate `β` of the profile ahead of the tip satisfies
  `k β⁴ / 12 ≤ k_p`; in particular `β⁴ ≤ 12` for `k_p ≤ k`.
* `KernelData.zeta_sq_le`: the bonded wavenumber satisfies `b ζ₁² ≤ k_p + 4k`; in particular
  `ζ₁² ≤ 20` for `k_p ≤ k ≤ 4b`.
* `KernelData.xi_sq_le`: `b ξ₁² ≤ 4k`, so `ξ₁² ≤ 16` for `k ≤ 4b`.
-/
import LatticeFracture.WienerHopf.WeakRoots

namespace LatticeFracture

theorem sinh_ge_cubic {y : ℝ} (hy : 0 ≤ y) : y + y ^ 3 / 6 ≤ Real.sinh y := by
  have hmono : MonotoneOn (fun x : ℝ => Real.sinh x - x - x ^ 3 / 6) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x _
      have hd : HasDerivAt (fun x : ℝ => Real.sinh x - x - x ^ 3 / 6)
          (Real.cosh x - 1 - 3 * x ^ 2 / 6) x := by
        have h1 := ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id' x)).sub
          ((hasDerivAt_pow 3 x).div_const 6)
        exact h1.congr_deriv (by norm_num)
      rw [hd.deriv]
      have := half_sq_le_cosh_sub_one x
      linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp at this
  linarith

theorem cosh_sub_one_ge_quartic (x : ℝ) : x ^ 2 / 2 + x ^ 4 / 24 ≤ Real.cosh x - 1 := by
  have h1 : Real.cosh x = 2 * Real.sinh (x / 2) ^ 2 + 1 := by
    have := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, Real.cosh_sq] at this
    linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = |x / 2| := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact abs_nonneg _
  have h2 : Real.sinh (x / 2) ^ 2 = Real.sinh y ^ 2 := by
    rw [hy]
    rcases le_total 0 (x / 2) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sinh_neg, neg_sq]
  have h3 := sinh_ge_cubic hy0
  have h4 : (y + y ^ 3 / 6) ^ 2 ≤ Real.sinh y ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have h5 : y ^ 2 = x ^ 2 / 4 := by rw [hy, sq_abs]; ring
  have h6 : y ^ 4 = x ^ 4 / 16 := by
    have : y ^ 4 = (y ^ 2) ^ 2 := by ring
    rw [this, h5]; ring
  have h7 : y ^ 2 + y ^ 4 / 3 ≤ (y + y ^ 3 / 6) ^ 2 := by
    have : (y + y ^ 3 / 6) ^ 2 = y ^ 2 + y ^ 4 / 3 + (y ^ 3) ^ 2 / 36 := by ring
    rw [this]
    have : 0 ≤ (y ^ 3) ^ 2 / 36 := by positivity
    linarith
  rw [h1, h2]
  rw [h5, h6] at h7
  linarith

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- The decay rate ahead of the tip: `k β⁴ / 12 ≤ k_p`. -/
theorem beta_fourth_le (hk : 0 < k) (hbk : b < k)
    (hβ : kp = 2 * k * (Real.cosh β - 1) - b * β ^ 2) : k * β ^ 4 / 12 ≤ kp := by
  have h1 := cosh_sub_one_ge_quartic β
  have h2 : 2 * k * (β ^ 2 / 2 + β ^ 4 / 24) ≤ 2 * k * (Real.cosh β - 1) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : b * β ^ 2 ≤ k * β ^ 2 := mul_le_mul_of_nonneg_right hbk.le (sq_nonneg β)
  rw [hβ]
  nlinarith

theorem beta_fourth_le_twelve (hk : 0 < k) (hbk : b < k) (hkp : kp ≤ k)
    (hβ : kp = 2 * k * (Real.cosh β - 1) - b * β ^ 2) : β ^ 4 ≤ 12 := by
  have h := beta_fourth_le hk hbk hβ
  have h2 : k * β ^ 4 ≤ k * 12 := by linarith
  exact le_of_mul_le_mul_left h2 hk

/-- The bonded wavenumber: `b ζ₁² ≤ k_p + 4k`. -/
theorem KernelData.zeta_sq_le (h : KernelData k b kp ξ₁ ζ₁) : b * ζ₁ ^ 2 ≤ kp + 4 * k := by
  have h1 := h.bond_root
  have h2 := Real.neg_one_le_cos ζ₁
  have h3 : 2 * k * (1 - Real.cos ζ₁) ≤ 2 * k * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.hk])
  linarith

theorem KernelData.zeta_sq_le_twenty (h : KernelData k b kp ξ₁ ζ₁) (hkp : kp ≤ k)
    (hb : k / 4 ≤ b) : ζ₁ ^ 2 ≤ 20 := by
  have h1 := h.zeta_sq_le
  have h2 : b * ζ₁ ^ 2 ≤ b * 20 := by linarith
  exact le_of_mul_le_mul_left h2 h.hb

/-- The free wavenumber: `b ξ₁² ≤ 4k`. -/
theorem KernelData.xi_sq_le (h : KernelData k b kp ξ₁ ζ₁) : b * ξ₁ ^ 2 ≤ 4 * k := by
  have h1 := h.free_root
  have h2 := Real.neg_one_le_cos ξ₁
  have h3 : 2 * k * (1 - Real.cos ξ₁) ≤ 2 * k * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.hk])
  linarith

theorem KernelData.xi_sq_le_sixteen (h : KernelData k b kp ξ₁ ζ₁) (hb : k / 4 ≤ b) :
    ξ₁ ^ 2 ≤ 16 := by
  have h1 := h.xi_sq_le
  have h2 : b * ξ₁ ^ 2 ≤ b * 16 := by linarith
  exact le_of_mul_le_mul_left h2 h.hb

end LatticeFracture

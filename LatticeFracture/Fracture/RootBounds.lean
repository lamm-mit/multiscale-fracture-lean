/-
# The slope of a solution from a bound of the bond strains

Behind the tip the slope `U1` of a solution of the affine problem is controlled by the bond
strains: some point of `[t - 1, t]` has slope equal to the strain of the bond `t - 1`, and the
slope changes at the rate (bond force difference)`/b`.
-/
import LatticeFracture.Fracture.AffMonotone

namespace LatticeFracture

open Set Filter Topology MeasureTheory

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

theorem affBond_abs_le (hk₁ : 0 ≤ k₁) (hkk : k₁ ≤ k) {S s : ℝ}
    (hS : |U (s + 1) - U s| ≤ S) : |affBond k k₁ ηs d U s| ≤ k * S + (k - k₁) * |d| := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hS
  obtain ⟨e1, e2⟩ := abs_le.mp hS
  have hd := abs_nonneg d
  obtain ⟨d1, d2⟩ := abs_le.mp (le_refl |d|)
  have hκ : 0 ≤ k - k₁ := by linarith
  have a1 : k₁ * (U (s + 1) - U s) ≤ k₁ * S := mul_le_mul_of_nonneg_left e2 hk₁
  have a2 : k₁ * (-S) ≤ k₁ * (U (s + 1) - U s) := mul_le_mul_of_nonneg_left e1 hk₁
  have a3 : (k - k₁) * (U (s + 1) - U s) ≤ (k - k₁) * S := mul_le_mul_of_nonneg_left e2 hκ
  have a4 : (k - k₁) * (-S) ≤ (k - k₁) * (U (s + 1) - U s) := mul_le_mul_of_nonneg_left e1 hκ
  have a5 : (k - k₁) * d ≤ (k - k₁) * |d| := mul_le_mul_of_nonneg_left d2 hκ
  have a6 : (k - k₁) * (-|d|) ≤ (k - k₁) * d := mul_le_mul_of_nonneg_left d1 hκ
  have a7 : 0 ≤ k₁ * S := mul_nonneg hk₁ hS0
  have a8 : 0 ≤ (k - k₁) * |d| := mul_nonneg hκ hd
  unfold affBond
  by_cases hs : s ∈ Ici ηs
  · rw [if_pos hs]; refine abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [if_neg hs]; refine abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **The slope from the strains.**  If the bond strains are at most `S` on `[t - 2, t]`
(`t ≤ 0`), then `|U1 t| ≤ S + 2 (k S + (k - k₁)|d|) / b`. -/
theorem AffSol.slope_abs_le (h : AffSol k k₁ kp b ηs d ε E U U1) (hk₁ : 0 ≤ k₁) (hkk : k₁ ≤ k)
    (hb : 0 < b) {S t : ℝ} (ht : t ≤ 0)
    (hS : ∀ s, t - 2 ≤ s → s ≤ t → |U (s + 1) - U s| ≤ S) :
    |U1 t| ≤ S + 2 * (k * S + (k - k₁) * |d|) / b := by
  have hc := h.cont
  obtain ⟨τ, hτ, hτe⟩ := exists_hasDerivAt_eq_slope U U1 (by linarith : t - 1 < t)
    hc.continuousOn (fun x _ => h.deriv x)
  have e0 : U1 τ = U (t - 1 + 1) - U (t - 1) := by
    rw [hτe, sub_add_cancel, show t - (t - 1) = 1 by ring, div_one]
  have b0 : |U1 τ| ≤ S := by rw [e0]; exact hS (t - 1) (by linarith) (by linarith)
  have hint : IntervalIntegrable (fun x => rhsA k k₁ kp ηs d U x / b) volume τ t := by
    have hsh : IntervalIntegrable (fun x => affBond k k₁ ηs d U (x - 1)) volume τ t := by
      simpa using (h.affBond_integrable (τ - 1) (t - 1)).comp_sub_right 1
    have hi := ((h.affBond_integrable τ t).sub hsh).div_const b
    refine hi.congr ?_
    rw [Set.uIoc_of_le hτ.2.le]
    intro x hx
    show (affBond k k₁ ηs d U x - affBond k k₁ ηs d U (x - 1)) / b = rhsA k k₁ kp ηs d U x / b
    rw [rhsA_eq_affBond k k₁ kp ηs d U (by linarith [hx.2])]
  have key := integral_eq_of_hasDerivAt_off_countable U1
    (fun x => rhsA k k₁ kp ηs d U x / b) (a := τ) (b := t) h.count h.cont1.continuousOn
    (fun x hx => h.deriv2 x hx.2) hint
  have bd : ‖∫ x in τ..t, rhsA k k₁ kp ηs d U x / b‖
      ≤ 2 * (k * S + (k - k₁) * |d|) / b * |t - τ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le hτ.2.le] at hx
    rw [rhsA_eq_affBond k k₁ kp ηs d U (by linarith [hx.2]), Real.norm_eq_abs, abs_div,
      abs_of_pos hb]
    refine div_le_div_of_nonneg_right ?_ hb.le
    have a1 := affBond_abs_le (ηs := ηs) (d := d) hk₁ hkk
      (hS x (by linarith [hx.1, hτ.1]) hx.2)
    have a2 := affBond_abs_le (ηs := ηs) (d := d) hk₁ hkk (s := x - 1)
      (hS (x - 1) (by linarith [hx.1, hτ.1]) (by linarith [hx.2]))
    have := abs_sub (affBond k k₁ ηs d U x) (affBond k k₁ ηs d U (x - 1))
    linarith
  rw [key, Real.norm_eq_abs] at bd
  have hS0 : 0 ≤ S := (abs_nonneg _).trans b0
  have hC : 0 ≤ 2 * (k * S + (k - k₁) * |d|) / b := by
    have := abs_nonneg d
    have : 0 ≤ (k - k₁) * |d| := mul_nonneg (by linarith) this
    have : 0 ≤ k * S := mul_nonneg (by linarith) hS0
    positivity
  have hl : |t - τ| ≤ 1 := by rw [abs_of_pos (by linarith [hτ.2])]; linarith [hτ.1]
  have := mul_le_mul_of_nonneg_left hl hC
  have e : U1 t = U1 τ + (U1 t - U1 τ) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

end LatticeFracture

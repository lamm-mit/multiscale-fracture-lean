/-
# The matched cubic

The window companion and its integrals are linear in the coefficients `(α, β')` of the cubic
test function.  The matched cubic `(alphaM, 1)` makes the denominator `sysN` vanish
(`sysN_matched`); its coefficients are combinations of those of the basis cubics `(1, 0)`
and `(0, 1)`.
-/
import LatticeFracture.Analytic.SysCross

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real intervalIntegral

variable (k kp b ω ηs L α β' : ℝ)

theorem winV_lin (t : ℝ) :
    winV k b ω ηs L α β' t = α * winV k b ω ηs L 1 0 t + β' * winV k b ω ηs L 0 1 t := by
  unfold winV; exact compV_cubic_lin k b ω ηs L α β' t

theorem winV1_lin (t : ℝ) :
    winV1 k b ω ηs L α β' t = α * winV1 k b ω ηs L 1 0 t + β' * winV1 k b ω ηs L 0 1 t := by
  unfold winV1; exact compV1_cubic_lin k b ω ηs L α β' t

theorem sysN_lin :
    sysN k b ω ηs L α β'
      = α * sysN k b ω ηs L 1 0 - β' * (k * winV k b ω ηs L 0 1 (ηs + 1)) := by
  unfold sysN; rw [winV_lin k b ω ηs L α β']; ring

theorem sysGamM_lin :
    sysGamM k b ω ηs L α β'
      = α * sysGamM k b ω ηs L 1 0 + β' * sysGamM k b ω ηs L 0 1 := by
  unfold sysGamM; rw [winV1_lin k b ω ηs L α β']; ring

/-- The first coefficient of the matched cubic. -/
noncomputable def alphaM : ℝ := k * winV k b ω ηs L 0 1 (ηs + 1) / sysN k b ω ηs L 1 0

variable {k kp b ω ηs L α β'}

theorem sysN_matched (hN : sysN k b ω ηs L 1 0 ≠ 0) :
    sysN k b ω ηs L (alphaM k b ω ηs L) 1 = 0 := by
  rw [sysN_lin]; unfold alphaM; field_simp; ring

theorem winV_continuous (hω : ω ≠ 0) : Continuous (winV k b ω ηs L α β') :=
  compV_continuous' hω cubT_hasDerivAt cubT2_hasDerivAt

theorem winV_nonneg (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hωb : ω ^ 2 * b = k)
    (hα : 0 ≤ α) (hβ : 0 ≤ β') {t : ℝ} (h1 : ηs ≤ t) (h2 : t ≤ ηs + 1) :
    0 ≤ winV k b ω ηs L α β' t :=
  compV_cubic_nonneg hk hω hωπ hωb hα hβ h1 h2

theorem alphaM_nonneg (hk : 0 < k) (hω : 0 < ω) (hωπ : ω ≤ π) (hωb : ω ^ 2 * b = k)
    (hN : 0 < sysN k b ω ηs L 1 0) : 0 ≤ alphaM k b ω ηs L :=
  div_nonneg (mul_nonneg hk.le
    (winV_nonneg hk.ne' hω hωπ hωb le_rfl zero_le_one (by linarith) le_rfl)) hN.le

/-- Integrals of the window companion against a continuous weight are linear in `(α, β')`. -/
theorem winV_integral_lin (hω : ω ≠ 0) {w : ℝ → ℝ} (hw : Continuous w) :
    ∫ t in ηs..(ηs + 1), winV k b ω ηs L α β' t * w t
      = α * (∫ t in ηs..(ηs + 1), winV k b ω ηs L 1 0 t * w t)
        + β' * ∫ t in ηs..(ηs + 1), winV k b ω ηs L 0 1 t * w t := by
  have e : (fun t => winV k b ω ηs L α β' t * w t)
      = fun t => α * (winV k b ω ηs L 1 0 t * w t) + β' * (winV k b ω ηs L 0 1 t * w t) := by
    funext t; rw [winV_lin k b ω ηs L α β']; ring
  have e2 : ∫ t in ηs..(ηs + 1),
        α * (winV k b ω ηs L 1 0 t * w t) + β' * (winV k b ω ηs L 0 1 t * w t)
      = (∫ t in ηs..(ηs + 1), α * (winV k b ω ηs L 1 0 t * w t))
        + ∫ t in ηs..(ηs + 1), β' * (winV k b ω ηs L 0 1 t * w t) :=
    intervalIntegral.integral_add
      ((continuous_const.mul ((winV_continuous hω).mul hw)).intervalIntegrable _ _)
      ((continuous_const.mul ((winV_continuous hω).mul hw)).intervalIntegrable _ _)
  rw [e, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem sMv_lin (hω : ω ≠ 0) :
    sMv k b ω ηs L α β' = α * sMv k b ω ηs L 1 0 + β' * sMv k b ω ηs L 0 1 := by
  have := winV_integral_lin (k := k) (b := b) (ηs := ηs) (L := L) (α := α) (β' := β') hω
    (w := fun _ => 1) continuous_const
  simpa [sMv] using this

theorem sCv_lin (hω : ω ≠ 0) (ψ ξ₁ : ℝ) :
    sCv k b ω ηs L α β' ψ ξ₁
      = α * sCv k b ω ηs L 1 0 ψ ξ₁ + β' * sCv k b ω ηs L 0 1 ψ ξ₁ :=
  winV_integral_lin hω (w := fun t => cos (ψ + ξ₁ * (ηs + 1) - ξ₁ * t)) (by fun_prop)

theorem sWvE_lin (hω : ω ≠ 0) :
    sWvE k b ω ηs L α β' = α * sWvE k b ω ηs L 1 0 + β' * sWvE k b ω ηs L 0 1 :=
  winV_integral_lin hω (w := fun t => expW ηs (t + 1)) (expW_continuous.comp (by fun_prop))

theorem sRvI_eq (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hωb : ω ^ 2 * b = k)
    (hα : 0 ≤ α) (hβ : 0 ≤ β') :
    sRvI k b ω ηs L α β'
      = ∫ t in ηs..(ηs + 1), winV k b ω ηs L α β' t * (exp (3 * t) + exp (3 * (t - 1))) := by
  unfold sRvI
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by linarith : ηs ≤ ηs + 1)] at ht
  simp only [abs_of_nonneg (winV_nonneg hk hω hωπ hωb hα hβ ht.1 ht.2)]

theorem sRvI_lin (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hωb : ω ^ 2 * b = k)
    (hα : 0 ≤ α) (hβ : 0 ≤ β') :
    sRvI k b ω ηs L α β' = α * sRvI k b ω ηs L 1 0 + β' * sRvI k b ω ηs L 0 1 := by
  rw [sRvI_eq hk hω hωπ hωb hα hβ, sRvI_eq hk hω hωπ hωb zero_le_one le_rfl,
    sRvI_eq hk hω hωπ hωb le_rfl zero_le_one]
  exact winV_integral_lin hω.ne' (w := fun t => exp (3 * t) + exp (3 * (t - 1))) (by fun_prop)

theorem sysEv_lin (hω : ω ≠ 0) (ρ ψ ξ₁ : ℝ) :
    sysEv k b ω ηs L α β' ρ ψ ξ₁
      = α * sysEv k b ω ηs L 1 0 ρ ψ ξ₁ + β' * sysEv k b ω ηs L 0 1 ρ ψ ξ₁ := by
  unfold sysEv; rw [sMv_lin hω, sCv_lin hω]; ring

end LatticeFracture

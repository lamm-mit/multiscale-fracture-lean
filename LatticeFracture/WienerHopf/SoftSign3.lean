/-
# Sign of the emitted strain and the one-sided speed limit, for `k_p ≤ k/100`

The statements of `SoftStretch` (section `sign`) with the pinning stiffness allowed up to
`k/100`, from `soft_glue_admissible_sign_100`.
-/
import LatticeFracture.WienerHopf.SoftAdmissible3
import LatticeFracture.WienerHopf.SoftStretch

namespace LatticeFracture

section sign

variable {k m w : ℝ}

/-- **The emitted strain has the sign of the tip stretch, soft glue.**  For every steady
crack with `0 < k_p ≤ k/100` (tip displacement `U 0 = -r`), `ε r > 0`: a crack opened by
tension emits tensile strain. -/
theorem soft_glue_strain_sign_100 (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 100 * kp ≤ k) {r : ℝ} (hr : r ≠ 0)
    {ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) : 0 < ε * r := by
  obtain ⟨ε', c₀', A', φ', C', δ', V, V1, V2, hV, -, hs⟩ :=
    soft_glue_admissible_sign_100 (k := k) (m := m) (w := w) hk hlo hhi hkp hK hr
  have hUV := steady_crack_unique hk hlo hhi hkp h hV
  rw [← hUV] at hV
  rw [h.strain_unique hV]
  exact hs

/-- **Speed limit with only stretches bounded, soft glue.**  For `0 < k_p ≤ k/100` and
tip stretch `r > 0`: if no bond of the steady crack is stretched beyond `d_on`
(compressions are not restricted), then `k_p r² < (k - m w²) d_on²`. -/
theorem subdon_speed_limit_soft_100 (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 100 * kp ≤ k) {r : ℝ} (hr : 0 < r)
    {ε c₀ A ξ₁ φ C δ don : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2)
    (hd : ∀ η, U (η + 1) - U η ≤ don) :
    kp * r ^ 2 < (k - m * w ^ 2) * don ^ 2 := by
  have hs := soft_glue_strain_sign_100 hk hlo hhi hkp hK hr.ne' h
  have hε : 0 ≤ ε := (pos_of_mul_pos_left hs hr.le).le
  exact subdon_speed_limit_tensile hk hlo hhi hkp hr.ne' h hε hd

end sign

end LatticeFracture

/-
# The local sound speed governs the lattice crack

For the bilinear (biharmonic) lattice whose bonds in the travelling tip zone stay on the
small-stretch branch, the steady crack is the crack of the harmonic `k₀` chain.  Consequences:

* `steady_crack_subsonic`: a steady lattice crack (decay ahead, one-wave wake) is always
  slower than the sound speed `√(k₀/m)` of the bonds at the tip;
* `supersonic_lattice_crack`: in a chain that softens at large stretch (`k₁ < m w² < k₀`) the
  steady crack exists and runs faster than the large-stretch sound speed `√(k₁/m)`, with the
  exact harmonic resistance, which does not depend on `k₁` or `d_on`.
-/
import LatticeFracture.Fracture.BiharmonicExistence

namespace LatticeFracture

section

variable {k m kp w r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}

/-- **The limiting speed is the local sound speed.**  Every steady lattice crack with a
one-wave wake has `m w² < k`. -/
theorem LatticeCrackSolution.mw_sq_lt (hk : 0 < k)
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) : m * w ^ 2 < k := by
  have hd := h.disp
  have hc := Real.one_sub_sq_div_two_lt_cos h.ξ₁_ne
  have hx : 0 < ξ₁ ^ 2 := by have := h.ξ₁_ne; positivity
  have h1 : 2 * k * (1 - Real.cos ξ₁) < k * ξ₁ ^ 2 := by nlinarith
  by_contra hcon
  push Not at hcon
  nlinarith [mul_le_mul_of_nonneg_right hcon hx.le]

/-- The same in terms of the speed: `w < √(k/m)`. -/
theorem steady_crack_subsonic (hk : 0 < k) (hm : 0 < m) (hw : 0 < w)
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) : w < Real.sqrt (k / m) := by
  rw [Real.lt_sqrt hw.le, lt_div_iff₀ hm]
  have := h.mw_sq_lt hk
  linarith

end

/-- **Supersonic crack in the softening lattice.**  Bilinear lattice with spring constant
`k₀` below `d_on` and `k₁` above, at a speed with `k₁ < m w²` and `k₀/4 ≤ m w² < k₀`: the
crack is faster than the large-stretch sound speed `√(k₁/m)` and slower than the small-stretch
sound speed `√(k₀/m)`; there is `r₀ > 0` such that for every tip stretch `|r| ≤ r₀` a steady
crack exists whose bonds all stay below `d_on`, and its energy release per bond is the exact
resistance of the harmonic `k₀` lattice (independent of `k₁` and `d_on`). -/
theorem supersonic_lattice_crack {k₀ k₁ m kp w don : ℝ} (hk : 0 < k₀) (hm : 0 < m)
    (hw : 0 < w) (hlo : k₀ / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k₀) (hsuper : k₁ < m * w ^ 2)
    (hkp : 0 < kp) (hdon : 0 < don) :
    Real.sqrt (k₁ / m) < w ∧ w < Real.sqrt (k₀ / m) ∧
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, |r| ≤ r₀ →
      ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
        SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon.le) m kp w U U1 U2 ∧
        LatticeCrackSolution k₀ m kp w r ε c₀ A (freeWavenumber k₀ m w) φ C δ U U1 U2 ∧
        (∀ η, U (η + 1) - U η ≤ don) ∧
        (k₀ - m * w ^ 2) / 2 * ε ^ 2 = latticeResistance k₀ m kp w r := by
  refine ⟨?_, ?_, biharmonic_crack_exists k₁ hk hlo hhi hkp hdon⟩
  · rw [Real.sqrt_lt' hw, div_lt_iff₀ hm]; linarith
  · rw [Real.lt_sqrt hw.le, lt_div_iff₀ hm]; linarith

end LatticeFracture

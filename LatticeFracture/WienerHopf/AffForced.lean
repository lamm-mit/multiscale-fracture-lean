/-
# The affine problem as a harmonic crack with a force behind the tip

A solution of the affine problem with crossing bond `ηs ≤ -1` solves the equation of the
harmonic chain (all bonds of stiffness `k`, glue ahead of the tip) with the force `defS`
behind the tip: the deficit of the soft bonds.  The force vanishes from `ηs + 1` on.
-/
import LatticeFracture.WienerHopf.ForcedCrack
import LatticeFracture.Fracture.EnergyAffine

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Deficit force of the soft bonds: the bonds `(η, η + 1)` with `η < ηs` carry
`k₁ e + (k - k₁) d` instead of `k e`. -/
noncomputable def defS (k k₁ d ηs : ℝ) (U : ℝ → ℝ) (η : ℝ) : ℝ :=
  -((k - k₁) * ((if η < ηs then U (η + 1) - U η - d else 0)
    - (if η - 1 < ηs then U η - U (η - 1) - d else 0)))

theorem defS_eq_zero {k k₁ d ηs : ℝ} {U : ℝ → ℝ} {η : ℝ} (h : ηs + 1 ≤ η) :
    defS k k₁ d ηs U η = 0 := by
  unfold defS
  rw [if_neg (by linarith), if_neg (by linarith)]
  ring

theorem abs_defS_le {k k₁ d ηs N : ℝ} {U : ℝ → ℝ} (hk : k₁ ≤ k)
    (hN : ∀ t, t < ηs → |U (t + 1) - U t - d| ≤ N) (η : ℝ) :
    |defS k k₁ d ηs U η| ≤ 2 * (k - k₁) * N := by
  have hκ : 0 ≤ k - k₁ := by linarith
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN (ηs - 1) (by linarith))
  have h1 : |if η < ηs then U (η + 1) - U η - d else 0| ≤ N := by
    split_ifs with h
    · exact hN η h
    · simpa using hN0
  have h2 : |if η - 1 < ηs then U η - U (η - 1) - d else 0| ≤ N := by
    split_ifs with h
    · have := hN (η - 1) h
      rwa [sub_add_cancel] at this
    · simpa using hN0
  unfold defS
  rw [abs_neg, abs_mul, abs_of_nonneg hκ]
  have := abs_sub (if η < ηs then U (η + 1) - U η - d else 0)
    (if η - 1 < ηs then U η - U (η - 1) - d else 0)
  nlinarith

/-- **The affine solution is a forced harmonic crack.** -/
theorem AffSol.forcedCrack {k k₁ kp b ηs d ε m w : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b = m * w ^ 2) (hb0 : b ≠ 0)
    (hηs : ηs ≤ -1) (hE : ∀ η ∈ E, η ≤ 0) :
    ForcedCrack k m kp w (E \ {0}) U U1 (fun η => rhsA k k₁ kp ηs d U η / b)
      (defS k k₁ d ηs U) where
  deriv := h.deriv
  deriv2 η h0 hη := h.deriv2 η (fun hm => hη ⟨hm, h0⟩)
  cont1 := h.cont1
  free η h0 _ := by
    rw [← hb, mul_div_cancel₀ _ hb0]
    unfold rhsA rhsS kapS defS
    have e1 : (ηs ≤ η) = ¬ (η < ηs) := propext not_lt.symm
    have e2 : (ηs ≤ η - 1) = ¬ (η - 1 < ηs) := propext not_lt.symm
    simp only [e1, e2, if_neg (not_lt.mpr h0.le)]
    by_cases h1 : η < ηs <;> by_cases h2 : η - 1 < ηs <;>
      simp only [h1, h2, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> ring
  bonded η h0 := by
    rw [← hb, mul_div_cancel₀ _ hb0]
    unfold rhsA rhsS kapS
    rw [if_pos (by linarith : ηs ≤ η), if_pos (by linarith : ηs ≤ η - 1), if_pos h0,
      if_pos (by linarith : ηs ≤ η), if_pos (by linarith : ηs ≤ η - 1)]
    ring

end LatticeFracture

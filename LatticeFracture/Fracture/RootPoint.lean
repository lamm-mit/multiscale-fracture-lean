/-
# The slope condition at a root from a pointwise comparison of neighbouring bonds

`AffSol.slope_of_pointwise`: if on `[ηs, ηs + 2]` every bond is stretched at least as much as
the bond one spacing ahead, the strain slope condition of `AffSol.pattern_of_root` holds.
`AffSol.window_ge_next`: at a root the pointwise comparison for a window bond, from the
Dirichlet lower bound of the window strain (`AffSol.window_dirichlet_ge`).
-/
import LatticeFracture.Fracture.RootSlope
import LatticeFracture.Fracture.WindowDirichlet

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- **Slope condition from the pointwise comparison.** -/
theorem AffSol.slope_of_pointwise (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : 0 < b)
    (hk : 0 ≤ k) (hηs : ηs + 2 ≤ -1)
    (hpt : ∀ t, ηs ≤ t → t ≤ ηs + 2 → U (t + 1 + 1) - U (t + 1) ≤ U (t + 1) - U t) :
    ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0 := by
  intro s h1 h2
  have key := h.slope_strain hb.ne' h1 (by linarith)
  have hi : 0 ≤ ∫ t in (s - 1)..s, ((U (t + 1) - U t) - (U (t + 1 + 1) - U (t + 1))) :=
    intervalIntegral.integral_nonneg (by linarith) (fun t ht => by
      have := hpt t (by linarith [ht.1]) (by linarith [ht.2])
      linarith)
  have : 0 ≤ b * (U1 s - U1 (s + 1)) := by rw [key]; exact mul_nonneg hk hi
  have := nonneg_of_mul_nonneg_right this hb
  linarith

/-- **A window bond against the bond one spacing ahead, at a root.**  `m` is the gap of the
bond at `ηs + 1` below `d`, `c` the drop from the bond at `ηs + 1` to the bond at `x + 1`,
`R` an upper bound of the drive of the window. -/
theorem AffSol.window_ge_next (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2)
    (hb : 0 < b) (hk : 0 < k) {ν R x m c : ℝ} (hν : 0 < ν) (hπ : ν ≤ π)
    (hνb : ν ^ 2 * b = 2 * k) (hφ : U (ηs + 1) - U ηs = d)
    (hx1 : ηs ≤ x) (hx2 : x ≤ ηs + 1)
    (hhi : ∀ t, ηs < t → t < ηs + 1 →
      k * (U (t + 2) - U (t + 1) - d) + k₁ * (U t - U (t - 1) - d) ≤ R)
    (hm : U (ηs + 2) - U (ηs + 1) ≤ d - m)
    (hnext : U (x + 2) - U (x + 1) ≤ U (ηs + 2) - U (ηs + 1) - c)
    (hs : sin (ν * (x - ηs)) ≤ sin ν) (hsν : 0 < sin ν)
    (hcond : R * (sin (ν * (ηs + 1 - x)) + sin (ν * (x - ηs)) - sin ν)
      ≤ 2 * k * ((sin ν - sin (ν * (x - ηs))) * m + c * sin ν)) :
    U (x + 2) - U (x + 1) ≤ U (x + 1) - U x := by
  have key := h.window_dirichlet_ge hηs hb hν hπ hνb hx1 hx2 hhi
  rw [hφ, sub_self, mul_zero, zero_mul, zero_add] at key
  have p : 0 ≤ (d - m - (U (ηs + 2) - U (ηs + 1))) * (sin ν - sin (ν * (x - ηs))) :=
    mul_nonneg (by linarith) (by linarith)
  have q : 0 ≤ 2 * k * sin ν * ((U (x + 1) - U x) - (U (x + 2) - U (x + 1))) := by
    have e : 2 * k * sin ν * ((U (x + 1) - U x) - (U (x + 2) - U (x + 1)))
        = 2 * k * (U (x + 1) - U x - d) * sin ν
          + 2 * k * sin ν * (d - (U (x + 2) - U (x + 1))) := by ring
    rw [e]
    have a1 : 2 * k * sin ν * (U (ηs + 2) - U (ηs + 1) - c)
        ≤ 2 * k * sin ν * (U (ηs + 2) - U (ηs + 1) - c) := le_rfl
    have a2 : 2 * k * sin ν * (U (x + 2) - U (x + 1))
        ≤ 2 * k * sin ν * (U (ηs + 2) - U (ηs + 1) - c) :=
      mul_le_mul_of_nonneg_left hnext (by positivity)
    nlinarith [mul_nonneg hk.le p]
  have := nonneg_of_mul_nonneg_right q (by positivity : 0 < 2 * k * sin ν)
  linarith

end LatticeFracture

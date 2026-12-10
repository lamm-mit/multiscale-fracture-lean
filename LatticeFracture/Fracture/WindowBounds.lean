/-
# The strain on the window from the multiple of the harmonic crack and the rest

`AffSol.window_strain_le/_ge` with their inputs expressed by the quantities of the bound system:
the bonds right of the window are the multiple `c` of the harmonic strain up to the rest weight,
the bonds one spacing behind the window are wake bonds.
-/
import LatticeFracture.Fracture.WindowDirichlet

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- The strain of a bond right of the window is the multiple of the harmonic strain up to the
rest at its two ends. -/
theorem strain_right_close {H wt : ℝ → ℝ} {c f1 s : ℝ}
    (hD : ∀ s, ηs + 1 ≤ s → |U s - c * H s| ≤ wt s) (hs : ηs + 1 ≤ s)
    (hf1 : wt s + wt (s + 1) ≤ f1) :
    |(U (s + 1) - U s) - c * (H (s + 1) - H s)| ≤ f1 := by
  have h1 := hD s hs
  have h2 := hD (s + 1) (by linarith)
  have e : (U (s + 1) - U s) - c * (H (s + 1) - H s)
      = (U (s + 1) - c * H (s + 1)) - (U s - c * H s) := by ring
  rw [e]
  have := abs_sub (U (s + 1) - c * H (s + 1)) (U s - c * H s)
  linarith

/-- **Upper bound of the strain on the window.** -/
theorem AffSol.window_le_wt (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2)
    (hb : 0 < b) (hk : 0 < k) (hk₁ : 0 ≤ k₁) {ν ρ cc M : ℝ} (hν : 0 < ν) (hπ : ν ≤ π / 2)
    (hνb : ν ^ 2 * b = 2 * k) (hc : 2 * sin (ν / 2) ≤ (1 + cc) * sin ν) (hcc : 0 ≤ cc)
    {H wt : ℝ → ℝ} {c f1 glo qL e1U : ℝ}
    (hD : ∀ s, ηs + 1 ≤ s → |U s - c * H s| ≤ wt s)
    (hf1 : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → wt s + wt (s + 1) ≤ f1)
    (hwake : ∀ t, ηs ≤ t → t ≤ ηs + 1 → glo ≤ U t - U (t - 1) - d)
    (hq : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → qL ≤ c * (H (s + 1) - H s))
    (hρ : 2 * k * ρ ≤ k * (qL - d - f1) + k₁ * glo)
    (he1 : c * (H (ηs + 2) - H (ηs + 1)) - d + f1 ≤ e1U)
    (h1 : U (ηs + 1) - U ηs - d ≤ M) (h2 : e1U ≤ M)
    (h3 : (U (ηs + 1) - U ηs - d - ρ) + cc * (e1U - ρ) ≤ M - ρ)
    (h4 : cc * (U (ηs + 1) - U ηs - d - ρ) + (e1U - ρ) ≤ M - ρ) {x : ℝ}
    (hx1 : ηs ≤ x) (hx2 : x ≤ ηs + 1) : U (x + 1) - U x - d ≤ M := by
  have hstr : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 →
      |(U (s + 1) - U s) - c * (H (s + 1) - H s)| ≤ f1 := fun s hs1 hs2 =>
    strain_right_close hD hs1 (hf1 s hs1 hs2)
  have e2 : ηs + 1 + 1 = ηs + 2 := by ring
  have hh1 : U (ηs + 2) - U (ηs + 1) - d ≤ e1U := by
    have := (abs_le.mp (hstr (ηs + 1) le_rfl (by linarith))).2
    rw [e2] at this
    linarith
  refine h.window_strain_le hηs hb hk hν hπ hνb hc hx1 hx2 (ρ := ρ) ?_ h1 (hh1.trans h2) ?_ ?_
  · intro t ht1 ht2
    have a := (abs_le.mp (hstr (t + 1) (by linarith) (by linarith))).1
    have q := hq (t + 1) (by linarith) (by linarith)
    have g := hwake t ht1.le ht2.le
    rw [show t + 1 + 1 = t + 2 by ring] at a q
    nlinarith [mul_le_mul_of_nonneg_left g hk₁]
  · nlinarith [mul_le_mul_of_nonneg_left hh1 hcc]
  · nlinarith [mul_le_mul_of_nonneg_left hh1 hcc]

/-- **Lower bound of the strain on the window.** -/
theorem AffSol.window_ge_wt (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2)
    (hb : 0 < b) (hk : 0 < k) (hk₁ : 0 ≤ k₁) {ν ρ cc m : ℝ} (hν : 0 < ν) (hπ : ν ≤ π / 2)
    (hνb : ν ^ 2 * b = 2 * k) (hc : 2 * sin (ν / 2) ≤ (1 + cc) * sin ν) (hcc : 0 ≤ cc)
    {H wt : ℝ → ℝ} {c f1 ghi qU e1L : ℝ}
    (hD : ∀ s, ηs + 1 ≤ s → |U s - c * H s| ≤ wt s)
    (hf1 : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → wt s + wt (s + 1) ≤ f1)
    (hwake : ∀ t, ηs ≤ t → t ≤ ηs + 1 → U t - U (t - 1) - d ≤ ghi)
    (hq : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → c * (H (s + 1) - H s) ≤ qU)
    (hρ : k * (qU - d + f1) + k₁ * ghi ≤ 2 * k * ρ)
    (he1 : e1L ≤ c * (H (ηs + 2) - H (ηs + 1)) - d - f1)
    (h1 : m ≤ U (ηs + 1) - U ηs - d) (h2 : m ≤ e1L)
    (h3 : m - ρ ≤ (U (ηs + 1) - U ηs - d - ρ) + cc * (e1L - ρ))
    (h4 : m - ρ ≤ cc * (U (ηs + 1) - U ηs - d - ρ) + (e1L - ρ)) {x : ℝ}
    (hx1 : ηs ≤ x) (hx2 : x ≤ ηs + 1) : m ≤ U (x + 1) - U x - d := by
  have hstr : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 →
      |(U (s + 1) - U s) - c * (H (s + 1) - H s)| ≤ f1 := fun s hs1 hs2 =>
    strain_right_close hD hs1 (hf1 s hs1 hs2)
  have e2 : ηs + 1 + 1 = ηs + 2 := by ring
  have hh1 : e1L ≤ U (ηs + 2) - U (ηs + 1) - d := by
    have := (abs_le.mp (hstr (ηs + 1) le_rfl (by linarith))).1
    rw [e2] at this
    linarith
  refine h.window_strain_ge hηs hb hk hν hπ hνb hc hx1 hx2 (ρ := ρ) ?_ h1 (h2.trans hh1) ?_ ?_
  · intro t ht1 ht2
    have a := (abs_le.mp (hstr (t + 1) (by linarith) (by linarith))).2
    have q := hq (t + 1) (by linarith) (by linarith)
    have g := hwake t ht1.le ht2.le
    rw [show t + 1 + 1 = t + 2 by ring] at a q
    nlinarith [mul_le_mul_of_nonneg_left g hk₁]
  · nlinarith [mul_le_mul_of_nonneg_left hh1 hcc]
  · nlinarith [mul_le_mul_of_nonneg_left hh1 hcc]

end LatticeFracture

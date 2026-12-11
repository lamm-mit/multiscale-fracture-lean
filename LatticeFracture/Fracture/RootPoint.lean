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

set_option maxHeartbeats 800000 in
/-- **A window cell at a root.**  The bonds right of the window are within `δ` of a profile `G`;
the bond next to the window is below `d` by `m`, and on the cell the profile has dropped by `c`. -/
theorem AffSol.window_cell (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2) (hb : 0 < b)
    (hk : 0 < k) (hk₁ : 0 ≤ k₁)
    {ν cc R δ m c σ g x : ℝ} {G : ℝ → ℝ} (hν : 0 < ν) (hπ : ν ≤ π / 2) (hνb : ν ^ 2 * b = 2 * k)
    (hc : 2 * sin (ν / 2) ≤ (1 + cc) * sin ν)
    (hφ : U (ηs + 1) - U ηs = d)
    (hG : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → |U (s + 1) - U s - G s| ≤ δ)
    (hg : ∀ s, s ≤ ηs → U (s + 1) - U s - d ≤ g)
    (hR : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → k * (G s + δ - d) + k₁ * g ≤ R) (hR0 : 0 ≤ R)
    (hm : G (ηs + 1) ≤ d - m) (hm0 : 0 ≤ m) (hδ0 : 0 ≤ δ)
    (hx1 : ηs ≤ x) (hx2 : x ≤ ηs + 1) (hσ : sin (ν * (x - ηs)) ≤ σ * sin ν) (hσ1 : σ ≤ 1)
    (hGc : G (x + 1) ≤ G (ηs + 1) - c)
    (hcond : R * cc ≤ 2 * k * ((1 - σ) * m + c - (1 + σ) * δ)) :
    U (x + 1 + 1) - U (x + 1) ≤ U (x + 1) - U x := by
  have hpi := pi_pos
  have hsν : 0 < sin ν := sin_pos_of_pos_of_lt_pi hν (by linarith)
  have hG0 := abs_le.mp (hG (ηs + 1) le_rfl (by linarith))
  rw [show ηs + 1 + 1 = ηs + 2 by ring] at hG0
  have hGt := abs_le.mp (hG (x + 1) (by linarith) (by linarith))
  have hp := sin_pair_bounds (θ₁ := ν * (ηs + 1 - x)) (θ₂ := ν * (x - ηs))
    (mul_nonneg hν.le (by linarith)) (mul_nonneg hν.le (by linarith))
    (by rw [show ν * (ηs + 1 - x) + ν * (x - ηs) = ν by ring]; exact hπ)
  rw [show ν * (ηs + 1 - x) + ν * (x - ηs) = ν by ring] at hp
  obtain ⟨-, -, -, p4⟩ := hp
  have hs0 : 0 ≤ sin (ν * (x - ηs)) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hν.le (by linarith))
      (by nlinarith [mul_le_mul_of_nonneg_left (show x - ηs ≤ 1 by linarith) hν.le])
  have hsag : R * (sin (ν * (ηs + 1 - x)) + sin (ν * (x - ηs)) - sin ν) ≤ R * cc * sin ν := by
    have : sin (ν * (ηs + 1 - x)) + sin (ν * (x - ηs)) - sin ν ≤ cc * sin ν := by linarith
    have := mul_le_mul_of_nonneg_left this hR0
    linarith
  have hhi : ∀ u, ηs < u → u < ηs + 1 →
      k * (U (u + 2) - U (u + 1) - d) + k₁ * (U u - U (u - 1) - d) ≤ R := by
    intro u hu1 hu2
    have a1 := abs_le.mp (hG (u + 1) (by linarith) (by linarith))
    have a2 := hg (u - 1) (by linarith)
    have a3 := hR (u + 1) (by linarith) (by linarith)
    rw [show u + 1 + 1 = u + 2 by ring] at a1
    rw [show u - 1 + 1 = u by ring] at a2
    have b1 : k * (U (u + 2) - U (u + 1) - d) ≤ k * (G (u + 1) + δ - d) :=
      mul_le_mul_of_nonneg_left (by linarith [a1.2]) hk.le
    have b2 : k₁ * (U u - U (u - 1) - d) ≤ k₁ * g := mul_le_mul_of_nonneg_left a2 hk₁
    linarith
  have D := h.window_dirichlet_ge hηs hb hν (by linarith) hνb hx1 hx2 hhi
  rw [show U (ηs + 1) - U ηs - d = 0 by linarith] at D
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = d - G (ηs + 1) := ⟨_, rfl⟩
  have hAm : m ≤ A := by rw [hA]; linarith
  have h2k : (0 : ℝ) ≤ 2 * k := by linarith
  have p1 : -(A + δ) * sin (ν * (x - ηs)) ≤ (U (ηs + 2) - U (ηs + 1) - d) * sin (ν * (x - ηs)) :=
    mul_le_mul_of_nonneg_right (by rw [hA]; linarith [hG0.1]) hs0
  have p2 : (A + δ) * sin (ν * (x - ηs)) ≤ (A + δ) * (σ * sin ν) :=
    mul_le_mul_of_nonneg_left hσ (by linarith)
  have p1' := mul_le_mul_of_nonneg_left p1 h2k
  have p2' := mul_le_mul_of_nonneg_left p2 h2k
  have T3 : (-(2 * k * (A + δ) * σ) - R * cc) * sin ν ≤ 2 * k * (U (x + 1) - U x - d) * sin ν := by
    linarith
  have q1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAm (show 0 ≤ 1 - σ by linarith)) h2k
  have T1 : 2 * k * (U (x + 1 + 1) - U (x + 1) - d) ≤ 2 * k * (-A - c + δ) :=
    mul_le_mul_of_nonneg_left (by rw [hA]; linarith [hGt.2]) h2k
  have T12 : 2 * k * (U (x + 1 + 1) - U (x + 1) - d) ≤ -(2 * k * (A + δ) * σ) - R * cc := by
    linarith
  have T12s := mul_le_mul_of_nonneg_right T12 hsν.le
  have key : (U (x + 1 + 1) - U (x + 1)) * (2 * k * sin ν) ≤ (U (x + 1) - U x) * (2 * k * sin ν) := by
    linarith
  exact le_of_mul_le_mul_right key (by positivity)

/-- **Slope condition at a root from two window cells.** -/
theorem AffSol.slope_of_cells (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -3) (hb : 0 < b)
    (hk : 0 < k) (hk₁ : 0 ≤ k₁)
    {ν cc R δ m c₂ xs σ g : ℝ} {G : ℝ → ℝ} (hν : 0 < ν) (hπ : ν ≤ π / 2) (hνb : ν ^ 2 * b = 2 * k)
    (hc : 2 * sin (ν / 2) ≤ (1 + cc) * sin ν)
    (hφ : U (ηs + 1) - U ηs = d)
    (hG : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → |U (s + 1) - U s - G s| ≤ δ)
    (hWW : ∀ t, ηs + 1 ≤ t → t ≤ ηs + 2 → U (t + 1 + 1) - U (t + 1) ≤ U (t + 1) - U t)
    (hg : ∀ s, s ≤ ηs → U (s + 1) - U s - d ≤ g)
    (hR : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → k * (G s + δ - d) + k₁ * g ≤ R) (hR0 : 0 ≤ R)
    (hm : G (ηs + 1) ≤ d - m) (hm0 : 0 ≤ m) (hδ0 : 0 ≤ δ)
    (hxs0 : 0 ≤ xs) (hxs1 : xs ≤ 1) (hσ : sin (ν * xs) ≤ σ * sin ν) (hσ1 : σ ≤ 1)
    (hG1 : ∀ y, 0 ≤ y → y ≤ xs → G (ηs + 1 + y) ≤ G (ηs + 1))
    (hG2 : ∀ y, xs ≤ y → y ≤ 1 → G (ηs + 1 + y) ≤ G (ηs + 1) - c₂)
    (hc1 : R * cc ≤ 2 * k * ((1 - σ) * m - (1 + σ) * δ))
    (hc2 : R * cc ≤ 2 * k * (c₂ - 2 * δ)) :
    ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0 := by
  have hpi := pi_pos
  refine h.slope_of_pointwise hb hk.le (by linarith) (fun t ht1 ht2 => ?_)
  rcases le_total (ηs + 1) t with c | c
  · exact hWW t c ht2
  have hy0 : 0 ≤ t - ηs := by linarith
  have hy1 : t - ηs ≤ 1 := by linarith
  have et : t + 1 = ηs + 1 + (t - ηs) := by ring
  rcases le_total (t - ηs) xs with cy | cy
  · have g1 := hG1 _ hy0 cy
    rw [← et] at g1
    refine h.window_cell (by linarith) hb hk hk₁ hν hπ hνb hc hφ hG hg hR hR0 hm hm0 hδ0 ht1 c
      (σ := σ) (c := 0) ?_ hσ1 (by linarith) (by linarith)
    refine le_trans (sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_) hσ
    · nlinarith [mul_nonneg hν.le hy0]
    · nlinarith [mul_le_mul_of_nonneg_left hxs1 hν.le]
    · exact mul_le_mul_of_nonneg_left cy hν.le
  · have g2 := hG2 _ cy hy1
    rw [← et] at g2
    refine h.window_cell (by linarith) hb hk hk₁ hν hπ hνb hc hφ hG hg hR hR0 hm hm0 hδ0 ht1 c
      (σ := 1) (c := c₂) ?_ le_rfl g2 (by linarith)
    rw [one_mul]
    refine sin_le_sin_of_le_of_le_pi_div_two ?_ hπ ?_
    · nlinarith [mul_nonneg hν.le hy0]
    · nlinarith [mul_le_mul_of_nonneg_left hy1 hν.le]

end LatticeFracture

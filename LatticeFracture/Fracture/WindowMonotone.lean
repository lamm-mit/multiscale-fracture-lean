/-
# A comparison principle for the strain slope behind a supersonic crack

The bonds are a truss with moving masses: behind the tip `m w² e'' = Δ f` for the strain `e`
and the bond force `f`, so the slope `p = -e'` is a positive average of the slopes within one
spacing, with weights (bond stiffness)/(m w²).  Here the region is the softened part (`η < a`,
stiffness `k₁`) together with ONE stiff spacing (`a ≤ η < a + 1`, stiffness `k`).  The total
weight inside the region is at most `(3k/4 + k₁/4)/(m w²)`.  If that is below one, the sign of
the slope on the next spacing `[a + 1, a + 2]` is inherited by the whole region:
the strain is monotone behind the switch bond (`window_monotone`).
-/
import LatticeFracture.Fracture.TentContraction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LatticeFracture

open Set

/-- A lower bound of the slope gives a lower bound of the drop over any interval. -/
theorem drop_ge_len {e p : ℝ → ℝ} (he : ∀ x, HasDerivAt e (-p x) x) {x y μ : ℝ} (hxy : x ≤ y)
    (h : ∀ t, x ≤ t → t ≤ y → μ ≤ p t) : μ * (y - x) ≤ e x - e y := by
  have hd : ∀ t, HasDerivAt (fun t => -e t) (p t) t := fun t => by
    have h1 : HasDerivAt (fun t => -e t) (-(-p t)) t := (he t).fun_neg
    rwa [neg_neg] at h1
  have := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc x y) (f := fun t => -e t)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (C := μ)
    (fun t ht => by
      rw [(hd t).deriv]
      have ht' := interior_subset ht
      exact h t ht'.1 ht'.2)
    x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
  linarith

theorem integral_affine (c₀ c₁ u v : ℝ) :
    ∫ s in u..v, (c₀ + c₁ * s) = c₀ * (v - u) + c₁ * ((v ^ 2 - u ^ 2) / 2) := by
  have h1 : IntervalIntegrable (fun _ : ℝ => c₀) MeasureTheory.volume u v :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun s : ℝ => c₁ * s) MeasureTheory.volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  rw [smul_eq_mul]; ring

/-- **Comparison principle on the softened region plus one stiff spacing.** -/
theorem window_monotone {e p f : ℝ → ℝ} {a b k k₁ q q₂ B : ℝ} (hk₁ : 0 ≤ k₁) (hkk : k₁ ≤ k)
    (hb : 3 / 4 * k + 1 / 4 * k₁ < b)
    (hfi : ∀ u v : ℝ, IntervalIntegrable (fun s => f s - f (s + 1)) MeasureTheory.volume u v)
    (he : ∀ x, HasDerivAt e (-p x) x)
    (hp : ∀ η, η < a + 1 → b * p η = ∫ s in (η - 1)..η, (f s - f (s + 1)))
    (hfs : ∀ s, s < a → f s = k₁ * e s + q)
    (hfw : ∀ s, a ≤ s → s ≤ a + 2 → f s = k * e s + q₂)
    (hjump : k * e a + q₂ ≤ k₁ * e a + q)
    (hpw : ∀ s, a + 1 ≤ s → s ≤ a + 2 → 0 ≤ p s)
    (hB : ∀ η, η < a + 1 → -B ≤ p η) :
    ∀ η, η < a + 1 → 0 ≤ p η := by
  have hk : 0 ≤ k := hk₁.trans hkk
  have hb0 : 0 < b := lt_of_le_of_lt (by positivity) hb
  set S : Set ℝ := p '' Iio (a + 1) with hS
  set M : ℝ := sInf S with hM
  have hbdd : BddBelow S := ⟨-B, by rintro _ ⟨x, hx, rfl⟩; exact hB x hx⟩
  have M_le : ∀ η, η < a + 1 → M ≤ p η := fun η hη => csInf_le hbdd (mem_image_of_mem _ hη)
  by_contra hcon
  push Not at hcon
  obtain ⟨η₀, hη₀, hneg⟩ := hcon
  have hMneg : M < 0 := lt_of_le_of_lt (M_le η₀ hη₀) hneg
  have hpM : ∀ x, x ≤ a + 2 → M ≤ p x := by
    intro x hx
    by_cases h : x < a + 1
    · exact M_le x h
    · exact le_trans hMneg.le (hpw x (not_lt.mp h) hx)
  -- drops
  have dropM : ∀ x y, x ≤ y → y ≤ a + 2 → M * (y - x) ≤ e x - e y := fun x y hxy hy =>
    drop_ge_len he hxy fun t _ ht => hpM t (by linarith)
  have drop0 : ∀ x y, a + 1 ≤ x → x ≤ y → y ≤ a + 2 → 0 ≤ e x - e y := by
    intro x y hx hxy hy
    have := drop_ge_len he (μ := 0) hxy fun t ht1 ht2 => hpw t (by linarith) (by linarith)
    linarith
  -- the three kinds of cells
  have cell0 : ∀ s, s ≤ a - 1 → k₁ * M ≤ f s - f (s + 1) := by
    intro s hs
    have hd := dropM s (s + 1) (by linarith) (by linarith)
    have h1 : f (s + 1) ≤ k₁ * e (s + 1) + q := by
      by_cases h : s + 1 < a
      · exact (hfs _ h).le
      · have : s + 1 = a := le_antisymm (by linarith) (not_lt.mp h)
        rw [this, hfw a le_rfl (by linarith)]; exact hjump
    rw [hfs s (by linarith)]
    nlinarith
  have cell2 : ∀ s, a ≤ s → s ≤ a + 1 → M * (k * (a + 1 - s)) ≤ f s - f (s + 1) := by
    intro s hs1 hs2
    have hd1 := dropM s (a + 1) hs2 (by linarith)
    have hd2 := drop0 (a + 1) (s + 1) le_rfl (by linarith) (by linarith)
    rw [hfw s hs1 (by linarith), hfw (s + 1) (by linarith) (by linarith)]
    have : M * (a + 1 - s) ≤ e s - e (s + 1) := by linarith
    nlinarith
  have cell1 : ∀ s, a - 1 ≤ s → s ≤ a →
      M * (k₁ * (a - s) + k * (s + 1 - a)) ≤ f s - f (s + 1) := by
    intro s hs1 hs2
    by_cases h : s < a
    · have hd1 := dropM s a hs2 (by linarith)
      have hd2 := dropM a (s + 1) (by linarith) (by linarith)
      rw [hfs s h, hfw (s + 1) (by linarith) (by linarith)]
      nlinarith
    · have hsa : s = a := le_antisymm hs2 (not_lt.mp h)
      have := cell2 s (by linarith) (by linarith)
      rw [hsa] at this ⊢
      linarith
  have step : ∀ η, η < a + 1 → (3 / 4 * k + 1 / 4 * k₁) * M ≤ b * p η := by
    intro η hη
    rw [hp η hη]
    rcases le_or_gt η (a - 1) with hA | hA
    · -- all cells soft
      have := intervalIntegral.integral_mono_on (a := η - 1) (b := η) (by linarith)
        (intervalIntegrable_const (c := k₁ * M)) (hfi _ _)
        (fun s hs => cell0 s (by linarith [hs.2]))
      have e1 : ∫ _ in (η - 1)..η, k₁ * M = k₁ * M := by simp
      rw [e1] at this
      nlinarith
    rcases le_or_gt η a with hBc | hC
    · -- soft cells, then straddling cells
      rw [← intervalIntegral.integral_add_adjacent_intervals (hfi (η - 1) (a - 1)) (hfi (a - 1) η)]
      have i1 := intervalIntegral.integral_mono_on (a := η - 1) (b := a - 1) (by linarith)
        (intervalIntegrable_const (c := k₁ * M)) (hfi _ _)
        (fun s hs => cell0 s hs.2)
      have e1 : ∫ _ in (η - 1)..(a - 1), k₁ * M = k₁ * M * (a - η) := by simp; ring
      have hgi : IntervalIntegrable (fun s : ℝ => M * (k₁ * a + k * (1 - a)) + M * (k - k₁) * s)
          MeasureTheory.volume (a - 1) η :=
        (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
      have i2 := intervalIntegral.integral_mono_on (a := a - 1) (b := η) (by linarith)
        hgi (hfi _ _)
        (fun s hs => by
          have := cell1 s hs.1 (by linarith [hs.2])
          linarith)
      rw [integral_affine] at i2
      rw [e1] at i1
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = η - a := ⟨_, rfl⟩
      have hη' : η = a + t := by rw [ht]; ring
      have ht1 : -1 < t := by rw [ht]; linarith
      have ht0 : t ≤ 0 := by rw [ht]; linarith
      rw [hη'] at i1 i2 ⊢
      have hW : k₁ * (-t) + (k₁ * (1 - t ^ 2) / 2 + k * (1 + t) ^ 2 / 2)
          ≤ 3 / 4 * k + 1 / 4 * k₁ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hkk) (sq_nonneg t),
          mul_nonneg hk₁ (sq_nonneg t), mul_nonneg hk₁ (sq_nonneg (t + 1)),
          mul_nonneg (sub_nonneg.mpr hkk) (mul_nonneg (by linarith : (0:ℝ) ≤ -t)
            (by linarith : (0:ℝ) ≤ 1 + t))]
      have hWM := mul_le_mul_of_nonpos_left hW hMneg.le
      nlinarith
    · -- straddling cells, then stiff cells
      rw [← intervalIntegral.integral_add_adjacent_intervals (hfi (η - 1) a) (hfi a η)]
      have hgi : IntervalIntegrable (fun s : ℝ => M * (k₁ * a + k * (1 - a)) + M * (k - k₁) * s)
          MeasureTheory.volume (η - 1) a :=
        (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
      have i1 := intervalIntegral.integral_mono_on (a := η - 1) (b := a) (by linarith)
        hgi (hfi _ _)
        (fun s hs => by
          have := cell1 s (by linarith [hs.1]) hs.2
          linarith)
      have hgi2 : IntervalIntegrable (fun s : ℝ => M * (k * (a + 1)) + -(M * k) * s)
          MeasureTheory.volume a η :=
        (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
      have i2 := intervalIntegral.integral_mono_on (a := a) (b := η) (by linarith)
        hgi2 (hfi _ _)
        (fun s hs => by
          have := cell2 s hs.1 (by linarith [hs.2])
          linarith)
      rw [integral_affine] at i1 i2
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = η - a := ⟨_, rfl⟩
      have hη' : η = a + t := by rw [ht]; ring
      have ht0 : 0 < t := by rw [ht]; linarith
      have ht1 : t < 1 := by rw [ht]; linarith
      rw [hη'] at i1 i2 ⊢
      have hW : k₁ * ((1 - t) ^ 2 / 2) + k * (1 / 2 + t - t ^ 2) ≤ 3 / 4 * k + 1 / 4 * k₁ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hkk) (sq_nonneg (t - 1 / 2)),
          mul_nonneg hk₁ (sq_nonneg t)]
      have hWM := mul_le_mul_of_nonpos_left hW hMneg.le
      nlinarith
  have hMge : (3 / 4 * k + 1 / 4 * k₁) * M / b ≤ M := by
    refine le_csInf ⟨_, mem_image_of_mem _ (show a ∈ Iio (a + 1) by simp)⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [div_le_iff₀ hb0]
    linarith [step x hx]
  rw [div_le_iff₀ hb0] at hMge
  nlinarith

end LatticeFracture

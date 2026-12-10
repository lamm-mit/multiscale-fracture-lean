/-
# The tent-kernel contraction behind a supersonic crack

`tent g η = ∫_{η}^{η+1} (∫_{x-1}^{x} g) dx` is the convolution of `g` with the tent function on
`[-1, 1]` (nonnegative, integral `1`).  By `SteadyNonlinearCrack.strain_integral` the strain
`e(η) = U(η+1) - U(η)` of a steady crack satisfies `m w² e = tent f + c` behind the tip, with
`f` the bond force.

* `tent_abs_le`: `|tent g η| ≤ M` if `|g| ≤ M` on `[η - 1, η + 1]`.
* `tent_mono`: `tent` is order preserving.
* `strain_stable`: **stability of the wake.**  Two solutions of `b e = tent f + c` on the
  half-line `η < a`, whose forces differ by at most `k₁ |e₁ - e₂|` there (both on a branch of
  stiffness `k₁`) and by at most `δ` on the window `[a, a + 1]`, differ by at most
  `(δ + |c₁ - c₂|) / (b - k₁)` if `k₁ < b`.  The condition `k₁ < b = m w²` says that the crack
  is faster than the sound speed of that branch: for a supersonic crack the wake is slaved to
  the strain on a window one lattice spacing wide.
-/
import LatticeFracture.Fracture.StrainIntegral

namespace LatticeFracture

open Set

/-- Convolution with the tent function on `[-1, 1]`. -/
noncomputable def tent (g : ℝ → ℝ) (η : ℝ) : ℝ := ∫ x in η..(η + 1), ∫ s in (x - 1)..x, g s

theorem cell_abs_le {g : ℝ → ℝ} {x M : ℝ} (h : ∀ s, x - 1 ≤ s → s ≤ x → |g s| ≤ M) :
    |∫ s in (x - 1)..x, g s| ≤ M := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - 1) (b := x) (f := g)
    (C := M) (fun s hs => by
      rw [uIoc_of_le (by linarith)] at hs
      exact h s hs.1.le hs.2)
  simpa using this

theorem tent_abs_le {g : ℝ → ℝ} {η M : ℝ} (h : ∀ s, η - 1 ≤ s → s ≤ η + 1 → |g s| ≤ M) :
    |tent g η| ≤ M := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := η) (b := η + 1)
    (f := fun x => ∫ s in (x - 1)..x, g s) (C := M) (fun x hx => by
      rw [uIoc_of_le (by linarith)] at hx
      exact cell_abs_le fun s h1 h2 => h s (by linarith [hx.1]) (by linarith [hx.2]))
  simpa [tent] using this

theorem tent_sub {g₁ g₂ : ℝ → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) (η : ℝ) :
    tent (fun s => g₁ s - g₂ s) η = tent g₁ η - tent g₂ η := by
  unfold tent
  rw [← intervalIntegral.integral_sub ((cellIntegral_continuous h₁).intervalIntegrable _ _)
    ((cellIntegral_continuous h₂).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)

/-- The tent convolution is order preserving. -/
theorem tent_mono {g₁ g₂ : ℝ → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) {η : ℝ}
    (h : ∀ s, η - 1 ≤ s → s ≤ η + 1 → g₁ s ≤ g₂ s) : tent g₁ η ≤ tent g₂ η := by
  unfold tent
  refine intervalIntegral.integral_mono_on (by linarith)
    ((cellIntegral_continuous h₁).intervalIntegrable _ _)
    ((cellIntegral_continuous h₂).intervalIntegrable _ _) fun x hx => ?_
  refine intervalIntegral.integral_mono_on (by linarith) (h₁.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _) fun s hs => ?_
  exact h s (by linarith [hx.1, hs.1]) (by linarith [hx.2, hs.2])

/-- The tent convolution of a constant. -/
theorem tent_const (c η : ℝ) : tent (fun _ => c) η = c := by
  simp [tent]

/-- **Stability of the wake of a supersonic crack.** -/
theorem strain_stable {e₁ e₂ f₁ f₂ : ℝ → ℝ} {a b k₁ c₁ c₂ δ B : ℝ} (hk : 0 ≤ k₁) (hb : k₁ < b)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h₁ : ∀ η, η < a → b * e₁ η = tent f₁ η + c₁)
    (h₂ : ∀ η, η < a → b * e₂ η = tent f₂ η + c₂)
    (hB : ∀ η, η < a → |e₁ η - e₂ η| ≤ B)
    (hsoft : ∀ s, s < a → |f₁ s - f₂ s| ≤ k₁ * |e₁ s - e₂ s|)
    (hdata : ∀ s, a ≤ s → s ≤ a + 1 → |f₁ s - f₂ s| ≤ δ) :
    ∀ η, η < a → |e₁ η - e₂ η| ≤ (δ + |c₁ - c₂|) / (b - k₁) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (hdata a le_rfl (by linarith))
  have hb0 : 0 < b := lt_of_le_of_lt hk hb
  set S : Set ℝ := (fun η => |e₁ η - e₂ η|) '' Iio a with hS
  set D : ℝ := sSup S with hD
  have hbdd : BddAbove S := ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact hB x hx⟩
  have le_D : ∀ η, η < a → |e₁ η - e₂ η| ≤ D := fun η hη =>
    le_csSup hbdd (mem_image_of_mem _ hη)
  have D0 : 0 ≤ D := le_trans (abs_nonneg _) (le_D (a - 1) (by linarith))
  have step : ∀ η, η < a → |e₁ η - e₂ η| ≤ (k₁ * D + δ + |c₁ - c₂|) / b := by
    intro η hη
    have ht : |tent (fun s => f₁ s - f₂ s) η| ≤ k₁ * D + δ := by
      refine tent_abs_le fun s _ hs2 => ?_
      by_cases hs : s < a
      · have := hsoft s hs
        have := mul_le_mul_of_nonneg_left (le_D s hs) hk
        linarith
      · have := hdata s (not_lt.mp hs) (by linarith)
        have := mul_nonneg hk D0
        linarith
    rw [tent_sub hf₁ hf₂] at ht
    have e : b * (e₁ η - e₂ η) = (tent f₁ η - tent f₂ η) + (c₁ - c₂) := by
      rw [mul_sub, h₁ η hη, h₂ η hη]; ring
    have h3 : |b * (e₁ η - e₂ η)| ≤ k₁ * D + δ + |c₁ - c₂| := by
      rw [e]; exact le_trans (abs_add_le _ _) (by linarith)
    rw [abs_mul, abs_of_pos hb0] at h3
    rw [le_div_iff₀ hb0]; linarith
  have hDle : D ≤ (k₁ * D + δ + |c₁ - c₂|) / b := by
    refine csSup_le ⟨_, mem_image_of_mem _ (show a - 1 ∈ Iio a by simp)⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact step x hx
  have hD2 : D ≤ (δ + |c₁ - c₂|) / (b - k₁) := by
    rw [le_div_iff₀ (by linarith)]
    rw [le_div_iff₀ hb0] at hDle
    nlinarith
  exact fun η hη => le_trans (le_D η hη) hD2

end LatticeFracture

namespace LatticeFracture

open Set

/-- If `e' = -p` and `p ≥ μ` on `[s, s + 1]`, then `e s - e (s + 1) ≥ μ`. -/
theorem drop_ge_of_slope {e p : ℝ → ℝ} {s μ : ℝ} (he : ∀ x, HasDerivAt e (-p x) x)
    (hp : ∀ x, s ≤ x → x ≤ s + 1 → μ ≤ p x) : μ ≤ e s - e (s + 1) := by
  have hd : ∀ x, HasDerivAt (fun y => e y + μ * y) (-p x + μ) x := fun x => by
    have h := (he x).add ((hasDerivAt_id x).const_mul μ)
    rw [mul_one] at h
    exact h
  have hanti : AntitoneOn (fun y => e y + μ * y) (Icc s (s + 1)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    linarith [hp x hx.1.le hx.2.le]
  have := hanti (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    (by linarith : s ≤ s + 1)
  simp only at this
  linarith

/-- **Monotone wake of a supersonic crack.**  `e` is the strain, `p = -e'`, `f` the bond force.
Behind `a` the bonds follow the line `k₁ e + q` (the large-stretch branch), on the window
`[a, a + 1]` the force lies below that line (bonds not yet past the onset) and the strain
decreases.  If `k₁ < b = m w²`, the strain decreases everywhere behind `a`: positivity of the
tent kernel carries the sign of the slope from the window into the whole wake. -/
theorem wake_monotone {e p f : ℝ → ℝ} {a b k₁ q B : ℝ} (hk : 0 ≤ k₁) (hb : k₁ < b)
    (hf : Continuous f) (he : ∀ x, HasDerivAt e (-p x) x)
    (hp : ∀ η, η < a → b * p η = ∫ s in (η - 1)..η, (f s - f (s + 1)))
    (hfs : ∀ s, s < a → f s = k₁ * e s + q)
    (hfw : ∀ s, a ≤ s → s ≤ a + 1 → f s ≤ k₁ * e s + q)
    (hpw : ∀ s, a ≤ s → s ≤ a + 1 → 0 ≤ p s)
    (hB : ∀ η, η < a → -B ≤ p η) :
    ∀ η, η < a → 0 ≤ p η := by
  have hb0 : 0 < b := lt_of_le_of_lt hk hb
  set S : Set ℝ := p '' Iio a with hS
  set M : ℝ := sInf S with hM
  have hbdd : BddBelow S := ⟨-B, by rintro _ ⟨x, hx, rfl⟩; exact hB x hx⟩
  have M_le : ∀ η, η < a → M ≤ p η := fun η hη => csInf_le hbdd (mem_image_of_mem _ hη)
  by_contra hcon
  push Not at hcon
  obtain ⟨η₀, hη₀, hneg⟩ := hcon
  have hMneg : M < 0 := lt_of_le_of_lt (M_le η₀ hη₀) hneg
  -- `p ≥ M` on everything up to `a + 1`
  have hpM : ∀ x, x ≤ a + 1 → M ≤ p x := by
    intro x hx
    by_cases h : x < a
    · exact M_le x h
    · exact le_trans hMneg.le (hpw x (not_lt.mp h) hx)
  have hfc : Continuous fun s => f s - f (s + 1) :=
    hf.sub (hf.comp (continuous_id.add continuous_const))
  have step : ∀ η, η < a → k₁ * M ≤ b * p η := by
    intro η hη
    rw [hp η hη]
    have hlow : ∀ s, s ∈ Icc (η - 1) η → k₁ * M ≤ f s - f (s + 1) := by
      intro s hs
      have hsa : s < a := lt_of_le_of_lt hs.2 hη
      have hdrop : M ≤ e s - e (s + 1) :=
        drop_ge_of_slope he fun x _ hx2 => hpM x (by linarith)
      have h1 : f (s + 1) ≤ k₁ * e (s + 1) + q := by
        by_cases h : s + 1 < a
        · exact (hfs _ h).le
        · exact hfw _ (not_lt.mp h) (by linarith)
      rw [hfs s hsa]
      have := mul_le_mul_of_nonneg_left hdrop hk
      linarith
    have hci : IntervalIntegrable (fun _ : ℝ => k₁ * M) MeasureTheory.volume (η - 1) η :=
      intervalIntegrable_const
    have := intervalIntegral.integral_mono_on (a := η - 1) (b := η) (by linarith)
      hci (hfc.intervalIntegrable _ _) hlow
    simpa using this
  have hMge : k₁ * M / b ≤ M := by
    refine le_csInf ⟨_, mem_image_of_mem _ (show a - 1 ∈ Iio a by simp)⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [div_le_iff₀ hb0]
    linarith [step x hx]
  rw [div_le_iff₀ hb0] at hMge
  nlinarith

end LatticeFracture

/-
# Inputs of the closeness bound from the ranges of the strain

`aff_right_close35c` needs four numbers: bounds `M₁`, `M₂` of the deficit force behind the
switch bond and on the window, and bounds `E₁`, `E₂` of differences of the slope `U'`.  All
four follow from a range `[g⁻, g⁺]` of `e - d` in the wake (`s ≤ ηs`) and a range `[h⁻, h⁺]`
on the window (`ηs ≤ s ≤ ηs + 1`): the strain slope is the mean over one spacing of a
difference of neighbouring bond forces (`AffSol.slope_integral`), hence at most the largest
such difference divided by `m w²`.
-/
import LatticeFracture.WienerHopf.AffDeepTip
import LatticeFracture.Fracture.AffMonotone

namespace LatticeFracture

open Set Filter Topology MeasureTheory

section

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- **The strain slope is at most the largest difference of neighbouring bond forces**
divided by `b`. -/
theorem AffSol.strain_slope_abs_le (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : 0 < b)
    {η Δ : ℝ} (hη : η ≤ -1)
    (hΔ : ∀ s, η - 1 < s → s < η →
      |affBond k k₁ ηs d U s - affBond k k₁ ηs d U (s + 1)| ≤ Δ) :
    b * |U1 (η + 1) - U1 η| ≤ Δ := by
  have key := h.slope_integral hb.ne' hη
  have hsh : IntervalIntegrable (fun x => affBond k k₁ ηs d U (x + 1)) volume (η - 1) η := by
    simpa using (h.affBond_integrable η (η + 1)).comp_add_right 1
  have hint := (h.affBond_integrable (η - 1) η).sub hsh
  have hle : η - 1 ≤ η := by linarith
  have up := intervalIntegral.integral_mono_on_of_le_Ioo hle hint
    (intervalIntegrable_const (c := Δ)) (fun s hs => (abs_le.mp (hΔ s hs.1 hs.2)).2)
  have lo := intervalIntegral.integral_mono_on_of_le_Ioo hle
    (intervalIntegrable_const (c := -Δ)) hint (fun s hs => (abs_le.mp (hΔ s hs.1 hs.2)).1)
  rw [intervalIntegral.integral_const] at up lo
  simp only [sub_sub_cancel, one_smul] at up lo
  have e : b * |U1 (η + 1) - U1 η| = |b * (U1 η - U1 (η + 1))| := by
    rw [abs_mul, abs_of_pos hb, abs_sub_comm]
  rw [e, key, abs_le]
  exact ⟨lo, up⟩

/-- **Strain slope behind the switch bond from the two ranges.** -/
theorem AffSol.wake_slope_abs_le (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : 0 < b)
    (hηs : ηs ≤ -1) {gL gU hL hU Δ : ℝ} (hk₁ : 0 ≤ k₁) (hk : 0 ≤ k)
    (hg : ∀ s, s ≤ ηs → gL ≤ U (s + 1) - U s - d ∧ U (s + 1) - U s - d ≤ gU)
    (hw : ∀ s, ηs ≤ s → s ≤ ηs + 1 → hL ≤ U (s + 1) - U s - d ∧ U (s + 1) - U s - d ≤ hU)
    (h1 : k₁ * (gU - gL) ≤ Δ) (h2 : k₁ * gU - k * hL ≤ Δ) (h3 : k * hU - k₁ * gL ≤ Δ)
    {η : ℝ} (hη : η ≤ ηs) : b * |U1 (η + 1) - U1 η| ≤ Δ := by
  refine h.strain_slope_abs_le hb (by linarith) fun s hs1 hs2 => ?_
  have hs : s < ηs := by linarith
  obtain ⟨a1, a2⟩ := hg s hs.le
  have e0 : affBond k k₁ ηs d U s = k₁ * (U (s + 1) - U s) + (k - k₁) * d := by
    unfold affBond
    rw [if_neg (by simp only [mem_Ici]; linarith), add_zero]
  by_cases hc : s + 1 < ηs
  · obtain ⟨b1, b2⟩ := hg (s + 1) hc.le
    have e1 : affBond k k₁ ηs d U (s + 1)
        = k₁ * (U (s + 1 + 1) - U (s + 1)) + (k - k₁) * d := by
      unfold affBond
      rw [if_neg (by simp only [mem_Ici]; linarith), add_zero]
    rw [e0, e1, abs_le]
    constructor <;> nlinarith
  · have hc' : ηs ≤ s + 1 := not_lt.mp hc
    obtain ⟨b1, b2⟩ := hw (s + 1) hc' (by linarith)
    have e1 : affBond k k₁ ηs d U (s + 1) = k * (U (s + 1 + 1) - U (s + 1)) := by
      unfold affBond
      rw [if_pos (by simp only [mem_Ici]; exact hc')]
      ring
    rw [e0, e1, abs_le]
    constructor <;> nlinarith

/-- **The four inputs of the closeness bound** from the wake range `[gL, gU]` and the window
range `[hL, hU]` of `e - d`: `M₁ = κ (gU - gL)`, `M₂ = κ G`, `E₁ = 2Δ/b`, `E₂ = Δ/b`. -/
theorem AffSol.rest_inputs (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : 0 < b)
    (hηs : ηs ≤ -1) {gL gU hL hU Δ G : ℝ} (hk₁ : 0 ≤ k₁) (hkk : k₁ ≤ k)
    (hg : ∀ s, s ≤ ηs → gL ≤ U (s + 1) - U s - d ∧ U (s + 1) - U s - d ≤ gU)
    (hw : ∀ s, ηs ≤ s → s ≤ ηs + 1 → hL ≤ U (s + 1) - U s - d ∧ U (s + 1) - U s - d ≤ hU)
    (h1 : k₁ * (gU - gL) ≤ Δ) (h2 : k₁ * gU - k * hL ≤ Δ) (h3 : k * hU - k₁ * gL ≤ Δ)
    (hG1 : gU ≤ G) (hG2 : -G ≤ gL) :
    (∀ t, t ≤ ηs → |affG1 k k₁ U t| ≤ (k - k₁) * (gU - gL)) ∧
    (∀ t, ηs ≤ t → t ≤ ηs + 1 → |affG2 k k₁ d U t| ≤ (k - k₁) * G) ∧
    (∀ t, t ≤ ηs → |U1 (t + 1) - 2 * U1 t + U1 (t - 1)| ≤ 2 * Δ / b) ∧
    (∀ t, ηs ≤ t → t ≤ ηs + 1 → |U1 t - U1 (t - 1)| ≤ Δ / b) := by
  have hκ : 0 ≤ k - k₁ := by linarith
  have hk : 0 ≤ k := by linarith
  have sl : ∀ η, η ≤ ηs → |U1 (η + 1) - U1 η| ≤ Δ / b := fun η hη => by
    rw [le_div_iff₀ hb, mul_comm]
    exact h.wake_slope_abs_le hb hηs hk₁ hk hg hw h1 h2 h3 hη
  refine ⟨fun t ht => ?_, fun t ht1 ht2 => ?_, fun t ht => ?_, fun t ht1 ht2 => ?_⟩
  · obtain ⟨a1, a2⟩ := hg t ht
    obtain ⟨b1, b2⟩ := hg (t - 1) (by linarith)
    rw [sub_add_cancel] at b1 b2
    unfold affG1
    rw [abs_neg, abs_mul, abs_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨b1, b2⟩ := hg (t - 1) (by linarith)
    rw [sub_add_cancel] at b1 b2
    unfold affG2
    rw [abs_mul, abs_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    rw [abs_le]
    constructor <;> linarith
  · have s1 := sl t ht
    have s2 := sl (t - 1) (by linarith)
    rw [sub_add_cancel] at s2
    have e : U1 (t + 1) - 2 * U1 t + U1 (t - 1)
        = (U1 (t + 1) - U1 t) - (U1 t - U1 (t - 1)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have : 2 * Δ / b = Δ / b + Δ / b := by ring
    linarith
  · have s2 := sl (t - 1) (by linarith)
    rwa [sub_add_cancel] at s2

end

end LatticeFracture

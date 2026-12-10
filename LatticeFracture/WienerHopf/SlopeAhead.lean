/-
# A uniform bound of the slope of the harmonic crack ahead of the tip

`WHData.U1cF_ahead_le` lets the slope grow linearly with the distance from the tip.  Here a
bound independent of the position: if the profile is at most `M₀` ahead of the tip and at most
`M₁ ≥ M₀` on the last spacing `[-1, 0]` behind it, then for every `x > 0`

  `‖U'(x)‖ ≤ 2 M₀ + (k (3 M₀ + M₁) + k_p M₀) / (2 b)`,

from Taylor's formula over one spacing (the second derivative is bounded by the equation of
motion).  This is the constant `h` of the convolution rest for points ahead of the tip.
-/
import LatticeFracture.WienerHopf.AheadBound

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ}

theorem WHData.U1cF_ahead_uniform (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) {M₀ M₁ x : ℝ}
    (hx : 0 < x) (hM01 : M₀ ≤ M₁)
    (hM0 : ∀ t : ℝ, 0 ≤ t → ‖UcF k b kp σ Lp t‖ ≤ M₀)
    (hM1 : ∀ t : ℝ, -1 ≤ t → t ≤ 0 → ‖UcF k b kp σ Lp t‖ ≤ M₁) :
    ‖U1cF k b kp σ Lp x‖ ≤ 2 * M₀ + (k * (3 * M₀ + M₁) + kp * M₀) / b / 2 := by
  have hk := W.kd.hk
  have hkp := W.kd.hkp
  have hb := W.kd.hb
  have hM0' : 0 ≤ M₀ := (norm_nonneg _).trans (hM0 0 le_rfl)
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = (k * (3 * M₀ + M₁) + kp * M₀) / b := ⟨_, rfl⟩
  have hM1' : 0 ≤ M₁ := hM0'.trans hM01
  have hC0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hall : ∀ t : ℝ, -1 ≤ t → ‖UcF k b kp σ Lp t‖ ≤ M₁ := fun t ht => by
    rcases le_total t 0 with h | h
    · exact hM1 t ht h
    · exact (hM0 t h).trans hM01
  have hder : ∀ t : ℝ, x ≤ t →
      ‖(k * (UcF k b kp σ Lp (t + 1) - 2 * UcF k b kp σ Lp t + UcF k b kp σ Lp (t + -1))
        - kp * (if 0 < t then UcF k b kp σ Lp t else 0)) / b‖ ≤ C₂ := by
    intro t ht
    have ht0 : 0 < t := by linarith
    rw [if_pos ht0, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, hC₂]
    refine div_le_div_of_nonneg_right ?_ hb.le
    have h1 := hM0 (t + 1) (by linarith)
    have h2 := hM0 t ht0.le
    have h3 := hall (t + -1) (by linarith)
    have n1 : ‖(k : ℂ) * (UcF k b kp σ Lp (t + 1) - 2 * UcF k b kp σ Lp t
        + UcF k b kp σ Lp (t + -1))‖ ≤ k * (3 * M₀ + M₁) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      have a1 := norm_add_le (UcF k b kp σ Lp (t + 1) - 2 * UcF k b kp σ Lp t)
        (UcF k b kp σ Lp (t + -1))
      have a2 := norm_sub_le (UcF k b kp σ Lp (t + 1)) (2 * UcF k b kp σ Lp t)
      have a3 : ‖2 * UcF k b kp σ Lp t‖ = 2 * ‖UcF k b kp σ Lp t‖ := by
        rw [norm_mul]; norm_num
      linarith
    have n2 : ‖(kp : ℂ) * UcF k b kp σ Lp t‖ ≤ kp * M₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkp]
      exact mul_le_mul_of_nonneg_left h2 hkp.le
    have := norm_sub_le ((k : ℂ) * (UcF k b kp σ Lp (t + 1) - 2 * UcF k b kp σ Lp t
        + UcF k b kp σ Lp (t + -1))) ((kp : ℂ) * UcF k b kp σ Lp t)
    linarith
  -- the slope is Lipschitz on `[x, x + 1]`
  have hlip : ∀ s : ℝ, x ≤ s → s ≤ x + 1 →
      ‖U1cF k b kp σ Lp s - U1cF k b kp σ Lp x‖ ≤ C₂ * (s - x) := by
    intro s hs1 hs2
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc x s)
      (f := U1cF k b kp σ Lp)
      (fun t ht => (W.U1cF_hasDerivAt (η := t)
        (ne_of_gt (lt_of_lt_of_le hx ht.1))).hasDerivWithinAt)
      (fun t ht => hder t ht.1) (convex_Icc x s)
      (left_mem_Icc.mpr hs1) (right_mem_Icc.mpr hs1)
    rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hmv
  -- Taylor's formula over one spacing
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun s : ℝ =>
      UcF k b kp σ Lp s - UcF k b kp σ Lp x - ((s - x : ℝ) : ℂ) * U1cF k b kp σ Lp x := ⟨_, rfl⟩
  have hfd : ∀ s : ℝ, HasDerivAt f (U1cF k b kp σ Lp s - U1cF k b kp σ Lp x) s := by
    intro s
    rw [hf]
    have h1 := (W.UcF_hasDerivAt (k := k) (b := b) (kp := kp) (σ := σ) (Lp := Lp) s).sub_const
      (UcF k b kp σ Lp x)
    have h2 : HasDerivAt (fun s : ℝ => ((s - x : ℝ) : ℂ) * U1cF k b kp σ Lp x)
        (U1cF k b kp σ Lp x) s := by
      have h0 : HasDerivAt (fun s : ℝ => ((s - x : ℝ) : ℂ)) 1 s := by
        have := ((hasDerivAt_id s).sub_const x).ofReal_comp
        simpa using this
      simpa using h0.mul_const (U1cF k b kp σ Lp x)
    exact h1.sub h2
  have hBd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => C₂ * (s - x) ^ 2 / 2) (C₂ * (s - x)) s := by
    intro s
    have h0 : HasDerivAt (fun s : ℝ => s - x) 1 s := (hasDerivAt_id s).sub_const x
    exact (((h0.pow 2).const_mul C₂).div_const 2).congr_deriv (by simp; ring)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hfd s).continuousAt
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f)
    (f' := fun s => U1cF k b kp σ Lp s - U1cF k b kp σ Lp x) (a := x) (b := x + 1)
    (B := fun s : ℝ => C₂ * (s - x) ^ 2 / 2) (B' := fun s : ℝ => C₂ * (s - x))
    hfc.continuousOn (fun s _ => (hfd s).hasDerivWithinAt)
    (by rw [hf]; simp)
    (by fun_prop) (fun s _ => (hBd s).hasDerivWithinAt)
    (fun s hs => hlip s hs.1 hs.2.le) (right_mem_Icc.mpr (by linarith))
  simp only [add_sub_cancel_left, one_pow, mul_one] at key
  rw [hf] at key
  simp only [add_sub_cancel_left, Complex.ofReal_one, one_mul] at key
  have h1 := hM0 (x + 1) (by linarith)
  have h2 := hM0 x hx.le
  have e : U1cF k b kp σ Lp x
      = (UcF k b kp σ Lp (x + 1) - UcF k b kp σ Lp x)
        - (UcF k b kp σ Lp (x + 1) - UcF k b kp σ Lp x - U1cF k b kp σ Lp x) := by ring
  rw [e]
  have t1 := norm_sub_le (UcF k b kp σ Lp (x + 1) - UcF k b kp σ Lp x)
    (UcF k b kp σ Lp (x + 1) - UcF k b kp σ Lp x - U1cF k b kp σ Lp x)
  have t2 := norm_sub_le (UcF k b kp σ Lp (x + 1)) (UcF k b kp σ Lp x)
  rw [← hC₂]
  linarith

end LatticeFracture

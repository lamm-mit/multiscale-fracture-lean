/-
# Integrals of polynomials against the exponential rest weight

`∫ f(y) e^{-λ(y-c)} dy` for a cubic `f` in closed form (repeated integration by parts), and
the resulting bounds of the window integrals with the weight `expW`.
-/
import LatticeFracture.Analytic.CoefTransfer
import LatticeFracture.WienerHopf.SymbolDeep

namespace LatticeFracture

open Set Real intervalIntegral

/-- The primitive of `f(y) e^{-lam (y - c)}` for `f''''= 0`, up to sign. -/
noncomputable def expPrim (f f1 f2 f3 : ℝ → ℝ) (lam c y : ℝ) : ℝ :=
  exp (-lam * (y - c)) * (f y / lam + f1 y / lam ^ 2 + f2 y / lam ^ 3 + f3 y / lam ^ 4)

theorem exp_poly_integral {f f1 f2 f3 : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x, HasDerivAt f1 (f2 x) x) (hf2 : ∀ x, HasDerivAt f2 (f3 x) x)
    (hf3 : ∀ x, HasDerivAt f3 0 x) {lam : ℝ} (hlam : lam ≠ 0) (c a b : ℝ) :
    ∫ y in a..b, f y * exp (-lam * (y - c))
      = expPrim f f1 f2 f3 lam c a - expPrim f f1 f2 f3 lam c b := by
  have hG : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y => -expPrim f f1 f2 f3 lam c y) (f x * exp (-lam * (x - c))) x := by
    intro x _
    have he : HasDerivAt (fun y : ℝ => exp (-lam * (y - c))) (exp (-lam * (x - c)) * (-lam)) x := by
      have h1 : HasDerivAt (fun y : ℝ => -lam * (y - c)) (-lam) x := by
        simpa using ((hasDerivAt_id x).sub_const c).const_mul (-lam)
      exact h1.exp
    have hp := (((hf x).div_const lam).add ((hf1 x).div_const (lam ^ 2))).add
      ((hf2 x).div_const (lam ^ 3)) |>.add ((hf3 x).div_const (lam ^ 4))
    have h := (he.mul hp).neg
    unfold expPrim
    convert h using 1
    simp only [Pi.add_apply]
    field_simp
    ring
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hint : IntervalIntegrable (fun y => f y * exp (-lam * (y - c))) MeasureTheory.volume a b :=
    (hcf.mul (by fun_prop)).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt hG hint]
  ring

/-- `∫₀¹ x²/2 · e^{-7x/2} dx` in window coordinates is at most `159/10000`. -/
theorem window_sq_exp (ηs : ℝ) :
    ∫ t in ηs..(ηs + 1), (t - ηs) ^ 2 / 2 * expW ηs (t + 1) ≤ 159 / 10000 := by
  have hd0 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t - ηs) ^ 2 / 2) (x - ηs) x := by
    intro x
    have h := (((hasDerivAt_id' x).sub_const ηs).pow 2).div_const 2
    convert h using 1
    first | (simp; done) | (norm_num; ring) | ring
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t - ηs) ((fun _ : ℝ => (1 : ℝ)) x) x := by
    intro x; simpa using (hasDerivAt_id x).sub_const ηs
  have hd2 : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) x) x :=
    fun x => hasDerivAt_const x _
  have hd3 : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := fun x => hasDerivAt_const x _
  have h := exp_poly_integral hd0 hd1 hd2 hd3 (lam := 7 / 2) (by norm_num) ηs ηs (ηs + 1)
  have e : ∀ t : ℝ, expW ηs (t + 1) = exp (-(7 / 2) * (t - ηs)) := by
    intro t; unfold expW; congr 1; ring
  simp only [e]
  rw [h]
  unfold expPrim
  have e0 : exp (-(7 / 2 : ℝ) * (ηs - ηs)) = 1 := by simp
  have e1 : exp (-(7 / 2 : ℝ) * (ηs + 1 - ηs)) = (exp (7 / 2))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [e0, e1]
  have hE := exp_seven_half_bounds.2
  have hpos : (0 : ℝ) < exp (7 / 2) := exp_pos _
  have hinv : (1 / 33.1172 : ℝ) < (exp (7 / 2))⁻¹ := by
    rw [one_div]; exact (inv_lt_inv₀ (by norm_num) hpos).mpr hE
  norm_num at hinv ⊢
  nlinarith

/-- `∫₀¹ x · e^{-7x/2} dx` in window coordinates is at most `706/10000`. -/
theorem window_lin_exp (ηs : ℝ) :
    ∫ t in ηs..(ηs + 1), (t - ηs) * expW ηs (t + 1) ≤ 706 / 10000 := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t - ηs) ((fun _ : ℝ => (1 : ℝ)) x) x := by
    intro x; simpa using (hasDerivAt_id x).sub_const ηs
  have hd2 : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) x) x :=
    fun x => hasDerivAt_const x _
  have hd3 : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) x) x :=
    fun x => hasDerivAt_const x _
  have hd4 : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := fun x => hasDerivAt_const x _
  have h := exp_poly_integral hd1 hd2 hd3 hd4 (lam := 7 / 2) (by norm_num) ηs ηs (ηs + 1)
  have e : ∀ t : ℝ, expW ηs (t + 1) = exp (-(7 / 2) * (t - ηs)) := by
    intro t; unfold expW; congr 1; ring
  simp only [e]
  rw [h]
  unfold expPrim
  have e0 : exp (-(7 / 2 : ℝ) * (ηs - ηs)) = 1 := by simp
  have e1 : exp (-(7 / 2 : ℝ) * (ηs + 1 - ηs)) = (exp (7 / 2))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [e0, e1]
  have hE := exp_seven_half_bounds.2
  have hpos : (0 : ℝ) < exp (7 / 2) := exp_pos _
  have hinv : (1 / 33.1172 : ℝ) < (exp (7 / 2))⁻¹ := by
    rw [one_div]; exact (inv_lt_inv₀ (by norm_num) hpos).mpr hE
  norm_num at hinv ⊢
  nlinarith

variable {k b ω ηs L α β' : ℝ}

/-- The exponentially weighted mass of the window companion. -/
theorem sWvE_le (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hωb : ω ^ 2 * b = k) (hL : 1 ≤ L) :
    sWvE k b ω ηs L α β' ≤ (|α| + |β'|) * (159 / 10000) := by
  unfold sWvE
  have hΨ : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |cubT L α β' (ηs + 1) (t + 1)| ≤ |α| + |β'| :=
    fun t h1 h2 => cubT_window_abs_le hL h1 h2
  have hpt : ∀ t ∈ Icc ηs (ηs + 1), winV k b ω ηs L α β' t * expW ηs (t + 1)
      ≤ (|α| + |β'|) * ((t - ηs) ^ 2 / 2 * expW ηs (t + 1)) := by
    intro t ht
    have h := compV_sq_bound (a := ηs) hk hω hωπ hωb cubT_hasDerivAt cubT1_hasDerivAt
      cubT2_hasDerivAt cubT3_hasDerivAt hΨ ht.1 ht.2
    have hw : 0 ≤ expW ηs (t + 1) := by unfold expW; exact (exp_pos _).le
    have h' : winV k b ω ηs L α β' t ≤ (|α| + |β'|) * ((t - ηs) ^ 2 / 2) := (le_abs_self _).trans h
    calc winV k b ω ηs L α β' t * expW ηs (t + 1)
        ≤ (|α| + |β'|) * ((t - ηs) ^ 2 / 2) * expW ηs (t + 1) :=
          mul_le_mul_of_nonneg_right h' hw
      _ = _ := by ring
  have hc1 : Continuous fun t => winV k b ω ηs L α β' t * expW ηs (t + 1) :=
    (winV_continuous hω.ne').mul (expW_continuous.comp (by fun_prop))
  have hc2 : Continuous fun t : ℝ => (|α| + |β'|) * ((t - ηs) ^ 2 / 2 * expW ηs (t + 1)) :=
    continuous_const.mul ((by fun_prop : Continuous fun t : ℝ => (t - ηs) ^ 2 / 2).mul
      (expW_continuous.comp (by fun_prop)))
  have hmono := integral_mono_on (a := ηs) (b := ηs + 1) (by linarith)
    (hc1.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (hc2.intervalIntegrable (μ := MeasureTheory.volume) _ _) hpt
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (window_sq_exp ηs) (by positivity)

/-- The exponentially weighted mass of the oscillator kernel. -/
theorem sWsE_le (hω : 0 ≤ ω) (ηs : ℝ) : sWsE ω ηs ≤ ω * (706 / 10000) := by
  unfold sWsE
  have hpt : ∀ t ∈ Icc ηs (ηs + 1), sin (ω * (t - ηs)) * expW ηs (t + 1)
      ≤ ω * ((t - ηs) * expW ηs (t + 1)) := by
    intro t ht
    have hw : 0 ≤ expW ηs (t + 1) := by unfold expW; exact (exp_pos _).le
    have h0 : 0 ≤ ω * (t - ηs) := mul_nonneg hω (by linarith [ht.1])
    have h' : sin (ω * (t - ηs)) ≤ ω * (t - ηs) := sin_le h0
    calc sin (ω * (t - ηs)) * expW ηs (t + 1) ≤ ω * (t - ηs) * expW ηs (t + 1) :=
          mul_le_mul_of_nonneg_right h' hw
      _ = _ := by ring
  have hc1 : Continuous fun t => sin (ω * (t - ηs)) * expW ηs (t + 1) :=
    (by fun_prop : Continuous fun t : ℝ => sin (ω * (t - ηs))).mul
      (expW_continuous.comp (by fun_prop))
  have hc2 : Continuous fun t : ℝ => ω * ((t - ηs) * expW ηs (t + 1)) :=
    continuous_const.mul ((by fun_prop : Continuous fun t : ℝ => t - ηs).mul
      (expW_continuous.comp (by fun_prop)))
  have hmono := integral_mono_on (a := ηs) (b := ηs + 1) (by linarith)
    (hc1.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (hc2.intervalIntegrable (μ := MeasureTheory.volume) _ _) hpt
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (window_lin_exp ηs) hω

end LatticeFracture

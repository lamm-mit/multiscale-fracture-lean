/-
# From reference parameters to the true parameters of a speed piece

Pointwise bounds of the window companion of a test function bounded by `Ψ` on the window:
`|v(t)| ≤ Ψ (t - a)²/2`, and for two frequencies
`|v_ω(t) - v_ω₀(t)| ≤ |ω₀² - ω²| Ψ (t - a)²/4`, `|v'_ω - v'_ω₀|(a + 1) ≤ |ω₀² - ω²| (Ψ/2)(1 + ω²/2)`.
-/
import LatticeFracture.Analytic.Lipschitz

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real intervalIntegral

variable {k b b₀ ω ω₀ a Ψ : ℝ} {ψ ψ1 ψ2 ψ3 : ℝ → ℝ}

theorem one_sub_cos_div_le {ω : ℝ} (hω : 0 < ω) (u : ℝ) :
    (1 - cos (ω * u)) / ω ^ 2 ≤ u ^ 2 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  have := Real.one_sub_sq_div_two_le_cos (x := ω * u)
  nlinarith

/-- The window companion is at most quadratic at the switch bond. -/
theorem compV_sq_bound (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hωb : ω ^ 2 * b = k)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x)
    (hΨ : ∀ t, a ≤ t → t ≤ a + 1 → |ψ (t + 1)| ≤ Ψ) {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ a + 1) :
    |compV k b ω a ψ ψ1 ψ2 ψ3 t| ≤ Ψ * ((t - a) ^ 2 / 2) := by
  have hΨ0 : 0 ≤ Ψ := (abs_nonneg _).trans (hΨ a le_rfl (by linarith))
  have hb : b ≠ 0 := by rintro rfl; exact hk (by rw [← hωb]; ring)
  have ode : ∀ s, compV2 k b ω a ψ ψ1 ψ2 ψ3 s + ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 s
      = ψ (s + 1) := by
    intro s
    have h := compV_ode (a := a) (ψ := ψ) (ψ1 := ψ1) (ψ2 := ψ2) (ψ3 := ψ3) hk hω.ne' hωb s
    have h' : b * (compV2 k b ω a ψ ψ1 ψ2 ψ3 s + ω ^ 2 * compV k b ω a ψ ψ1 ψ2 ψ3 s)
        = b * ψ (s + 1) := by
      linear_combination h + compV k b ω a ψ ψ1 ψ2 ψ3 s * hωb
    exact mul_left_cancel₀ hb h'
  have key := osc_abs_le (v := compV k b ω a ψ ψ1 ψ2 ψ3) (v1 := compV1 k b ω a ψ ψ1 ψ2 ψ3)
    (v2 := compV2 k b ω a ψ ψ1 ψ2 ψ3) (M := Ψ) hω h1
    (by nlinarith) (compV_hasDerivAt hω.ne' hψ hψ2) (compV1_hasDerivAt hψ1 hψ3)
    compV_start compV1_start (fun s hs1 hs2 => by rw [ode s]; exact hΨ s hs1 (hs2.trans h2))
  exact key.trans (mul_le_mul_of_nonneg_left (one_sub_cos_div_le hω _) hΨ0)

/-- Change of the window companion with the frequency, pointwise on the window. -/
theorem compV_diff_sq (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hω₀ : 0 < ω₀) (hω₀π : ω₀ ≤ π)
    (hωb : ω ^ 2 * b = k) (hωb₀ : ω₀ ^ 2 * b₀ = k)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x)
    (hΨ : ∀ t, a ≤ t → t ≤ a + 1 → |ψ (t + 1)| ≤ Ψ) {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ a + 1) :
    |compV k b ω a ψ ψ1 ψ2 ψ3 t - compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t|
      ≤ |ω₀ ^ 2 - ω ^ 2| * (Ψ / 2) * ((t - a) ^ 2 / 2) := by
  have hΨ0 : 0 ≤ Ψ := (abs_nonneg _).trans (hΨ a le_rfl (by linarith))
  have hV : ∀ s, a ≤ s → s ≤ t → |compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 s| ≤ Ψ / 2 := by
    intro s hs1 hs2
    have h := compV_sq_bound hk hω₀ hω₀π hωb₀ hψ hψ1 hψ2 hψ3 hΨ hs1 (hs2.trans h2)
    have : (s - a) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have key := compV_lipschitz (x := t) (V := Ψ / 2) hk hω hω₀.ne' hωb hωb₀ hψ hψ1 hψ2 hψ3 h1
    (by nlinarith) hV
  exact key.trans (mul_le_mul_of_nonneg_left (one_sub_cos_div_le hω _)
    (mul_nonneg (abs_nonneg _) (by linarith)))

/-- Change of the end slope of the window companion with the frequency. -/
theorem compV1_diff_end (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hω₀ : 0 < ω₀) (hω₀π : ω₀ ≤ π)
    (hωb : ω ^ 2 * b = k) (hωb₀ : ω₀ ^ 2 * b₀ = k)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x)
    (hΨ : ∀ t, a ≤ t → t ≤ a + 1 → |ψ (t + 1)| ≤ Ψ) :
    |compV1 k b ω a ψ ψ1 ψ2 ψ3 (a + 1) - compV1 k b₀ ω₀ a ψ ψ1 ψ2 ψ3 (a + 1)|
      ≤ |ω₀ ^ 2 - ω ^ 2| * (Ψ / 2) * (1 + ω ^ 2 / 2) := by
  have hV : ∀ s, a ≤ s → s ≤ a + 1 → |compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 s| ≤ Ψ / 2 := by
    intro s hs1 hs2
    have h := compV_sq_bound hk hω₀ hω₀π hωb₀ hψ hψ1 hψ2 hψ3 hΨ hs1 hs2
    have hΨ0 : 0 ≤ Ψ := (abs_nonneg _).trans (hΨ a le_rfl (by linarith))
    have : (s - a) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have key := compV1_lipschitz (x := a + 1) (V := Ψ / 2) hk hω hω₀.ne' hωb hωb₀ hψ hψ1 hψ2 hψ3
    (by linarith) (by nlinarith) hV
  refine key.trans (le_of_eq ?_)
  rw [show a + 1 - a = 1 by ring]
  ring

/-- **Transfer of a window wave integral**: change of the kernel (weight `wA`) and of the
wave number at fixed phase `ψ` at the window end (weight `|ξ - ξ₀| (a + 1 - t)`). -/
theorem wave_transfer {K K₀ wA wB : ℝ → ℝ} (hK : Continuous K) (hK₀ : Continuous K₀)
    (hwA : Continuous wA) (hwB : Continuous wB) (a ψ ξ ξ₀ : ℝ)
    (hA : ∀ t, a ≤ t → t ≤ a + 1 → |K t - K₀ t| ≤ wA t)
    (hB : ∀ t, a ≤ t → t ≤ a + 1 → |K₀ t| ≤ wB t) :
    |(∫ t in a..(a + 1), K t * cos (ψ + ξ * (a + 1) - ξ * t))
        - ∫ t in a..(a + 1), K₀ t * cos (ψ + ξ₀ * (a + 1) - ξ₀ * t)|
      ≤ (∫ t in a..(a + 1), wA t) + |ξ - ξ₀| * ∫ t in a..(a + 1), wB t * (a + 1 - t) := by
  have i1 : IntervalIntegrable (fun t => K t * cos (ψ + ξ * (a + 1) - ξ * t)) volume a (a + 1) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t => K₀ t * cos (ψ + ξ₀ * (a + 1) - ξ₀ * t)) volume a
      (a + 1) := Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable wA volume a (a + 1) := hwA.intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun t => wB t * (a + 1 - t)) volume a (a + 1) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i3 (i4.const_mul _)]
  have key := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := a) (b := a + 1)
    (f := fun t => K t * cos (ψ + ξ * (a + 1) - ξ * t) - K₀ t * cos (ψ + ξ₀ * (a + 1) - ξ₀ * t))
    (g := fun t => wA t + |ξ - ξ₀| * (wB t * (a + 1 - t))) (by linarith)
    (Filter.Eventually.of_forall fun t ht => by
      have h1 : a ≤ t := ht.1.le
      have h2 : t ≤ a + 1 := ht.2
      rw [Real.norm_eq_abs]
      have hc := abs_cos_sub_cos_le (ψ + ξ * (a + 1) - ξ * t) (ψ + ξ₀ * (a + 1) - ξ₀ * t)
      have e : ψ + ξ * (a + 1) - ξ * t - (ψ + ξ₀ * (a + 1) - ξ₀ * t) = (ξ - ξ₀) * (a + 1 - t) := by
        ring
      rw [e, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ a + 1 - t)] at hc
      have hc1 := abs_cos_le_one (ψ + ξ * (a + 1) - ξ * t)
      have hAt := hA t h1 h2
      have hBt := hB t h1 h2
      have s : K t * cos (ψ + ξ * (a + 1) - ξ * t) - K₀ t * cos (ψ + ξ₀ * (a + 1) - ξ₀ * t)
          = (K t - K₀ t) * cos (ψ + ξ * (a + 1) - ξ * t)
            + K₀ t * (cos (ψ + ξ * (a + 1) - ξ * t) - cos (ψ + ξ₀ * (a + 1) - ξ₀ * t)) := by ring
      rw [s]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 : |K t - K₀ t| * |cos (ψ + ξ * (a + 1) - ξ * t)| ≤ wA t :=
        (mul_le_mul hAt hc1 (abs_nonneg _) ((abs_nonneg _).trans hAt)).trans (by rw [mul_one])
      have t2 : |K₀ t| * |cos (ψ + ξ * (a + 1) - ξ * t) - cos (ψ + ξ₀ * (a + 1) - ξ₀ * t)|
          ≤ wB t * (|ξ - ξ₀| * (a + 1 - t)) :=
        mul_le_mul hBt hc (abs_nonneg _) ((abs_nonneg _).trans hBt)
      linarith)
    ((i3.add (i4.const_mul _)))
  rw [Real.norm_eq_abs] at key
  exact key

theorem window_sq_integral (a : ℝ) : ∫ t in a..(a + 1), (t - a) ^ 2 = 1 / 3 := by
  have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 2) (a := a) (b := a + 1) a
  rw [h]; simp [integral_pow]; norm_num

theorem window_sq_w_integral (a : ℝ) :
    ∫ t in a..(a + 1), (t - a) ^ 2 * (a + 1 - t) = 1 / 12 := by
  have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 2 * (1 - x))
    (a := a) (b := a + 1) a
  have e : (fun t : ℝ => (t - a) ^ 2 * (a + 1 - t)) = fun t => (t - a) ^ 2 * (1 - (t - a)) := by
    funext t; ring
  rw [e, h]
  have e2 : (fun x : ℝ => x ^ 2 * (1 - x)) = fun x => x ^ 2 - x ^ 3 := by funext x; ring
  rw [e2, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [integral_pow]; norm_num

theorem window_lin_integral (a : ℝ) : ∫ t in a..(a + 1), (t - a) = 1 / 2 := by
  have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) (a := a) (b := a + 1) a
  rw [h]; simp

theorem window_lin_w_integral (a : ℝ) :
    ∫ t in a..(a + 1), (t - a) * (a + 1 - t) = 1 / 6 := by
  have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x * (1 - x))
    (a := a) (b := a + 1) a
  have e : (fun t : ℝ => (t - a) * (a + 1 - t)) = fun t => (t - a) * (1 - (t - a)) := by
    funext t; ring
  rw [e, h]
  have e2 : (fun x : ℝ => x * (1 - x)) = fun x => x - x ^ 2 := by funext x; ring
  rw [e2, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [integral_pow]; norm_num

theorem compV_continuous' (hω : ω ≠ 0) (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) : Continuous (compV k b ω a ψ ψ1 ψ2 ψ3) :=
  continuous_iff_continuousAt.2 fun s => (compV_hasDerivAt hω hψ hψ2 s).continuousAt

/-- **Wave integral of the window companion, from reference to true parameters.** -/
theorem compV_wave_transfer (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hω₀ : 0 < ω₀)
    (hω₀π : ω₀ ≤ π) (hωb : ω ^ 2 * b = k) (hωb₀ : ω₀ ^ 2 * b₀ = k)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x)
    (hΨ : ∀ t, a ≤ t → t ≤ a + 1 → |ψ (t + 1)| ≤ Ψ) (φ ξ ξ₀ : ℝ) :
    |(∫ t in a..(a + 1), compV k b ω a ψ ψ1 ψ2 ψ3 t * cos (φ + ξ * (a + 1) - ξ * t))
        - ∫ t in a..(a + 1), compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t * cos (φ + ξ₀ * (a + 1) - ξ₀ * t)|
      ≤ |ω₀ ^ 2 - ω ^ 2| * Ψ / 12 + |ξ - ξ₀| * Ψ / 24 := by
  have key := wave_transfer (K := compV k b ω a ψ ψ1 ψ2 ψ3) (K₀ := compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3)
    (wA := fun t => |ω₀ ^ 2 - ω ^ 2| * (Ψ / 2) * ((t - a) ^ 2 / 2))
    (wB := fun t => Ψ * ((t - a) ^ 2 / 2))
    (compV_continuous' hω.ne' hψ hψ2) (compV_continuous' hω₀.ne' hψ hψ2)
    (by fun_prop) (by fun_prop) a φ ξ ξ₀
    (fun t h1 h2 => compV_diff_sq hk hω hωπ hω₀ hω₀π hωb hωb₀ hψ hψ1 hψ2 hψ3 hΨ h1 h2)
    (fun t h1 h2 => compV_sq_bound hk hω₀ hω₀π hωb₀ hψ hψ1 hψ2 hψ3 hΨ h1 h2)
  have e1 : (∫ t in a..(a + 1), |ω₀ ^ 2 - ω ^ 2| * (Ψ / 2) * ((t - a) ^ 2 / 2))
      = |ω₀ ^ 2 - ω ^ 2| * Ψ / 12 := by
    have : (fun t : ℝ => |ω₀ ^ 2 - ω ^ 2| * (Ψ / 2) * ((t - a) ^ 2 / 2))
        = fun t => (|ω₀ ^ 2 - ω ^ 2| * Ψ / 4) * (t - a) ^ 2 := by funext t; ring
    rw [this, intervalIntegral.integral_const_mul, window_sq_integral]; ring
  have e2 : (∫ t in a..(a + 1), Ψ * ((t - a) ^ 2 / 2) * (a + 1 - t)) = Ψ / 24 := by
    have : (fun t : ℝ => Ψ * ((t - a) ^ 2 / 2) * (a + 1 - t))
        = fun t => (Ψ / 2) * ((t - a) ^ 2 * (a + 1 - t)) := by funext t; ring
    rw [this, intervalIntegral.integral_const_mul, window_sq_w_integral]; ring
  rw [e1, e2] at key
  linarith

/-- **Mass of the window companion, from reference to true frequency.** -/
theorem compV_mass_transfer (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hω₀ : 0 < ω₀)
    (hω₀π : ω₀ ≤ π) (hωb : ω ^ 2 * b = k) (hωb₀ : ω₀ ^ 2 * b₀ = k)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (hψ3 : ∀ x, HasDerivAt ψ3 0 x)
    (hΨ : ∀ t, a ≤ t → t ≤ a + 1 → |ψ (t + 1)| ≤ Ψ) :
    |(∫ t in a..(a + 1), compV k b ω a ψ ψ1 ψ2 ψ3 t)
        - ∫ t in a..(a + 1), compV k b₀ ω₀ a ψ ψ1 ψ2 ψ3 t|
      ≤ |ω₀ ^ 2 - ω ^ 2| * Ψ / 12 := by
  have h := compV_wave_transfer (φ := 0) (ξ := 0) (ξ₀ := 0) hk hω hωπ hω₀ hω₀π hωb hωb₀
    hψ hψ1 hψ2 hψ3 hΨ
  simpa using h

/-- **Wave integral of the oscillator kernel, from reference to true parameters.** -/
theorem sin_wave_transfer (hω₀ : 0 ≤ ω₀) (ω a φ ξ ξ₀ : ℝ) :
    |(∫ t in a..(a + 1), sin (ω * (t - a)) * cos (φ + ξ * (a + 1) - ξ * t))
        - ∫ t in a..(a + 1), sin (ω₀ * (t - a)) * cos (φ + ξ₀ * (a + 1) - ξ₀ * t)|
      ≤ |ω - ω₀| / 2 + |ξ - ξ₀| * ω₀ / 6 := by
  have key := wave_transfer (K := fun t => sin (ω * (t - a))) (K₀ := fun t => sin (ω₀ * (t - a)))
    (wA := fun t => |ω - ω₀| * (t - a)) (wB := fun t => ω₀ * (t - a))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) a φ ξ ξ₀
    (fun t h1 h2 => by
      have h := abs_sin_sub_sin_le (ω * (t - a)) (ω₀ * (t - a))
      rw [← sub_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ t - a)] at h
      exact h)
    (fun t h1 h2 => by
      have h := abs_sin_le_abs (x := ω₀ * (t - a))
      rwa [abs_of_nonneg (mul_nonneg hω₀ (by linarith))] at h)
  have e1 : (∫ t in a..(a + 1), |ω - ω₀| * (t - a)) = |ω - ω₀| / 2 := by
    rw [intervalIntegral.integral_const_mul, window_lin_integral]; ring
  have e2 : (∫ t in a..(a + 1), ω₀ * (t - a) * (a + 1 - t)) = ω₀ / 6 := by
    have : (fun t : ℝ => ω₀ * (t - a) * (a + 1 - t))
        = fun t => ω₀ * ((t - a) * (a + 1 - t)) := by funext t; ring
    rw [this, intervalIntegral.integral_const_mul, window_lin_w_integral]
    ring
  rw [e1, e2] at key
  linarith

/-- Mass of the oscillator kernel on the window. -/
theorem window_sin_mass {ω : ℝ} (hω : ω ≠ 0) (a : ℝ) :
    ω * ∫ t in a..(a + 1), sin (ω * (t - a)) = 1 - cos ω := by
  have h : ∀ t ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun t : ℝ => -cos (ω * (t - a)) / ω) (sin (ω * (t - a))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => ω * (s - a)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ω
    have h2 := (((hasDerivAt_cos _).comp t h1).neg).div_const ω
    convert h2 using 1
    · funext x; simp [neg_div]
    · field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [show ω * (a + 1 - a) = ω by ring, show ω * (a - a) = 0 by ring, cos_zero]
  field_simp
  ring

end LatticeFracture

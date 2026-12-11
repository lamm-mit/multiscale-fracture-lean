/-
# The wave-remainder coefficients of the bound system

`sysRx` and `sysRv` carry the exponentially small remainder of the wake wave of the harmonic
crack.  They are bounded by the value of the remainder weight at the right end of the window.
-/
import LatticeFracture.Analytic.RestCoef

namespace LatticeFracture

open Set Real

variable {k kp b ω ηs L α β' β : ℝ}

/-- The remainder weight on the window is at most its value at the right end. -/
theorem remW_le {t : ℝ} (h : t ≤ ηs + 1) :
    exp (3 * t) + exp (3 * (t - 1)) ≤ exp (3 * (ηs + 1)) * (1 + exp (-3)) := by
  have e : exp (3 * (t - 1)) = exp (3 * t) * exp (-3) := by rw [← exp_add]; ring_nf
  have h1 : exp (3 * t) ≤ exp (3 * (ηs + 1)) := exp_le_exp.mpr (by linarith)
  have h2 : 0 < 1 + exp (-3) := by positivity
  rw [e]; nlinarith [exp_pos (3 * t)]

theorem remW_end : exp (3 * (ηs + 1)) + exp (3 * ηs) = exp (3 * (ηs + 1)) * (1 + exp (-3)) := by
  have e : exp (3 * ηs) = exp (3 * (ηs + 1)) * exp (-3) := by rw [← exp_add]; ring_nf
  rw [e]; ring

/-- The remainder integral of the window companion. -/
theorem sRvI_le (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hωb : ω ^ 2 * b = k) (hL : 1 ≤ L)
    {Wu : ℝ} (hW : exp (3 * (ηs + 1)) * (1 + exp (-3)) ≤ Wu) :
    sRvI k b ω ηs L α β' ≤ (|α| + |β'|) / 6 * Wu := by
  unfold sRvI
  have hΨ : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |cubT L α β' (ηs + 1) (t + 1)| ≤ |α| + |β'| :=
    fun t h1 h2 => cubT_window_abs_le hL h1 h2
  have hWu : 0 ≤ Wu := le_trans (by positivity) hW
  have hpt : ∀ t ∈ Icc ηs (ηs + 1),
      |winV k b ω ηs L α β' t| * (exp (3 * t) + exp (3 * (t - 1)))
        ≤ (|α| + |β'|) / 2 * Wu * (t - ηs) ^ 2 := by
    intro t ht
    have h := compV_sq_bound (a := ηs) hk hω hωπ hωb cubT_hasDerivAt cubT1_hasDerivAt
      cubT2_hasDerivAt cubT3_hasDerivAt hΨ ht.1 ht.2
    have h' : |winV k b ω ηs L α β' t| ≤ (|α| + |β'|) * ((t - ηs) ^ 2 / 2) := h
    have hw := (remW_le ht.2).trans hW
    have hw0 : 0 ≤ exp (3 * t) + exp (3 * (t - 1)) := by positivity
    have hab : 0 ≤ (|α| + |β'|) * ((t - ηs) ^ 2 / 2) := by positivity
    calc |winV k b ω ηs L α β' t| * (exp (3 * t) + exp (3 * (t - 1)))
        ≤ (|α| + |β'|) * ((t - ηs) ^ 2 / 2) * Wu := mul_le_mul h' hw hw0 hab
      _ = (|α| + |β'|) / 2 * Wu * (t - ηs) ^ 2 := by ring
  have hc : Continuous (winV k b ω ηs L α β') := winV_continuous hω.ne'
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : ηs ≤ ηs + 1)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable
      (u := fun t : ℝ => (|α| + |β'|) / 2 * Wu * (t - ηs) ^ 2) (by fun_prop) _ _) hpt
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, window_sq_integral]; ring

/-- The remainder integral of the oscillator kernel. -/
theorem sRsI_le (hω : 0 < ω) (hωπ : ω ≤ π) {Wu : ℝ}
    (hW : exp (3 * (ηs + 1)) * (1 + exp (-3)) ≤ Wu) :
    sRsI ω ηs ≤ sMs ω ηs * Wu := by
  unfold sRsI sMs
  have hpt : ∀ t ∈ Icc ηs (ηs + 1),
      |sin (ω * (t - ηs))| * (exp (3 * t) + exp (3 * (t - 1))) ≤ Wu * sin (ω * (t - ηs)) := by
    intro t ht
    have h0 : 0 ≤ sin (ω * (t - ηs)) :=
      sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω.le (by linarith [ht.1]))
        (by nlinarith [ht.1, ht.2])
    rw [abs_of_nonneg h0, mul_comm Wu]
    exact mul_le_mul_of_nonneg_left ((remW_le ht.2).trans hW) h0
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : ηs ≤ ηs + 1)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable
      (u := fun t : ℝ => Wu * sin (ω * (t - ηs))) (by fun_prop) _ _) hpt
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul]; ring

theorem sRvI_nonneg : 0 ≤ sRvI k b ω ηs L α β' := by
  unfold sRvI
  exact intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity

theorem sRsI_nonneg : 0 ≤ sRsI ω ηs := by
  unfold sRsI
  exact intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity

/-- Upper bound of the wave-remainder coefficient of the crossing relation. -/
theorem sysRx_le (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hωb : ω ^ 2 * b = k) (hL : 1 ≤ L)
    {Wu Au ou ms hu : ℝ} (hW : exp (3 * (ηs + 1)) * (1 + exp (-3)) ≤ Wu)
    (hA0 : 0 ≤ sysA k b ω ηs L α β') (hA : sysA k b ω ηs L α β' ≤ Au) (ho : ω ≤ ou)
    (hms : sMs ω ηs ≤ ms) (hR0 : 0 ≤ harmR k kp β) (hp : 0 < kp / (k - b))
    (hh : harmR k kp β / (kp / (k - b)) ≤ hu) :
    sysRx k kp b ω ηs L α β' β ≤ hu * (Wu * (1 + Au * ((|α| + |β'|) / 6) + ou * ms)) := by
  unfold sysRx
  have hWu : 0 ≤ Wu := le_trans (by positivity) hW
  have hv := sRvI_le (α := α) (β' := β') hk hω hωπ hωb hL hW
  have hv0 := sRvI_nonneg (k := k) (b := b) (ω := ω) (ηs := ηs) (L := L) (α := α) (β' := β')
  have hs := sRsI_le hω hωπ hW
  have hs0 := sRsI_nonneg (ω := ω) (ηs := ηs)
  have hms0 : 0 ≤ sMs ω ηs := by
    have h := sMs_eq (ηs := ηs) hω.ne'
    have e : sMs ω ηs = (1 - cos ω) / ω := by field_simp; linarith
    rw [e]
    exact div_nonneg (by linarith [cos_le_one ω]) hω.le
  have hab : 0 ≤ (|α| + |β'|) / 6 := by positivity
  have h1 : sysA k b ω ηs L α β' * sRvI k b ω ηs L α β' ≤ Au * ((|α| + |β'|) / 6 * Wu) :=
    mul_le_mul hA hv hv0 (hA0.trans hA)
  have h2 : ω * sRsI ω ηs ≤ ou * (ms * Wu) :=
    mul_le_mul ho (hs.trans (mul_le_mul_of_nonneg_right hms hWu)) hs0 (hω.le.trans ho)
  have e : (harmR k kp β * (exp (3 * (ηs + 1)) + exp (3 * ηs))
      + sysA k b ω ηs L α β' * (harmR k kp β * sRvI k b ω ηs L α β')
      + ω * (harmR k kp β * sRsI ω ηs)) / (kp / (k - b))
      = harmR k kp β / (kp / (k - b)) * (exp (3 * (ηs + 1)) + exp (3 * ηs)
        + sysA k b ω ηs L α β' * sRvI k b ω ηs L α β' + ω * sRsI ω ηs) := by ring
  rw [e, remW_end]
  have hq0 : 0 ≤ harmR k kp β / (kp / (k - b)) := div_nonneg hR0 hp.le
  have hin0 : 0 ≤ exp (3 * (ηs + 1)) * (1 + exp (-3))
      + sysA k b ω ηs L α β' * sRvI k b ω ηs L α β' + ω * sRsI ω ηs := by positivity
  refine mul_le_mul hh ?_ hin0 (hq0.trans hh)
  linarith

theorem sysRx_nonneg (hω : 0 ≤ ω) (hA0 : 0 ≤ sysA k b ω ηs L α β') (hR0 : 0 ≤ harmR k kp β)
    (hp : 0 < kp / (k - b)) : 0 ≤ sysRx k kp b ω ηs L α β' β := by
  unfold sysRx
  have hv0 := sRvI_nonneg (k := k) (b := b) (ω := ω) (ηs := ηs) (L := L) (α := α) (β' := β')
  have hs0 := sRsI_nonneg (ω := ω) (ηs := ηs)
  positivity

/-- Upper bound of the wave-remainder coefficient of the multiple relation. -/
theorem sysRv_le (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hωb : ω ^ 2 * b = k) (hL : 1 ≤ L)
    {Wu hu : ℝ} (hW : exp (3 * (ηs + 1)) * (1 + exp (-3)) ≤ Wu) (hR0 : 0 ≤ harmR k kp β)
    (hp : 0 < kp / (k - b)) (hh : harmR k kp β / (kp / (k - b)) ≤ hu) :
    sysRv k kp b ω ηs L α β' β ≤ hu * ((|α| + |β'|) / 6 * Wu) := by
  unfold sysRv
  have hv := sRvI_le (α := α) (β' := β') hk hω hωπ hωb hL hW
  have hv0 := sRvI_nonneg (k := k) (b := b) (ω := ω) (ηs := ηs) (L := L) (α := α) (β' := β')
  rw [mul_div_right_comm]
  exact mul_le_mul hh hv hv0 ((div_nonneg hR0 hp.le).trans hh)

theorem sysRv_nonneg (hR0 : 0 ≤ harmR k kp β) (hp : 0 < kp / (k - b)) :
    0 ≤ sysRv k kp b ω ηs L α β' β := by
  unfold sysRv
  have hv0 := sRvI_nonneg (k := k) (b := b) (ω := ω) (ηs := ηs) (L := L) (α := α) (β' := β')
  positivity

/-- The normalized remainder constant: `harmR / drift ≤ (1 − b/k) · β / ((3 + β)(1 − 0.158) · 2.592)`. -/
theorem harmR_div_le (hk : 0 < k) (hkp : 0 < kp) (hkb : b < k) (hβ : 0 < β) {bl βu : ℝ}
    (hb : bl * k ≤ b) (hβu : β ≤ βu) :
    harmR k kp β / (kp / (k - b))
      ≤ (1 - bl) * (βu / (3 + βu)) / (1 - 0.158) / 2.592 := by
  have he : exp 0.158 ≤ 1 / (1 - 0.158) :=
    (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le
  have hkb' : 0 < k - b := by linarith
  have e : harmR k kp β / (kp / (k - b))
      = (k - b) / k * (β / (3 + β)) * exp 0.158 / 2.592 := by
    unfold harmR; field_simp
  rw [e]
  have h1 : (k - b) / k ≤ 1 - bl := by rw [div_le_iff₀ hk]; linarith
  have h2 : β / (3 + β) ≤ βu / (3 + βu) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h10 : 0 ≤ (k - b) / k := by positivity
  have h20 : 0 ≤ β / (3 + β) := by positivity
  have h3 : (k - b) / k * (β / (3 + β)) ≤ (1 - bl) * (βu / (3 + βu)) :=
    mul_le_mul h1 h2 h20 (h10.trans h1)
  have h30 : 0 ≤ (k - b) / k * (β / (3 + β)) := by positivity
  have h4 : (k - b) / k * (β / (3 + β)) * exp 0.158
      ≤ (1 - bl) * (βu / (3 + βu)) * (1 / (1 - 0.158)) :=
    mul_le_mul h3 he (exp_pos _).le (h30.trans h3)
  calc (k - b) / k * (β / (3 + β)) * exp 0.158 / 2.592
      ≤ (1 - bl) * (βu / (3 + βu)) * (1 / (1 - 0.158)) / 2.592 :=
        div_le_div_of_nonneg_right h4 (by norm_num)
    _ = (1 - bl) * (βu / (3 + βu)) / (1 - 0.158) / 2.592 := by ring

end LatticeFracture

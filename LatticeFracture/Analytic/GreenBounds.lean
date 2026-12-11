/-
# Tools for the Green weight of a cubic test function

Monotonicity and sub-additivity of `greenW`, the elementary inequality `|x| ≤ (x² + c²)/(2c)`,
and closed forms for integrals of cubics with weight `1` and with the exponential weight.
-/
import LatticeFracture.Analytic.ExpPoly

namespace LatticeFracture

open Set Real intervalIntegral

theorem abs_le_amgm (x : ℝ) {c : ℝ} (hc : 0 < c) : |x| ≤ (x ^ 2 + c ^ 2) / (2 * c) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - c), sq_abs x]

theorem abs_le_amgm_near {x x₀ r c : ℝ} (h : |x - x₀| ≤ r) (hc : 0 < c) :
    |x| ≤ (x₀ ^ 2 + c ^ 2) / (2 * c) + r := by
  have h1 : |x| ≤ |x₀| + |x - x₀| := by
    have := abs_add_le x₀ (x - x₀)
    rwa [add_sub_cancel] at this
  linarith [abs_le_amgm x₀ hc]

/-- The Green weight is bounded by bounds of its five integrals. -/
theorem greenW_le_of {k kp b p q I1 I2 I3 I4 I5 : ℝ} {ψ ψ2 wt : ℝ → ℝ} (hkb : b ≤ k)
    (hk : 0 ≤ k) (hkp : 0 ≤ kp)
    (h1 : ∫ s in p..q, |ψ2 s| * wt s ≤ I1) (h2 : ∫ s in p..(p + 1), |ψ (s - 1)| * wt s ≤ I2)
    (h3 : ∫ s in (q - 1)..q, |ψ (s + 1)| * wt s ≤ I3)
    (h4 : ∫ s in q..(q + 1), |ψ (s - 1)| * wt s ≤ I4) (h5 : ∫ s in p..q, |ψ s| * wt s ≤ I5) :
    greenW k kp b p q ψ ψ2 wt ≤ (k - b) * I1 + k * I2 + k * I3 + k * I4 + kp * I5 := by
  unfold greenW
  have a1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hkb)
  have a2 := mul_le_mul_of_nonneg_left h2 hk
  have a3 := mul_le_mul_of_nonneg_left h3 hk
  have a4 := mul_le_mul_of_nonneg_left h4 hk
  have a5 := mul_le_mul_of_nonneg_left h5 hkp
  linarith

/-- A bound of `∫ |f| w` from a pointwise bound `|f| w ≤ B` on the interval. -/
theorem integral_abs_mul_le {f w B : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hw : Continuous w) (hB : Continuous B)
    (h : ∀ s, a ≤ s → s ≤ b → |f s| * w s ≤ B s) :
    ∫ s in a..b, |f s| * w s ≤ ∫ s in a..b, B s :=
  integral_mono_on hab ((hf.abs.mul hw).intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (hB.intervalIntegrable (μ := MeasureTheory.volume) _ _) (fun s hs => h s hs.1 hs.2)

/-- Integral of a cubic in `s - p`. -/
theorem cubic_integral (c0 c1 c2 c3 p a b : ℝ) :
    ∫ s in a..b, (c0 + c1 * (s - p) + c2 * (s - p) ^ 2 + c3 * (s - p) ^ 3)
      = (c0 * (b - p) + c1 * (b - p) ^ 2 / 2 + c2 * (b - p) ^ 3 / 3 + c3 * (b - p) ^ 4 / 4)
        - (c0 * (a - p) + c1 * (a - p) ^ 2 / 2 + c2 * (a - p) ^ 3 / 3 + c3 * (a - p) ^ 4 / 4) := by
  have hG : ∀ x ∈ uIcc a b, HasDerivAt
      (fun s : ℝ => c0 * (s - p) + c1 * (s - p) ^ 2 / 2 + c2 * (s - p) ^ 3 / 3
        + c3 * (s - p) ^ 4 / 4)
      (c0 + c1 * (x - p) + c2 * (x - p) ^ 2 + c3 * (x - p) ^ 3) x := by
    intro x _
    have hy : HasDerivAt (fun s : ℝ => s - p) 1 x := (hasDerivAt_id' x).sub_const p
    have h := (((hy.const_mul c0).add (((hy.pow 2).const_mul c1).div_const 2)).add
      (((hy.pow 3).const_mul c2).div_const 3)).add (((hy.pow 4).const_mul c3).div_const 4)
    convert h using 1
    push_cast
    ring
  have hint : IntervalIntegrable
      (fun s : ℝ => c0 + c1 * (s - p) + c2 * (s - p) ^ 2 + c3 * (s - p) ^ 3)
      MeasureTheory.volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt hG hint]

/-- Integral of a cubic in `s - p` against `e^{-lam (s - p)}` over `[p, p + h]`. -/
theorem cubic_exp_integral (c0 c1 c2 c3 p h : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    ∫ s in p..(p + h),
        (c0 + c1 * (s - p) + c2 * (s - p) ^ 2 + c3 * (s - p) ^ 3) * exp (-lam * (s - p))
      = (c0 / lam + c1 / lam ^ 2 + 2 * c2 / lam ^ 3 + 6 * c3 / lam ^ 4)
        - exp (-lam * h) * ((c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3) / lam
            + (c1 + 2 * c2 * h + 3 * c3 * h ^ 2) / lam ^ 2 + (2 * c2 + 6 * c3 * h) / lam ^ 3
            + 6 * c3 / lam ^ 4) := by
  have hy : ∀ x : ℝ, HasDerivAt (fun s : ℝ => s - p) 1 x := fun x =>
    (hasDerivAt_id' x).sub_const p
  have hd0 : ∀ x : ℝ, HasDerivAt
      (fun s : ℝ => c0 + c1 * (s - p) + c2 * (s - p) ^ 2 + c3 * (s - p) ^ 3)
      ((fun s : ℝ => c1 + 2 * c2 * (s - p) + 3 * c3 * (s - p) ^ 2) x) x := by
    intro x
    have h := (((hy x).const_mul c1).const_add c0).add (((hy x).pow 2).const_mul c2) |>.add
      (((hy x).pow 3).const_mul c3)
    convert h using 1
    push_cast
    ring
  have hd1 : ∀ x : ℝ, HasDerivAt (fun s : ℝ => c1 + 2 * c2 * (s - p) + 3 * c3 * (s - p) ^ 2)
      ((fun s : ℝ => 2 * c2 + 6 * c3 * (s - p)) x) x := by
    intro x
    have h := (((hy x).const_mul (2 * c2)).const_add c1).add (((hy x).pow 2).const_mul (3 * c3))
    convert h using 1
    push_cast
    ring
  have hd2 : ∀ x : ℝ, HasDerivAt (fun s : ℝ => 2 * c2 + 6 * c3 * (s - p))
      ((fun _ : ℝ => 6 * c3) x) x := by
    intro x
    have h := ((hy x).const_mul (6 * c3)).const_add (2 * c2)
    convert h using 1
    ring
  have hd3 : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => 6 * c3) 0 x := fun x => hasDerivAt_const x _
  rw [exp_poly_integral hd0 hd1 hd2 hd3 hlam p p (p + h)]
  unfold expPrim
  have e0 : exp (-lam * (p - p)) = 1 := by simp
  have e1 : exp (-lam * (p + h - p)) = exp (-lam * h) := by congr 1; ring
  rw [e0, e1]
  simp only [sub_self, add_sub_cancel_left]
  ring

/-- `∫ |f + d g| w ≤ ∫ |f| w + |d| ∫ |g| w` for a nonnegative weight. -/
theorem integral_abs_add_le {f g w : ℝ → ℝ} {a b : ℝ} (d : ℝ) (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g) (hw : Continuous w) (hw0 : ∀ s, 0 ≤ w s) :
    ∫ s in a..b, |f s + d * g s| * w s
      ≤ (∫ s in a..b, |f s| * w s) + |d| * ∫ s in a..b, |g s| * w s := by
  have i1 : IntervalIntegrable (fun s => |f s| * w s) MeasureTheory.volume a b :=
    (hf.abs.mul hw).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => |g s| * w s) MeasureTheory.volume a b :=
    (hg.abs.mul hw).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 (i2.const_mul _)]
  refine integral_mono_on hab
    (((hf.add (continuous_const.mul hg)).abs.mul hw).intervalIntegrable _ _)
    (i1.add (i2.const_mul _)) ?_
  intro s _
  have h := abs_add_le (f s) (d * g s)
  rw [abs_mul] at h
  nlinarith [hw0 s, mul_le_mul_of_nonneg_right h (hw0 s)]

/-- **Sub-additivity of the Green weight in the first parameter of the cubic.** -/
theorem greenW_cub_subadd {k kp b p q L α α₀ β : ℝ} {wt : ℝ → ℝ} (hkb : b ≤ k) (hk : 0 ≤ k)
    (hkp : 0 ≤ kp) (hpq : p ≤ q) (hwt : Continuous wt) (hw0 : ∀ s, 0 ≤ wt s) :
    greenW k kp b p q (cubT L α β p) (cubT2 L α β p) wt
      ≤ greenW k kp b p q (cubT L α₀ β p) (cubT2 L α₀ β p) wt
        + |α - α₀| * greenW k kp b p q (cubT L 1 0 p) (cubT2 L 1 0 p) wt := by
  have e0 : ∀ t, cubT L α β p t = cubT L α₀ β p t + (α - α₀) * cubT L 1 0 p t := by
    intro t; unfold cubT; ring
  have e2 : ∀ t, cubT2 L α β p t = cubT2 L α₀ β p t + (α - α₀) * cubT2 L 1 0 p t := by
    intro t; unfold cubT2; ring
  have c0 : ∀ a b' : ℝ, Continuous (cubT L a b' p) := fun _ _ => cubT_continuous
  have c2 : ∀ a b' : ℝ, Continuous (cubT2 L a b' p) := fun a b' =>
    continuous_iff_continuousAt.mpr fun x => (cubT2_hasDerivAt (L := L) (α := a) (β := b')
      (p := p) x).continuousAt
  have h1 := integral_abs_add_le (f := cubT2 L α₀ β p) (g := cubT2 L 1 0 p) (w := wt) (α - α₀)
    hpq (c2 _ _) (c2 _ _) hwt hw0
  have h2 := integral_abs_add_le (f := fun s => cubT L α₀ β p (s - 1))
    (g := fun s => cubT L 1 0 p (s - 1)) (w := wt) (α - α₀) (by linarith : p ≤ p + 1)
    ((c0 _ _).comp (by fun_prop)) ((c0 _ _).comp (by fun_prop)) hwt hw0
  have h3 := integral_abs_add_le (f := fun s => cubT L α₀ β p (s + 1))
    (g := fun s => cubT L 1 0 p (s + 1)) (w := wt) (α - α₀) (by linarith : q - 1 ≤ q)
    ((c0 _ _).comp (by fun_prop)) ((c0 _ _).comp (by fun_prop)) hwt hw0
  have h4 := integral_abs_add_le (f := fun s => cubT L α₀ β p (s - 1))
    (g := fun s => cubT L 1 0 p (s - 1)) (w := wt) (α - α₀) (by linarith : q ≤ q + 1)
    ((c0 _ _).comp (by fun_prop)) ((c0 _ _).comp (by fun_prop)) hwt hw0
  have h5 := integral_abs_add_le (f := cubT L α₀ β p) (g := cubT L 1 0 p) (w := wt) (α - α₀)
    hpq (c0 _ _) (c0 _ _) hwt hw0
  unfold greenW
  simp only [e0, e2]
  have a1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hkb)
  have a2 := mul_le_mul_of_nonneg_left h2 hk
  have a3 := mul_le_mul_of_nonneg_left h3 hk
  have a4 := mul_le_mul_of_nonneg_left h4 hk
  have a5 := mul_le_mul_of_nonneg_left h5 hkp
  linarith

/-- Weight `1`: a pointwise cubic bound of `|f|` integrates in closed form. -/
theorem int_abs_one_le {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (p c0 c1 c2 c3 : ℝ)
    (hpt : ∀ s, a ≤ s → s ≤ b →
      |f s| ≤ c0 + c1 * (s - p) + c2 * (s - p) ^ 2 + c3 * (s - p) ^ 3) :
    ∫ s in a..b, |f s| * (fun _ : ℝ => (1 : ℝ)) s
      ≤ (c0 * (b - p) + c1 * (b - p) ^ 2 / 2 + c2 * (b - p) ^ 3 / 3 + c3 * (b - p) ^ 4 / 4)
        - (c0 * (a - p) + c1 * (a - p) ^ 2 / 2 + c2 * (a - p) ^ 3 / 3 + c3 * (a - p) ^ 4 / 4) := by
  rw [← cubic_integral c0 c1 c2 c3 p a b]
  refine integral_abs_mul_le hab hf continuous_const (by fun_prop) ?_
  intro s h1 h2
  simpa using hpt s h1 h2

/-- Exponential weight on `[ηs + 1, ηs + 1 + h]`: closed form of a pointwise cubic bound. -/
theorem int_abs_exp_le {f : ℝ → ℝ} (hf : Continuous f) (ηs : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (c0 c1 c2 c3 : ℝ)
    (hpt : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 1 + h →
      |f s| ≤ c0 + c1 * (s - (ηs + 1)) + c2 * (s - (ηs + 1)) ^ 2 + c3 * (s - (ηs + 1)) ^ 3) :
    ∫ s in (ηs + 1)..(ηs + 1 + h), |f s| * expW ηs s
      ≤ (c0 / (7 / 2) + c1 / (7 / 2) ^ 2 + 2 * c2 / (7 / 2) ^ 3 + 6 * c3 / (7 / 2) ^ 4)
        - exp (-(7 / 2) * h) * ((c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3) / (7 / 2)
            + (c1 + 2 * c2 * h + 3 * c3 * h ^ 2) / (7 / 2) ^ 2
            + (2 * c2 + 6 * c3 * h) / (7 / 2) ^ 3 + 6 * c3 / (7 / 2) ^ 4) := by
  rw [← cubic_exp_integral c0 c1 c2 c3 (ηs + 1) h (lam := 7 / 2) (by norm_num)]
  have e : ∀ s : ℝ, expW ηs s = exp (-(7 / 2) * (s - (ηs + 1))) := by
    intro s; unfold expW; congr 1; ring
  refine integral_abs_mul_le (by linarith) hf expW_continuous (by fun_prop) ?_
  intro s h1 h2
  rw [e s]
  exact mul_le_mul_of_nonneg_right (hpt s h1 h2) (exp_pos _).le

theorem exp_neg_far : exp (-(7 / 2 : ℝ) * 9) ≤ 1 / 10 ^ 13 := by
  have h := exp_seven_half_bounds.1
  have e : exp (-(7 / 2 : ℝ) * 9) = (exp (7 / 2))⁻¹ ^ 9 := by
    rw [← exp_neg, ← exp_nat_mul]; congr 1; norm_num
  rw [e]
  have hpos : (0 : ℝ) < exp (7 / 2) := exp_pos _
  have h1 : (exp (7 / 2))⁻¹ ≤ 1 / 33 := by
    rw [one_div]; exact (inv_le_inv₀ hpos (by norm_num)).mpr (by linarith)
  calc (exp (7 / 2))⁻¹ ^ 9 ≤ (1 / 33 : ℝ) ^ 9 := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) h1 9
    _ ≤ 1 / 10 ^ 13 := by norm_num

/-- Exponential weight at the far end of the support of the test function. -/
theorem int_abs_far_le {f : ℝ → ℝ} (hf : Continuous f) {ηs a b M : ℝ} (hb : b = a + 1)
    (ha : ηs + 10 ≤ a) (hpt : ∀ s, a ≤ s → s ≤ b → |f s| ≤ M) :
    ∫ s in a..b, |f s| * expW ηs s ≤ M * (1 / 10 ^ 13) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hpt a le_rfl (by linarith))
  have h := integral_abs_mul_le (B := fun _ => M * (1 / 10 ^ 13)) (by linarith : a ≤ b) hf
    expW_continuous continuous_const (by
      intro s h1 h2
      have hw : expW ηs s ≤ 1 / 10 ^ 13 := by
        refine le_trans ?_ exp_neg_far
        unfold expW
        apply exp_le_exp.mpr
        linarith
      exact mul_le_mul (hpt s h1 h2) hw (exp_pos _).le hM)
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, hb]
  simp

/-- `int_abs_exp_le` on the unit interval with the numeric lower bound of `e^{-7/2}`. -/
theorem int_abs_exp_unit_le {f : ℝ → ℝ} (hf : Continuous f) (ηs c0 c1 c2 c3 : ℝ)
    (hpt : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 1 + 1 →
      |f s| ≤ c0 + c1 * (s - (ηs + 1)) + c2 * (s - (ηs + 1)) ^ 2 + c3 * (s - (ηs + 1)) ^ 3)
    (hP : 0 ≤ (c0 + c1 + c2 + c3) / (7 / 2) + (c1 + 2 * c2 + 3 * c3) / (7 / 2) ^ 2
      + (2 * c2 + 6 * c3) / (7 / 2) ^ 3 + 6 * c3 / (7 / 2) ^ 4) :
    ∫ s in (ηs + 1)..(ηs + 1 + 1), |f s| * expW ηs s
      ≤ (c0 / (7 / 2) + c1 / (7 / 2) ^ 2 + 2 * c2 / (7 / 2) ^ 3 + 6 * c3 / (7 / 2) ^ 4)
        - 10000 / 331172 * ((c0 + c1 + c2 + c3) / (7 / 2) + (c1 + 2 * c2 + 3 * c3) / (7 / 2) ^ 2
            + (2 * c2 + 6 * c3) / (7 / 2) ^ 3 + 6 * c3 / (7 / 2) ^ 4) := by
  have h := int_abs_exp_le hf ηs (h := 1) zero_le_one c0 c1 c2 c3 hpt
  have hE : (10000 / 331172 : ℝ) ≤ exp (-(7 / 2) * 1) := by
    have h2 := exp_seven_half_bounds.2
    have hpos : (0 : ℝ) < exp (7 / 2) := exp_pos _
    have e : exp (-(7 / 2 : ℝ) * 1) = (exp (7 / 2))⁻¹ := by rw [← exp_neg]; congr 1; ring
    rw [e, show (10000 / 331172 : ℝ) = (33.1172 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ hpos h2.le
  have hm := mul_le_mul_of_nonneg_right hE hP
  have eB : (c0 + c1 * 1 + c2 * 1 ^ 2 + c3 * 1 ^ 3) / (7 / 2)
      + (c1 + 2 * c2 * 1 + 3 * c3 * 1 ^ 2) / (7 / 2) ^ 2 + (2 * c2 + 6 * c3 * 1) / (7 / 2) ^ 3
      + 6 * c3 / (7 / 2) ^ 4
      = (c0 + c1 + c2 + c3) / (7 / 2) + (c1 + 2 * c2 + 3 * c3) / (7 / 2) ^ 2
        + (2 * c2 + 6 * c3) / (7 / 2) ^ 3 + 6 * c3 / (7 / 2) ^ 4 := by ring
  rw [eB] at h
  linarith

/-- `int_abs_exp_le` with the boundary term at the far end dropped. -/
theorem int_abs_exp_long_le {f : ℝ → ℝ} (hf : Continuous f) (ηs : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (c0 c1 c2 c3 : ℝ)
    (hpt : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 1 + h →
      |f s| ≤ c0 + c1 * (s - (ηs + 1)) + c2 * (s - (ηs + 1)) ^ 2 + c3 * (s - (ηs + 1)) ^ 3)
    (hP : 0 ≤ (c0 + c1 * h + c2 * h ^ 2 + c3 * h ^ 3) / (7 / 2)
      + (c1 + 2 * c2 * h + 3 * c3 * h ^ 2) / (7 / 2) ^ 2
      + (2 * c2 + 6 * c3 * h) / (7 / 2) ^ 3 + 6 * c3 / (7 / 2) ^ 4) :
    ∫ s in (ηs + 1)..(ηs + 1 + h), |f s| * expW ηs s
      ≤ c0 / (7 / 2) + c1 / (7 / 2) ^ 2 + 2 * c2 / (7 / 2) ^ 3 + 6 * c3 / (7 / 2) ^ 4 := by
  have h' := int_abs_exp_le hf ηs hh c0 c1 c2 c3 hpt
  have hm := mul_nonneg (exp_pos (-(7 / 2) * h)).le hP
  linarith

end LatticeFracture

/-
# Exact split of the velocity profile of the steady crack

The derivative of the constructed crack profile is the inverse transform, on a line below
the real axis, of `-iξ Φ(ξ) = Q(ξ) / (ξ (ξ² - ξ₁²))` with `Q = i k_p U⁺ / H4`.  The three
real poles are split off with explicitly invertible terms
`Q(p) (1/(ξ - p) - 1/(ξ - p + iγ))` (the emitted strain for `p = 0`, the radiated wave for
`p = ±ξ₁`), whose inverse transforms have modulus at most `|Q(p)|` everywhere.  The
remainder `RemF` is analytic across the real axis, so its line of integration can be moved
onto the real axis (`WHData.velocity_split`).  This gives a bound on the velocity profile
by quantities on the real axis only (`WHData.velocity_bound`).
-/
import LatticeFracture.WienerHopf.WakeEstimate

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- `i e^{-ics}` behind the tip, damped by `e^{-γs}` ahead. -/
noncomputable def Fg (γ c : ℝ) (s : ℝ) : ℂ :=
  if s ≤ 0 then I * cexp (-(I * c * s)) else I * cexp (-(I * c * s)) * cexp (-((γ : ℂ) * s))

/-- Transform of `Fg γ c`. -/
noncomputable def Tg (γ : ℝ) (p ξ : ℂ) : ℂ := 1 / (ξ - p) - 1 / (ξ - p + I * γ)

theorem norm_cexp_I_real (c s : ℝ) : ‖cexp (-(I * c * s))‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem Fg_norm_le {γ : ℝ} (hγ : 0 ≤ γ) (c s : ℝ) : ‖Fg γ c s‖ ≤ 1 := by
  unfold Fg
  split_ifs with h
  · rw [norm_mul, Complex.norm_I, one_mul, norm_cexp_I_real]
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_cexp_I_real, one_mul, Complex.norm_exp]
    have e : (-((γ : ℂ) * s)).re = -(γ * s) := by simp
    rw [e]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hγ (not_le.mp h).le])

theorem Fg_continuous (γ c : ℝ) : Continuous (Fg γ c) := by
  unfold Fg
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro s hs
  have hs' : s = 0 := hs
  subst hs'; simp

theorem Fg_integrable {γ : ℝ} (c : ℝ) {y : ℝ} (hy : -γ < y) (hy0 : y < 0) :
    Integrable fun s : ℝ => Fg γ c s * cexp (-((y : ℂ) * s)) := by
  set ρ : ℝ := min (-y) (γ + y) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ1 : ρ ≤ -y := min_le_left _ _
  have hρ2 : ρ ≤ γ + y := min_le_right _ _
  have hint : Integrable fun s : ℝ => 2 * (1 + (ρ * s) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' hρ0.ne').const_mul _
  refine hint.mono' ((Fg_continuous γ c).mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have hnorm : ‖cexp (-((y : ℂ) * s))‖ = Real.exp (-(y * s)) := by
    rw [Complex.norm_exp]; congr 1; simp
  rw [norm_mul, hnorm]
  have key : ‖Fg γ c s‖ * Real.exp (-(y * s)) ≤ Real.exp (-(ρ * |s|)) := by
    unfold Fg
    split_ifs with h
    · rw [norm_mul, Complex.norm_I, one_mul, norm_cexp_I_real, one_mul]
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonpos h]; nlinarith
    · have h' : 0 < s := not_le.mp h
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_cexp_I_real, one_mul,
        Complex.norm_exp]
      have e : (-((γ : ℂ) * s)).re = -(γ * s) := by simp
      rw [e, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [abs_of_pos h']; nlinarith
  refine key.trans ?_
  set t : ℝ := ρ * |s| with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : (ρ * s) ^ 2 = t ^ 2 := by rw [ht, mul_pow, mul_pow, sq_abs]
  rw [ht2, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos t)
    (by positivity)]
  nlinarith [Real.quadratic_le_exp_of_nonneg ht0]

theorem Fg_transform {γ : ℝ} (c : ℝ) {y : ℝ} (hy : -γ < y) (hy0 : y < 0) (x : ℝ) :
    Tg γ c ((x : ℂ) + y * I) = ∫ s : ℝ, Fg γ c s * cexp (I * ((x : ℂ) + y * I) * s) := by
  set ξ : ℂ := (x : ℂ) + y * I with hξ
  have him : ξ.im = y := by rw [hξ]; simp
  have h1 : 0 < ((c : ℂ) - ξ).im := by rw [sub_im, him, ofReal_im]; linarith
  have h2 : 0 < (ξ - c + I * γ).im := by
    rw [add_im, sub_im, him, ofReal_im]; simp; linarith
  have hne1' : (c : ℂ) - ξ ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
  have hne1 : ξ - (c : ℂ) ≠ 0 := by
    intro h0; apply hne1'; linear_combination -h0
  have hne2 : ξ - c + I * γ ≠ 0 := by intro h0; rw [h0] at h2; simp at h2
  have hi := integrable_of_weighted (Fg_continuous γ c) (Fg_integrable c hy hy0) x
  unfold Fg at hi ⊢
  rw [piecewise_transform hi]
  have e1 : (∫ s in Ioi (0 : ℝ), I * cexp (-(I * c * ((-s : ℝ) : ℂ))) * cexp (I * (-ξ) * s))
      = I * ∫ s in Ioi (0 : ℝ), cexp (I * ((c : ℂ) - ξ) * s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have e2 : (∫ s in Ioi (0 : ℝ), I * cexp (-(I * c * s)) * cexp (-((γ : ℂ) * s))
        * cexp (I * ξ * s))
      = I * ∫ s in Ioi (0 : ℝ), cexp (I * (ξ - c + I * γ) * s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    linear_combination (-(γ : ℂ) * s) * I_mul_I
  rw [e1, e2, integral_cexp_Ioi h1, integral_cexp_Ioi h2]
  have a1 : I * (I / ((c : ℂ) - ξ)) = 1 / (ξ - c) := by
    rw [← mul_div_assoc, I_mul_I, div_eq_div_iff hne1' hne1]; ring
  have a2 : I * (I / (ξ - c + I * γ)) = -(1 / (ξ - c + I * γ)) := by
    rw [← mul_div_assoc, I_mul_I]; ring
  rw [a1, a2]
  unfold Tg
  ring

theorem Tg_eq {γ : ℝ} {p ξ : ℂ} (h1 : ξ - p ≠ 0) (h2 : ξ - p + I * γ ≠ 0) :
    Tg γ p ξ = I * γ / ((ξ - p) * (ξ - p + I * γ)) := by
  unfold Tg; field_simp; ring

theorem Tg_far {γ : ℝ} (hγ : 0 ≤ γ) (c : ℝ) {ξ : ℂ} (hre : 2 * |c| + 1 ≤ |ξ.re|) :
    ‖Tg γ c ξ‖ ≤ 4 * γ / ξ.re ^ 2 := by
  have hpos : 0 < |ξ.re| := by linarith [abs_nonneg c]
  have hd : |ξ.re| / 2 ≤ |ξ.re - c| := by
    have := abs_sub_abs_le_abs_sub ξ.re c; linarith [abs_nonneg c]
  have n1 : |ξ.re| / 2 ≤ ‖ξ - c‖ := by
    have := Complex.abs_re_le_norm (ξ - c)
    simp only [sub_re, ofReal_re] at this
    linarith
  have n2 : |ξ.re| / 2 ≤ ‖ξ - c + I * γ‖ := by
    have := Complex.abs_re_le_norm (ξ - c + I * γ)
    simp only [add_re, sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, mul_zero,
      sub_zero, add_zero] at this
    linarith
  have h1 : ξ - c ≠ 0 := fun h => by rw [h, norm_zero] at n1; linarith
  have h2 : ξ - c + I * γ ≠ 0 := fun h => by rw [h, norm_zero] at n2; linarith
  have e : ξ.re ^ 2 = |ξ.re| ^ 2 := (sq_abs _).symm
  have hsq : 0 < ξ.re ^ 2 := by rw [e]; positivity
  rw [Tg_eq h1 h2, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hγ, div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2))
      hsq]
  have hp : |ξ.re| / 2 * (|ξ.re| / 2) ≤ ‖ξ - c‖ * ‖ξ - c + I * γ‖ :=
    mul_le_mul n1 n2 (by positivity) (norm_nonneg _)
  calc γ * ξ.re ^ 2 = γ * (4 * (|ξ.re| / 2 * (|ξ.re| / 2))) := by rw [e]; ring
    _ ≤ γ * (4 * (‖ξ - c‖ * ‖ξ - c + I * γ‖)) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ
    _ = 4 * γ * (‖ξ - c‖ * ‖ξ - c + I * γ‖) := by ring

theorem Tg_lineBdd {γ : ℝ} (c : ℝ) {y : ℝ} (hy : -γ < y) (hy0 : y < 0) :
    ∃ C : ℝ, LineBdd (Tg γ c) y C := by
  have hγ : 0 < γ := by linarith
  have im1 : ∀ x : ℝ, ((x : ℂ) + y * I - c).im = y := fun x => by simp
  have im2 : ∀ x : ℝ, ((x : ℂ) + y * I - c + I * γ).im = y + γ := fun x => by simp
  have nz1 : ∀ x : ℝ, (x : ℂ) + y * I - c ≠ 0 := fun x h => by
    have := im1 x; rw [h] at this; simp at this; exact hy0.ne this.symm
  have nz2 : ∀ x : ℝ, (x : ℂ) + y * I - c + I * γ ≠ 0 := fun x h => by
    have := im2 x; rw [h] at this; simp at this; linarith
  have lb1 : ∀ x : ℝ, -y ≤ ‖(x : ℂ) + y * I - c‖ := fun x => by
    have := Complex.abs_im_le_norm ((x : ℂ) + y * I - c)
    rw [im1, abs_of_neg hy0] at this; exact this
  have lb2 : ∀ x : ℝ, γ + y ≤ ‖(x : ℂ) + y * I - c + I * γ‖ := fun x => by
    have := Complex.abs_im_le_norm ((x : ℂ) + y * I - c + I * γ)
    rw [im2] at this; linarith [le_abs_self (y + γ)]
  have hA : 0 < 1 / (-y) + 1 / (γ + y) := by
    have : 0 < -y := by linarith
    have : 0 < γ + y := by linarith
    positivity
  refine ⟨max (8 * γ) ((1 / (-y) + 1 / (γ + y)) * (1 + (2 * |c| + 1) ^ 2)), ?_, fun x => ?_⟩
  · have c1 : Continuous fun x : ℝ => (x : ℂ) + y * I - c := by fun_prop
    have c2 : Continuous fun x : ℝ => (x : ℂ) + y * I - c + I * γ := by fun_prop
    show Continuous fun x : ℝ => 1 / ((x : ℂ) + y * I - c) - 1 / ((x : ℂ) + y * I - c + I * γ)
    exact ((continuous_const (y := (1 : ℂ))).div c1 nz1).sub
      ((continuous_const (y := (1 : ℂ))).div c2 nz2)
  · rcases le_or_gt (2 * |c| + 1) |x| with h | h
    · have t := Tg_far hγ.le c (ξ := (x : ℂ) + y * I) (by rw [line_re]; exact h)
      rw [line_re] at t
      have hx1 : 1 ≤ |x| := by linarith [abs_nonneg c]
      have hx2 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
      refine t.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := le_max_left (8 * γ) ((1 / (-y) + 1 / (γ + y)) * (1 + (2 * |c| + 1) ^ 2))
      nlinarith
    · unfold Tg
      have t := norm_sub_le (1 / ((x : ℂ) + y * I - c)) (1 / ((x : ℂ) + y * I - c + I * γ))
      have t1 : ‖1 / ((x : ℂ) + y * I - c)‖ ≤ 1 / (-y) := by
        rw [norm_div, norm_one]
        exact one_div_le_one_div_of_le (by linarith) (lb1 x)
      have t2 : ‖1 / ((x : ℂ) + y * I - c + I * γ)‖ ≤ 1 / (γ + y) := by
        rw [norm_div, norm_one]
        exact one_div_le_one_div_of_le (by linarith) (lb2 x)
      have hx2 : x ^ 2 ≤ (2 * |c| + 1) ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) h.le 2
      have := le_max_right (8 * γ) ((1 / (-y) + 1 / (γ + y)) * (1 + (2 * |c| + 1) ^ 2))
      rw [le_div_iff₀ (by positivity)]
      calc ‖1 / ((x : ℂ) + y * I - c) - 1 / ((x : ℂ) + y * I - c + I * γ)‖ * (1 + x ^ 2)
          ≤ (1 / (-y) + 1 / (γ + y)) * (1 + x ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (1 / (-y) + 1 / (γ + y)) * (1 + (2 * |c| + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hA.le
        _ ≤ _ := this

/-- The explicit inverse transform of a pole term. -/
theorem invT_Tg {γ : ℝ} (c : ℝ) {y : ℝ} (hy : -γ < y) (hy0 : y < 0) (η : ℝ) :
    invT (Tg γ c) y η = Fg γ c η := by
  obtain ⟨C, hC⟩ := Tg_lineBdd c hy hy0
  exact (line_inversion (Fg_continuous γ c) (Fg_integrable c hy hy0)
    (fun x => Fg_transform c hy hy0 x) hC η).symm

/-- Partial fractions with the three regularised pole terms. -/
theorem split_algebra {ξ c q q0 q1 q2 g : ℂ} (hc : c ≠ 0) (h0 : ξ ≠ 0) (h1 : ξ - c ≠ 0)
    (h2 : ξ + c ≠ 0) (g0 : ξ + I * g ≠ 0) (g1 : ξ - c + I ≠ 0) (g2 : ξ + c + I ≠ 0) :
    q / (ξ * (ξ ^ 2 - c ^ 2))
      = (-(1 / c ^ 2) * ((q - q0 * (I * g / (ξ + I * g))) / ξ)
          + 1 / (2 * c ^ 2) * ((q - q1 * (I / (ξ - c + I))) / (ξ - c)
            + (q - q2 * (I / (ξ + c + I))) / (ξ + c)))
        + ((-(1 / c ^ 2) * q0) * (1 / ξ - 1 / (ξ + I * g))
          + ((1 / (2 * c ^ 2) * q1) * (1 / (ξ - c) - 1 / (ξ - c + I))
            + (1 / (2 * c ^ 2) * q2) * (1 / (ξ + c) - 1 / (ξ + c + I)))) := by
  have h3 : ξ ^ 2 - c ^ 2 ≠ 0 := by
    have : ξ ^ 2 - c ^ 2 = (ξ - c) * (ξ + c) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  have a0 : (q - q0 * (I * g / (ξ + I * g))) / ξ + q0 * (1 / ξ - 1 / (ξ + I * g)) = q / ξ := by
    field_simp; ring
  have a1 : (q - q1 * (I / (ξ - c + I))) / (ξ - c) + q1 * (1 / (ξ - c) - 1 / (ξ - c + I))
      = q / (ξ - c) := by
    field_simp; ring
  have a2 : (q - q2 * (I / (ξ + c + I))) / (ξ + c) + q2 * (1 / (ξ + c) - 1 / (ξ + c + I))
      = q / (ξ + c) := by
    field_simp; ring
  have a3 : q / (ξ * (ξ ^ 2 - c ^ 2))
      = -(1 / c ^ 2) * (q / ξ) + 1 / (2 * c ^ 2) * (q / (ξ - c) + q / (ξ + c)) := by
    field_simp; ring
  rw [a3, ← a0, ← a1, ← a2]
  ring

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ}

/-- Numerator of the transform of the velocity: `-iξ Φ = Qf / (ξ (ξ² - ξ₁²))`. -/
noncomputable def Qf (k b kp ξ₁ : ℝ) (Lp : ℂ → ℂ) (ξ : ℂ) : ℂ := I * kp * Up Lp ξ / H4 k b ξ₁ ξ

/-- Regulariser of a pole term: equal to `1` at the pole `p`, decaying, analytic above
`Im ξ = -γ`. -/
noncomputable def chiF (γ p : ℝ) (ξ : ℂ) : ℂ := I * γ / (ξ - p + I * γ)

theorem chiF_self {γ : ℝ} (hγ : γ ≠ 0) (p : ℝ) : chiF γ p p = 1 := by
  unfold chiF
  have : (I * (γ : ℂ)) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hγ)
  rw [sub_self, zero_add, div_self this]

/-- The numerator minus its regularised value at the pole, divided by the distance. -/
noncomputable def DpF (k b kp ξ₁ : ℝ) (Lp : ℂ → ℂ) (γ p : ℝ) : ℂ → ℂ :=
  dslope (fun z => Qf k b kp ξ₁ Lp z - Qf k b kp ξ₁ Lp p * chiF γ p z) p

theorem DpF_of_ne {γ : ℝ} (hγ : γ ≠ 0) (p : ℝ) {ξ : ℂ} (h : ξ ≠ p) :
    DpF k b kp ξ₁ Lp γ p ξ
      = (Qf k b kp ξ₁ Lp ξ - Qf k b kp ξ₁ Lp p * chiF γ p ξ) / (ξ - p) := by
  unfold DpF
  rw [dslope_of_ne _ h]
  simp only [slope_def_field, chiF_self hγ, mul_one, sub_self, sub_zero]

/-- The remainder of the velocity transform after the three pole terms are removed. -/
noncomputable def RemF (k b kp ξ₁ : ℝ) (Lp : ℂ → ℂ) (γ : ℝ) (ξ : ℂ) : ℂ :=
  -(1 / (ξ₁ : ℂ) ^ 2) * DpF k b kp ξ₁ Lp γ 0 ξ
    + 1 / (2 * (ξ₁ : ℂ) ^ 2) * (DpF k b kp ξ₁ Lp 1 ξ₁ ξ + DpF k b kp ξ₁ Lp 1 (-ξ₁) ξ)

/-- The three pole terms. -/
noncomputable def PoleF (k b kp ξ₁ : ℝ) (Lp : ℂ → ℂ) (γ : ℝ) (ξ : ℂ) : ℂ :=
  (-(1 / (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)) * Tg γ ((0 : ℝ) : ℂ) ξ
    + ((1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp (ξ₁ : ℂ)) * Tg 1 (ξ₁ : ℂ) ξ
      + (1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ)) * Tg 1 ((-ξ₁ : ℝ) : ℂ) ξ)

theorem chiF_differentiableAt {γ p : ℝ} {ξ : ℂ} (h : -γ < ξ.im) :
    DifferentiableAt ℂ (chiF γ p) ξ := by
  have hne : ξ - p + I * γ ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have hd : DifferentiableAt ℂ (fun ξ : ℂ => ξ - p + I * γ) ξ := by fun_prop
  show DifferentiableAt ℂ (fun ξ : ℂ => I * γ / (ξ - p + I * γ)) ξ
  exact DifferentiableAt.fun_div (differentiableAt_const (I * (γ : ℂ))) hd hne

variable (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

theorem WHData.Qf_differentiableAt {ξ : ℂ} (h1 : -σ < ξ.im) (h2 : ξ.im < σ) :
    DifferentiableAt ℂ (Qf k b kp ξ₁ Lp) ξ := by
  have hH := (W.fac ξ (abs_lt.mpr ⟨h1, h2⟩)).1
  show DifferentiableAt ℂ (fun ξ : ℂ => I * kp * Up Lp ξ / H4 k b ξ₁ ξ) ξ
  exact DifferentiableAt.fun_div
    (DifferentiableAt.fun_mul (differentiableAt_const (I * (kp : ℂ))) (W.Up_differentiableAt h1))
    (W.kd.H4_differentiable ξ) hH

theorem WHData.DpF_differentiableAt {γ : ℝ} (p : ℝ) (hγ : 0 < γ) {ξ : ℂ}
    (h1 : -(min σ γ) < ξ.im) (h2 : ξ.im < σ) :
    DifferentiableAt ℂ (DpF k b kp ξ₁ Lp γ p) ξ := by
  have hσ := W.hσ
  have hm : 0 < min σ γ := lt_min hσ hγ
  set S : Set ℂ := {ξ : ℂ | -(min σ γ) < ξ.im ∧ ξ.im < σ} with hS
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have hp : (p : ℂ) ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [ofReal_im]; linarith
    · rw [ofReal_im]; exact hσ
  have hf : DifferentiableOn ℂ
      (fun z => Qf k b kp ξ₁ Lp z - Qf k b kp ξ₁ Lp p * chiF γ p z) S := by
    intro z hz
    have a1 : -σ < z.im := by linarith [min_le_left σ γ, hz.1]
    have a2 : -γ < z.im := by linarith [min_le_right σ γ, hz.1]
    exact (DifferentiableAt.fun_sub (W.Qf_differentiableAt a1 hz.2)
      (DifferentiableAt.fun_mul (differentiableAt_const _)
        (chiF_differentiableAt a2))).differentiableWithinAt
  have := (Complex.differentiableOn_dslope (hSo.mem_nhds hp)).mpr hf
  exact this.differentiableAt (hSo.mem_nhds ⟨h1, h2⟩)

theorem WHData.RemF_differentiableAt {γ : ℝ} (hγ : 0 < γ) {ξ : ℂ}
    (h1 : -(min σ γ) < ξ.im) (h2 : ξ.im < σ) :
    DifferentiableAt ℂ (RemF k b kp ξ₁ Lp γ) ξ := by
  have hσ1 : min σ 1 = σ := min_eq_left (by linarith [W.hσh])
  have h1' : -(min σ 1) < ξ.im := by rw [hσ1]; linarith [min_le_left σ γ]
  show DifferentiableAt ℂ (fun ξ : ℂ => -(1 / (ξ₁ : ℂ) ^ 2) * DpF k b kp ξ₁ Lp γ 0 ξ
    + 1 / (2 * (ξ₁ : ℂ) ^ 2) * (DpF k b kp ξ₁ Lp 1 ξ₁ ξ + DpF k b kp ξ₁ Lp 1 (-ξ₁) ξ)) ξ
  exact DifferentiableAt.fun_add
    (DifferentiableAt.fun_mul (differentiableAt_const _) (W.DpF_differentiableAt 0 hγ h1 h2))
    (DifferentiableAt.fun_mul (differentiableAt_const _)
      (DifferentiableAt.fun_add (W.DpF_differentiableAt ξ₁ one_pos h1' h2)
        (W.DpF_differentiableAt (-ξ₁) one_pos h1' h2)))

set_option maxHeartbeats 1000000 in
/-- The velocity transform is the remainder plus the pole terms. -/
theorem WHData.split_eq {γ : ℝ} (hγ : 0 < γ) {ξ : ℂ} (h1 : -(min σ γ) < ξ.im) (h2 : ξ.im < σ)
    (n0 : ξ ≠ 0) (n1 : ξ ≠ ξ₁) (n2 : ξ ≠ -(ξ₁ : ℂ)) :
    -(I * ξ) * Phi k b kp Lp ξ = RemF k b kp ξ₁ Lp γ ξ + PoleF k b kp ξ₁ Lp γ ξ := by
  have hσ := W.hσ
  have hσh := W.hσh
  have hξ₁ := W.kd.hξ
  have a1 : -σ < ξ.im := by linarith [min_le_left σ γ]
  have a2 : -γ < ξ.im := by linarith [min_le_right σ γ]
  have hH := (W.fac ξ (abs_lt.mpr ⟨a1, h2⟩)).1
  have hc : (ξ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hξ₁.ne'
  have m1 : ξ - ξ₁ ≠ 0 := sub_ne_zero.mpr n1
  have m2 : ξ + ξ₁ ≠ 0 := by intro h; apply n2; linear_combination h
  have g0 : ξ + I * γ ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have g1 : ξ - ξ₁ + I ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have g2 : ξ + ξ₁ + I ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have h3 : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 ≠ 0 := by
    have : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 = (ξ - ξ₁) * (ξ + ξ₁) := by ring
    rw [this]; exact mul_ne_zero m1 m2
  have e0 : -(I * ξ) * Phi k b kp Lp ξ
      = Qf k b kp ξ₁ Lp ξ / (ξ * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) := by
    unfold Phi Qf
    rw [W.kd.hC_factor]
    field_simp
  have d0 := DpF_of_ne (k := k) (b := b) (kp := kp) (ξ₁ := ξ₁) (Lp := Lp) hγ.ne' 0 (ξ := ξ)
    (by simpa using n0)
  have d1 := DpF_of_ne (k := k) (b := b) (kp := kp) (ξ₁ := ξ₁) (Lp := Lp) one_ne_zero ξ₁ n1
  have d2 := DpF_of_ne (k := k) (b := b) (kp := kp) (ξ₁ := ξ₁) (Lp := Lp) one_ne_zero (-ξ₁)
    (ξ := ξ) (by simpa using n2)
  rw [e0, split_algebra (q0 := Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)) (q1 := Qf k b kp ξ₁ Lp (ξ₁ : ℂ))
    (q2 := Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ)) (g := γ) hc n0 m1 m2 g0 g1 g2]
  unfold RemF PoleF
  rw [d0, d1, d2]
  unfold chiF Tg
  push_cast
  simp only [sub_zero, mul_one, sub_neg_eq_add]

set_option maxHeartbeats 1600000 in
/-- **Exact split of the velocity profile.**  For any regulariser width `γ > σ/4`, the
derivative of the constructed profile is the inverse transform of the remainder `RemF` along
the real axis, plus the three explicit pole terms. -/
theorem WHData.velocity_split {γ : ℝ} (hγσ : σ / 4 < γ) :
    ∃ K : ℝ, LineBdd (RemF k b kp ξ₁ Lp γ) 0 K ∧
      ∀ η : ℝ, U1cF k b kp σ Lp η = invT (RemF k b kp ξ₁ Lp γ) 0 η
        + ((-(1 / (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)) * Fg γ 0 η
          + ((1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp (ξ₁ : ℂ)) * Fg 1 ξ₁ η
            + (1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ)) * Fg 1 (-ξ₁) η)) := by
  have hσ := W.hσ
  have hσh := W.hσh
  have hξ₁ := W.kd.hξ
  have hk := W.kd.hk
  have hb := W.kd.hb
  have hkp := W.kd.hkp
  have hγ : 0 < γ := by linarith
  have hτ : σ / 4 < min σ γ := lt_min (by linarith) hγσ
  obtain ⟨a0, ha0⟩ : ∃ a : ℂ, a = -(1 / (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ a : ℂ, a = 1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp (ξ₁ : ℂ) := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ a : ℂ, a = 1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have hPole : ∀ ξ : ℂ, PoleF k b kp ξ₁ Lp γ ξ
      = a0 * Tg γ ((0 : ℝ) : ℂ) ξ + (b1 * Tg 1 (ξ₁ : ℂ) ξ + b2 * Tg 1 ((-ξ₁ : ℝ) : ℂ) ξ) := by
    intro ξ; rw [ha0, hb1, hb2]; rfl
  rw [← ha0, ← hb1, ← hb2]
  have hRd : ∀ ξ : ℂ, |ξ.im| ≤ σ / 4 → DifferentiableAt ℂ (RemF k b kp ξ₁ Lp γ) ξ := fun ξ h =>
    W.RemF_differentiableAt hγ (by linarith [(abs_le.mp h).1]) (by linarith [(abs_le.mp h).2])
  -- far field
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = max (1 + 16 * k / b) (2 * |ξ₁| + 1) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]; exact le_trans (by linarith [abs_nonneg ξ₁]) (le_max_right _ _)
  obtain ⟨Kφ, hKφ⟩ : ∃ K : ℝ, K = 2 * kp * (Real.exp B * Real.exp B) / b := ⟨_, rfl⟩
  have hKφ0 : 0 ≤ Kφ := by rw [hKφ]; positivity
  obtain ⟨Kf, hKf⟩ : ∃ K : ℝ, K = 2 * Kφ + (‖a0‖ * (4 * γ) + (‖b1‖ * 4 + ‖b2‖ * 4)) := ⟨_, rfl⟩
  have hKf0 : 0 ≤ Kf := by rw [hKf]; positivity
  have hfar : ∀ ξ : ℂ, |ξ.im| ≤ σ / 4 → X ≤ |ξ.re| →
      ‖RemF k b kp ξ₁ Lp γ ξ / (ξ + I)‖ ≤ Kf / |ξ.re| ^ 3 := by
    intro ξ him hre
    have hre1 : 1 + 16 * k / b ≤ |ξ.re| := by rw [hX] at hre; exact (le_max_left _ _).trans hre
    have hre2 : 2 * |ξ₁| + 1 ≤ |ξ.re| := by rw [hX] at hre; exact (le_max_right _ _).trans hre
    have hR1 : 1 ≤ |ξ.re| := by linarith [abs_nonneg ξ₁]
    have hlt : ξ₁ < |ξ.re| := by rw [abs_of_pos hξ₁] at hre2; linarith
    have n0 : ξ ≠ 0 := fun h => by rw [h] at hlt; simp at hlt; linarith
    have n1 : ξ ≠ ξ₁ := fun h => by
      rw [h, ofReal_re, abs_of_pos hξ₁] at hlt; exact lt_irrefl _ hlt
    have n2 : ξ ≠ -(ξ₁ : ℂ) := fun h => by
      rw [h, neg_re, ofReal_re, abs_neg, abs_of_pos hξ₁] at hlt; exact lt_irrefl _ hlt
    have him' := abs_le.mp him
    have sp := W.split_eq hγ (ξ := ξ) (by linarith) (by linarith) n0 n1 n2
    have eR : RemF k b kp ξ₁ Lp γ ξ = -(I * ξ) * Phi k b kp Lp ξ - PoleF k b kp ξ₁ Lp γ ξ := by
      rw [sp]; ring
    have t1 := W.Phi_far (ξ := ξ) (by linarith) hre1
    rw [← hKφ] at t1
    have hnξ : ‖ξ‖ ≤ 2 * |ξ.re| := by
      have := Complex.norm_le_abs_re_add_abs_im ξ
      linarith
    have e2 : ξ.re ^ 2 = |ξ.re| ^ 2 := (sq_abs _).symm
    have hRp : 0 < |ξ.re| := by linarith
    have u1 : ‖-(I * ξ) * Phi k b kp Lp ξ‖ ≤ 2 * Kφ / |ξ.re| ^ 2 := by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
      have := mul_le_mul hnξ t1 (norm_nonneg _) (by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp
    have v0 := Tg_far hγ.le 0 (ξ := ξ) (by simpa using hR1)
    have v1 := Tg_far (γ := 1) zero_le_one ξ₁ (ξ := ξ) hre2
    have v2 := Tg_far (γ := 1) zero_le_one (-ξ₁) (ξ := ξ) (by rw [abs_neg]; exact hre2)
    rw [e2] at v0 v1 v2
    have u2 : ‖PoleF k b kp ξ₁ Lp γ ξ‖
        ≤ (‖a0‖ * (4 * γ) + (‖b1‖ * 4 + ‖b2‖ * 4)) / |ξ.re| ^ 2 := by
      rw [hPole]
      have w0 : ‖a0 * Tg γ ((0 : ℝ) : ℂ) ξ‖ ≤ ‖a0‖ * (4 * γ / |ξ.re| ^ 2) := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left v0 (norm_nonneg _)
      have w1 : ‖b1 * Tg 1 (ξ₁ : ℂ) ξ‖ ≤ ‖b1‖ * (4 * 1 / |ξ.re| ^ 2) := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left v1 (norm_nonneg _)
      have w2 : ‖b2 * Tg 1 ((-ξ₁ : ℝ) : ℂ) ξ‖ ≤ ‖b2‖ * (4 * 1 / |ξ.re| ^ 2) := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left v2 (norm_nonneg _)
      have s1 := norm_add_le (a0 * Tg γ ((0 : ℝ) : ℂ) ξ)
        (b1 * Tg 1 (ξ₁ : ℂ) ξ + b2 * Tg 1 ((-ξ₁ : ℝ) : ℂ) ξ)
      have s2 := norm_add_le (b1 * Tg 1 (ξ₁ : ℂ) ξ) (b2 * Tg 1 ((-ξ₁ : ℝ) : ℂ) ξ)
      have e : (‖a0‖ * (4 * γ) + (‖b1‖ * 4 + ‖b2‖ * 4)) / |ξ.re| ^ 2
          = ‖a0‖ * (4 * γ / |ξ.re| ^ 2) + (‖b1‖ * (4 * 1 / |ξ.re| ^ 2)
            + ‖b2‖ * (4 * 1 / |ξ.re| ^ 2)) := by ring
      rw [e]; linarith
    have u3 : ‖RemF k b kp ξ₁ Lp γ ξ‖ ≤ Kf / |ξ.re| ^ 2 := by
      rw [eR, hKf, add_div]
      exact (norm_sub_le _ _).trans (add_le_add u1 u2)
    have hden : |ξ.re| ≤ ‖ξ + I‖ := abs_re_le_norm_add_I ξ
    rw [norm_div]
    have := div_le_div₀ (div_nonneg hKf0 (by positivity)) u3 hRp hden
    refine this.trans (le_of_eq ?_)
    rw [div_div, ← pow_succ]
  obtain ⟨K', hK'⟩ := strip_bound_of_far (Ψ := fun ξ => RemF k b kp ξ₁ Lp γ ξ / (ξ + I))
    (τ := σ / 4) (by linarith) (by linarith) hX1
    (fun ξ h => (DifferentiableAt.fun_div (hRd ξ h) (by fun_prop)
      (W.add_I_ne_zero (by linarith [(abs_le.mp h).1]))).continuousAt) hfar
  have hbd : ∀ ξ : ℂ, |ξ.im| ≤ σ / 4 → ‖RemF k b kp ξ₁ Lp γ ξ‖ ≤ K' / (1 + ξ.re ^ 2) := by
    intro ξ h
    have hI : ξ + I ≠ 0 := W.add_I_ne_zero (by linarith [(abs_le.mp h).1])
    have e : ‖RemF k b kp ξ₁ Lp γ ξ‖ = ‖RemF k b kp ξ₁ Lp γ ξ / (ξ + I)‖ * ‖ξ + I‖ := by
      rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hI)]
    have hn : ‖ξ + I‖ ≤ 1 + ‖ξ‖ := by
      have := norm_add_le ξ I
      rw [Complex.norm_I] at this; linarith
    rw [e]
    exact (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans (hK' ξ h)
  have hl : ∀ y : ℝ, |y| ≤ σ / 4 → LineBdd (RemF k b kp ξ₁ Lp γ) y K' := by
    intro y hy
    refine ⟨line_continuous fun ξ hξ => hRd ξ (by rw [hξ]; exact hy), fun x => ?_⟩
    have := hbd ((x : ℂ) + (y : ℂ) * I) (by rw [line_im]; exact hy)
    rwa [line_re] at this
  have hm : |(-(σ / 4))| ≤ σ / 4 := by rw [abs_neg, abs_of_pos (by linarith)]
  have h00 : |(0 : ℝ)| ≤ σ / 4 := by rw [abs_zero]; linarith
  have hK0 : 0 ≤ K' := (hl _ h00).nonneg
  have hshift : ∀ η : ℝ, invT (RemF k b kp ξ₁ Lp γ) (-(σ / 4)) η
      = invT (RemF k b kp ξ₁ Lp γ) 0 η := by
    intro η
    rw [invT_eq_lineInt, invT_eq_lineInt]
    refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
    refine lineInt_eq (K := K' * Real.exp (σ / 4 * |η|)) (by linarith) (fun ξ h1 h2 => ?_)
      (fun ξ h1 h2 => ?_)
    · exact (hRd ξ (abs_le.mpr ⟨h1, by linarith⟩)).mul (by fun_prop)
    · have hξ : |ξ.im| ≤ σ / 4 := abs_le.mpr ⟨h1, by linarith⟩
      rw [norm_mul, norm_cexp_neg_I_mul, mul_div_right_comm]
      have he : Real.exp (ξ.im * η) ≤ Real.exp (σ / 4 * |η|) := by
        apply Real.exp_le_exp.mpr
        calc ξ.im * η ≤ |ξ.im * η| := le_abs_self _
          _ = |ξ.im| * |η| := abs_mul _ _
          _ ≤ σ / 4 * |η| := mul_le_mul_of_nonneg_right hξ (abs_nonneg _)
      exact mul_le_mul (hbd ξ hξ) he (Real.exp_nonneg _) (by positivity)
  -- the pole terms on the line
  have hy1 : -γ < -(σ / 4) := by linarith
  have hy2 : (-1 : ℝ) < -(σ / 4) := by linarith
  have hy0 : -(σ / 4) < 0 := by linarith
  obtain ⟨C0, hC0⟩ := Tg_lineBdd (γ := γ) 0 hy1 hy0
  obtain ⟨C1, hC1⟩ := Tg_lineBdd (γ := 1) ξ₁ hy2 hy0
  obtain ⟨C2, hC2⟩ := Tg_lineBdd (γ := 1) (-ξ₁) hy2 hy0
  have hP12 := (hC1.const_mul b1).add (hC2.const_mul b2)
  have hP := (hC0.const_mul a0).add hP12
  have hline : ∀ x : ℝ, -(I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))
        * Phi k b kp Lp ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = RemF k b kp ξ₁ Lp γ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
        + (a0 * Tg γ ((0 : ℝ) : ℂ) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
          + (b1 * Tg 1 (ξ₁ : ℂ) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
            + b2 * Tg 1 ((-ξ₁ : ℝ) : ℂ) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I))) := by
    intro x
    have him : ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I).im = -(σ / 4) := line_im x _
    have hne : ∀ c : ℝ, (x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I ≠ c := by
      intro c h
      rw [h, ofReal_im] at him
      linarith
    rw [← hPole]
    exact W.split_eq hγ (by rw [him]; linarith) (by rw [him]; linarith)
      (by simpa using hne 0) (hne ξ₁) (by simpa using hne (-ξ₁))
  refine ⟨K', hl 0 h00, fun η => ?_⟩
  have e1 : U1cF k b kp σ Lp η
      = invT (fun ξ => RemF k b kp ξ₁ Lp γ ξ + (a0 * Tg γ ((0 : ℝ) : ℂ) ξ
        + (b1 * Tg 1 (ξ₁ : ℂ) ξ + b2 * Tg 1 ((-ξ₁ : ℝ) : ℂ) ξ))) (-(σ / 4)) η :=
    invT_congr hline η
  rw [e1, invT_add (hl _ hm) hP, hshift η, invT_add (hC0.const_mul a0) hP12,
    invT_add (hC1.const_mul b1) (hC2.const_mul b2), invT_const_mul, invT_const_mul,
    invT_const_mul, invT_Tg 0 hy1 hy0, invT_Tg ξ₁ hy2 hy0, invT_Tg (-ξ₁) hy2 hy0]

/-- **Bound on the velocity profile by real-axis quantities.** -/
theorem WHData.velocity_bound {γ : ℝ} (hγσ : σ / 4 < γ) (η : ℝ) :
    ‖U1cF k b kp σ Lp η‖ ≤ 1 / (2 * Real.pi) * (∫ x : ℝ, ‖RemF k b kp ξ₁ Lp γ (x : ℂ)‖)
      + (‖Qf k b kp ξ₁ Lp 0‖ / ξ₁ ^ 2
        + (‖Qf k b kp ξ₁ Lp (ξ₁ : ℂ)‖ + ‖Qf k b kp ξ₁ Lp (-(ξ₁ : ℂ))‖) / (2 * ξ₁ ^ 2)) := by
  have hξ₁ := W.kd.hξ
  have hγ : 0 ≤ γ := by linarith [W.hσ]
  obtain ⟨K, hK, hsplit⟩ := W.velocity_split hγσ
  rw [hsplit η]
  have hx : ∀ x : ℝ, (x : ℂ) + ((0 : ℝ) : ℂ) * I = x := fun x => by simp
  have i0 : ‖invT (RemF k b kp ξ₁ Lp γ) 0 η‖
      ≤ 1 / (2 * Real.pi) * ∫ x : ℝ, ‖RemF k b kp ξ₁ Lp γ (x : ℂ)‖ := by
    unfold invT
    rw [norm_mul, norm_inv_two_pi]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [norm_mul, norm_cexp_neg_I_mul, hx]
    simp
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  have na : ‖-(1 / (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)‖
      = ‖Qf k b kp ξ₁ Lp 0‖ / ξ₁ ^ 2 := by
    rw [norm_mul, norm_neg, norm_div, norm_one, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hξ₁.le, ofReal_zero]
    ring
  have nb : ∀ q : ℂ, ‖1 / (2 * (ξ₁ : ℂ) ^ 2) * q‖ = ‖q‖ / (2 * ξ₁ ^ 2) := by
    intro q
    rw [norm_mul, norm_div, norm_one, norm_mul, n2, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hξ₁.le]
    ring
  have f0 := Fg_norm_le hγ 0 η
  have f1 := Fg_norm_le (γ := 1) zero_le_one ξ₁ η
  have f2 := Fg_norm_le (γ := 1) zero_le_one (-ξ₁) η
  have t0 : ‖(-(1 / (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)) * Fg γ 0 η‖
      ≤ ‖Qf k b kp ξ₁ Lp 0‖ / ξ₁ ^ 2 := by
    rw [norm_mul, na]
    exact mul_le_of_le_one_right (by positivity) f0
  have t1 : ‖(1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp (ξ₁ : ℂ)) * Fg 1 ξ₁ η‖
      ≤ ‖Qf k b kp ξ₁ Lp (ξ₁ : ℂ)‖ / (2 * ξ₁ ^ 2) := by
    rw [norm_mul, nb]
    exact mul_le_of_le_one_right (by positivity) f1
  have t2 : ‖(1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ)) * Fg 1 (-ξ₁) η‖
      ≤ ‖Qf k b kp ξ₁ Lp (-(ξ₁ : ℂ))‖ / (2 * ξ₁ ^ 2) := by
    rw [norm_mul, nb, ofReal_neg]
    exact mul_le_of_le_one_right (by positivity) f2
  have s1 := norm_add_le (invT (RemF k b kp ξ₁ Lp γ) 0 η)
    ((-(1 / (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)) * Fg γ 0 η
      + ((1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp (ξ₁ : ℂ)) * Fg 1 ξ₁ η
        + (1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ)) * Fg 1 (-ξ₁) η))
  have s2 := norm_add_le ((-(1 / (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)) * Fg γ 0 η)
    ((1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp (ξ₁ : ℂ)) * Fg 1 ξ₁ η
        + (1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ)) * Fg 1 (-ξ₁) η)
  have s3 := norm_add_le ((1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp (ξ₁ : ℂ)) * Fg 1 ξ₁ η)
    ((1 / (2 * (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ)) * Fg 1 (-ξ₁) η)
  rw [add_div]
  linarith

end

end LatticeFracture

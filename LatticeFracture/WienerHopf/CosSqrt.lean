/-
# The entire function `cos √z` and its derivatives

`cq0 z = ∑ (-z)^m / (2m)!` is entire and `cq0 (ξ²) = cos ξ`.  Its derivatives satisfy

  `4 z f⁽ⁿ⁺²⁾ + (4n + 2) f⁽ⁿ⁺¹⁾ + f⁽ⁿ⁾ = 0`.

The real functions `cq n s = Re f⁽ⁿ⁾(s)` therefore satisfy a Sonin-type estimate:
`|cq n s| ≤ |cq n 0|` for `s ≥ 0`, and `|cq n 0| ≤ |cq n s| ≤ |cq n 0| exp(|s|/(4n+2))` for
`s ≤ 0`, with `cq n 0 = (-1)ⁿ n!/(2n)!`.  These are the derivative bounds used for the
explicit estimates of the Wiener–Hopf kernel on the real axis.
-/
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace LatticeFracture

open Complex Set Filter Topology Nat

/-- `cos √z` as an entire function. -/
noncomputable def cq0 (z : ℂ) : ℂ := ∑' m : ℕ, (-z) ^ m / ((2 * m)! : ℂ)

theorem cq0_term_norm (z : ℂ) (m : ℕ) :
    ‖(-z) ^ m / ((2 * m)! : ℂ)‖ ≤ ‖z‖ ^ m / (m ! : ℝ) := by
  rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
  have h1 : (m ! : ℝ) ≤ ((2 * m)! : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h2 : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  exact div_le_div_of_nonneg_left (by positivity) h2 h1

theorem cq0_differentiable : Differentiable ℂ cq0 := by
  intro z
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ‖z‖ + 1 := ⟨_, rfl⟩
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' m : ℕ, (-w) ^ m / ((2 * m)! : ℂ))
      (Metric.ball 0 R) := by
    refine differentiableOn_tsum_of_summable_norm (u := fun m => R ^ m / (m ! : ℝ))
      (Real.summable_pow_div_factorial R) (fun m => ?_) Metric.isOpen_ball (fun m w hw => ?_)
    · fun_prop
    · refine (cq0_term_norm w m).trans ?_
      have hw' : ‖w‖ ≤ R := by
        have := mem_ball_zero_iff.mp hw
        exact this.le
      have h2 : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw' m) h2.le
  have hz : z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, hR]; linarith
  exact (hd z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)

theorem cq0_sq (ξ : ℂ) : cq0 (ξ ^ 2) = Complex.cos ξ := by
  have h := (Complex.hasSum_cos ξ).tsum_eq
  rw [← h]
  unfold cq0
  refine tsum_congr fun m => ?_
  rw [neg_pow, pow_mul]

/-- The derivatives of `cos √z`. -/
noncomputable def cqD (n : ℕ) : ℂ → ℂ := iteratedDeriv n cq0

theorem cqD_differentiable (n : ℕ) : Differentiable ℂ (cqD n) :=
  (cq0_differentiable.contDiff (n := ⊤)).differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _)

theorem cqD_hasDerivAt (n : ℕ) (z : ℂ) : HasDerivAt (cqD n) (cqD (n + 1) z) z := by
  have h := (cqD_differentiable n z).hasDerivAt
  have e : cqD (n + 1) = deriv (cqD n) := by
    unfold cqD; rw [iteratedDeriv_succ]
  rw [e]; exact h

theorem cqD_zero : cqD 0 = cq0 := by unfold cqD; exact iteratedDeriv_zero

attribute [irreducible] cqD

theorem cqD_ode_zero (z : ℂ) : 4 * z * cqD 2 z + 2 * cqD 1 z + cqD 0 z = 0 := by
  obtain ⟨ξ, rfl⟩ : ∃ ξ : ℂ, ξ ^ 2 = z := ⟨z ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow z 2⟩
  have hsq : ∀ w : ℂ, HasDerivAt (fun w : ℂ => w ^ 2) (2 * w) w := fun w => by
    simpa using hasDerivAt_pow 2 w
  -- first derivative
  have h1 : ∀ w : ℂ, cqD 1 (w ^ 2) * (2 * w) = -Complex.sin w := by
    intro w
    have ha : HasDerivAt (fun w : ℂ => cqD 0 (w ^ 2)) (cqD 1 (w ^ 2) * (2 * w)) w :=
      HasDerivAt.comp (h₂ := cqD 0) (h := fun w : ℂ => w ^ 2) w (cqD_hasDerivAt 0 (w ^ 2)) (hsq w)
    have hb : HasDerivAt (fun w : ℂ => cqD 0 (w ^ 2)) (-Complex.sin w) w := by
      have e : (fun w : ℂ => cqD 0 (w ^ 2)) = Complex.cos := by
        funext w; rw [cqD_zero, cq0_sq]
      rw [e]; exact Complex.hasDerivAt_cos w
    exact ha.unique hb
  have ha : HasDerivAt (fun w : ℂ => cqD 1 (w ^ 2) * (2 * w))
      (cqD 2 (ξ ^ 2) * (2 * ξ) * (2 * ξ) + cqD 1 (ξ ^ 2) * 2) ξ := by
    have h3 : HasDerivAt (fun w : ℂ => cqD 1 (w ^ 2)) (cqD 2 (ξ ^ 2) * (2 * ξ)) ξ :=
      HasDerivAt.comp (h₂ := cqD 1) (h := fun w : ℂ => w ^ 2) ξ (cqD_hasDerivAt 1 (ξ ^ 2)) (hsq ξ)
    have h4 : HasDerivAt (fun w : ℂ => 2 * w) 2 ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (2 : ℂ)
    exact h3.mul h4
  have hb : HasDerivAt (fun w : ℂ => cqD 1 (w ^ 2) * (2 * w)) (-Complex.cos ξ) ξ := by
    have e : (fun w : ℂ => cqD 1 (w ^ 2) * (2 * w)) = fun w => -Complex.sin w := funext h1
    rw [e]; exact (Complex.hasDerivAt_sin ξ).neg
  have h5 := ha.unique hb
  have h6 : cqD 0 (ξ ^ 2) = Complex.cos ξ := by rw [cqD_zero, cq0_sq]
  rw [h6]
  linear_combination h5

theorem cqD_ode (n : ℕ) (z : ℂ) :
    4 * z * cqD (n + 2) z + (4 * (n : ℂ) + 2) * cqD (n + 1) z + cqD n z = 0 := by
  induction n generalizing z with
  | zero => simpa using cqD_ode_zero z
  | succ n ih =>
    have ha : HasDerivAt (fun z : ℂ => 4 * z * cqD (n + 2) z + (4 * (n : ℂ) + 2) * cqD (n + 1) z
        + cqD n z)
        (4 * cqD (n + 2) z + 4 * z * cqD (n + 3) z + (4 * (n : ℂ) + 2) * cqD (n + 2) z
          + cqD (n + 1) z) z := by
      have h1 : HasDerivAt (fun z : ℂ => 4 * z) 4 z := by
        simpa using (hasDerivAt_id z).const_mul (4 : ℂ)
      have h2 := h1.mul (cqD_hasDerivAt (n + 2) z)
      have h3 := (cqD_hasDerivAt (n + 1) z).const_mul (4 * (n : ℂ) + 2)
      exact (h2.add h3).add (cqD_hasDerivAt n z)
    have hb : HasDerivAt (fun z : ℂ => 4 * z * cqD (n + 2) z + (4 * (n : ℂ) + 2) * cqD (n + 1) z
        + cqD n z) 0 z := by
      have e : (fun z : ℂ => 4 * z * cqD (n + 2) z + (4 * (n : ℂ) + 2) * cqD (n + 1) z
        + cqD n z) = fun _ => 0 := funext ih
      rw [e]; exact hasDerivAt_const z 0
    have h := ha.unique hb
    push_cast
    linear_combination h

/-! ### The real functions -/

/-- The `n`-th derivative of `s ↦ cos √s` (`cosh √(-s)` for `s < 0`), as a real function. -/
noncomputable def cq (n : ℕ) (s : ℝ) : ℝ := (cqD n (s : ℂ)).re

theorem cq_hasDerivAt (n : ℕ) (s : ℝ) : HasDerivAt (cq n) (cq (n + 1) s) s :=
  (cqD_hasDerivAt n (s : ℂ)).real_of_complex

theorem cq_continuous (n : ℕ) : Continuous (cq n) :=
  continuous_iff_continuousAt.mpr fun s => (cq_hasDerivAt n s).continuousAt

theorem cq_ode (n : ℕ) (s : ℝ) :
    4 * s * cq (n + 2) s + (4 * (n : ℝ) + 2) * cq (n + 1) s + cq n s = 0 := by
  have h := congrArg Complex.re (cqD_ode n (s : ℂ))
  have e1 : (4 * (s : ℂ) * cqD (n + 2) (s : ℂ)).re = 4 * s * cq (n + 2) s := by
    have : (4 * (s : ℂ)) = ((4 * s : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]; rfl
  have e2 : ((4 * (n : ℂ) + 2) * cqD (n + 1) (s : ℂ)).re = (4 * (n : ℝ) + 2) * cq (n + 1) s := by
    have : (4 * (n : ℂ) + 2) = ((4 * (n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]; rfl
  rw [Complex.add_re, Complex.add_re, e1, e2] at h
  simpa [cq] using h

theorem cq_zero_sq (t : ℝ) : cq 0 (t ^ 2) = Real.cos t := by
  unfold cq
  rw [cqD_zero]
  have : ((t ^ 2 : ℝ) : ℂ) = (t : ℂ) ^ 2 := by push_cast; ring
  rw [this, cq0_sq, ← Complex.ofReal_cos, Complex.ofReal_re]

theorem cq_zero_neg_sq (u : ℝ) : cq 0 (-u ^ 2) = Real.cosh u := by
  unfold cq
  rw [cqD_zero]
  have : ((-u ^ 2 : ℝ) : ℂ) = ((u : ℂ) * I) ^ 2 := by
    push_cast; rw [mul_pow, I_sq]; ring
  rw [this, cq0_sq, Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.ofReal_re]

theorem cq_zero_zero : cq 0 0 = 1 := by
  have := cq_zero_sq 0
  simpa using this

theorem cq_succ_zero (n : ℕ) : cq (n + 1) 0 = -(cq n 0) / (4 * (n : ℝ) + 2) := by
  have h := cq_ode n 0
  have hp : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
  field_simp
  linarith

theorem cq_one_zero : cq 1 0 = -(1 / 2) := by
  rw [cq_succ_zero, cq_zero_zero]; norm_num

theorem cq_two_zero : cq 2 0 = 1 / 12 := by
  rw [cq_succ_zero, cq_one_zero]; norm_num

theorem cq_three_zero : cq 3 0 = -(1 / 120) := by
  rw [cq_succ_zero, cq_two_zero]; norm_num

theorem cq_four_zero : cq 4 0 = 1 / 1680 := by
  rw [cq_succ_zero, cq_three_zero]; norm_num

theorem cq_five_zero : cq 5 0 = -(1 / 30240) := by
  rw [cq_succ_zero, cq_four_zero]; norm_num

/-- The sign of `cq n 0`. -/
theorem cq_zero_sign (n : ℕ) : 0 < (-1 : ℝ) ^ n * cq n 0 := by
  induction n with
  | zero => simp [cq_zero_zero]
  | succ n ih =>
    rw [cq_succ_zero, pow_succ]
    have hp : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
    have : (-1 : ℝ) ^ n * -1 * (-cq n 0 / (4 * (n : ℝ) + 2))
        = (-1 : ℝ) ^ n * cq n 0 / (4 * (n : ℝ) + 2) := by ring
    rw [this]; positivity

/-! ### The Sonin functional -/

/-- `W = y² + 4 s y'²` for `y = cq n`. -/
noncomputable def sonin (n : ℕ) (s : ℝ) : ℝ := cq n s ^ 2 + 4 * s * cq (n + 1) s ^ 2

theorem sonin_hasDerivAt (n : ℕ) (s : ℝ) :
    HasDerivAt (sonin n) (-(8 * (n : ℝ)) * cq (n + 1) s ^ 2) s := by
  have h1 : HasDerivAt (fun s : ℝ => cq n s ^ 2) (2 * cq n s * cq (n + 1) s) s := by
    simpa using (cq_hasDerivAt n s).fun_pow 2
  have h1' : HasDerivAt (fun s : ℝ => cq (n + 1) s ^ 2) (2 * cq (n + 1) s * cq (n + 2) s) s := by
    simpa using (cq_hasDerivAt (n + 1) s).fun_pow 2
  have h2 : HasDerivAt (fun s : ℝ => 4 * s) 4 s := by
    simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
  have h3 : HasDerivAt (fun s : ℝ => 4 * s * cq (n + 1) s ^ 2)
      (4 * cq (n + 1) s ^ 2 + 4 * s * (2 * cq (n + 1) s * cq (n + 2) s)) s := h2.mul h1'
  have h4 : HasDerivAt (fun s : ℝ => cq n s ^ 2 + 4 * s * cq (n + 1) s ^ 2)
      (2 * cq n s * cq (n + 1) s
        + (4 * cq (n + 1) s ^ 2 + 4 * s * (2 * cq (n + 1) s * cq (n + 2) s))) s := h1.add h3
  have e := cq_ode n s
  have hs : sonin n = fun s : ℝ => cq n s ^ 2 + 4 * s * cq (n + 1) s ^ 2 := rfl
  rw [hs]
  refine h4.congr_deriv ?_
  linear_combination 2 * cq (n + 1) s * e

theorem sonin_antitone (n : ℕ) : Antitone (sonin n) := by
  refine antitone_of_deriv_nonpos (fun s => (sonin_hasDerivAt n s).differentiableAt) fun s => ?_
  rw [(sonin_hasDerivAt n s).deriv]
  have : 0 ≤ 8 * (n : ℝ) * cq (n + 1) s ^ 2 := by positivity
  linarith

theorem sonin_zero (n : ℕ) : sonin n 0 = cq n 0 ^ 2 := by unfold sonin; ring

/-- **Sonin bound.**  On `s ≥ 0` every derivative of `cos √s` is bounded by its value at `0`. -/
theorem cq_abs_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : |cq n s| ≤ |cq n 0| := by
  have h := sonin_antitone n hs
  rw [sonin_zero] at h
  have h2 : cq n s ^ 2 ≤ cq n 0 ^ 2 := by
    have : 0 ≤ 4 * s * cq (n + 1) s ^ 2 := by positivity
    unfold sonin at h; linarith
  exact sq_le_sq.mp h2

/-- On `s ≤ 0` the derivatives do not vanish and keep the sign `(-1)ⁿ`. -/
theorem cq_neg_ge (n : ℕ) {s : ℝ} (hs : s ≤ 0) : cq n 0 ^ 2 ≤ cq n s ^ 2 := by
  have h := sonin_antitone n hs
  rw [sonin_zero] at h
  have : 4 * s * cq (n + 1) s ^ 2 ≤ 0 := by
    have : 0 ≤ cq (n + 1) s ^ 2 := by positivity
    nlinarith
  unfold sonin at h; linarith

theorem cq_neg_sign (n : ℕ) {s : ℝ} (hs : s ≤ 0) : 0 < (-1 : ℝ) ^ n * cq n s := by
  by_contra hcon
  push Not at hcon
  have hc : ContinuousOn (fun s => (-1 : ℝ) ^ n * cq n s) (Icc s 0) :=
    (continuous_const.mul (cq_continuous n)).continuousOn
  have h0 := cq_zero_sign n
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hs hc (show (0 : ℝ) ∈ Icc _ _ from ⟨hcon, h0.le⟩)
  have h1 := cq_neg_ge n hx.2
  have h2 : cq n x = 0 := by
    have hne : ((-1 : ℝ) ^ n) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hx0).resolve_left hne
  rw [h2] at h1
  have h3 : 0 < cq n 0 ^ 2 := by
    have : cq n 0 ≠ 0 := by
      intro h; rw [h] at h0; simp at h0
    positivity
  nlinarith

/-- Growth on the negative axis. -/
theorem cq_neg_le (n : ℕ) {s : ℝ} (hs : s ≤ 0) :
    (-1 : ℝ) ^ n * cq n s ≤ (-1 : ℝ) ^ n * cq n 0 * Real.exp (-s / (4 * (n : ℝ) + 2)) := by
  have hp : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ,
      f = fun s => (-1 : ℝ) ^ n * cq n s * Real.exp (s / (4 * (n : ℝ) + 2)) := ⟨_, rfl⟩
  have hd : ∀ x : ℝ, HasDerivAt f ((-1 : ℝ) ^ n * cq (n + 1) x * Real.exp (x / (4 * (n : ℝ) + 2))
      + (-1 : ℝ) ^ n * cq n x * (Real.exp (x / (4 * (n : ℝ) + 2)) * (1 / (4 * (n : ℝ) + 2)))) x := by
    intro x
    have h1 := (cq_hasDerivAt n x).const_mul ((-1 : ℝ) ^ n)
    have h2 : HasDerivAt (fun x : ℝ => x / (4 * (n : ℝ) + 2)) (1 / (4 * (n : ℝ) + 2)) x :=
      (hasDerivAt_id x).div_const _
    have h3 := h1.mul h2.exp
    rw [hf]; exact h3
  have hmono : MonotoneOn f (Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Iic] at hx
    rw [(hd x).deriv]
    have hx0 : x ≤ 0 := le_of_lt hx
    have e := cq_ode n x
    have s2 := cq_neg_sign (n + 2) hx0
    have hE := Real.exp_pos (x / (4 * (n : ℝ) + 2))
    -- y_{n+1} ≤ y_n / (4n+2)
    have key : 0 ≤ (-1 : ℝ) ^ n * cq (n + 1) x + (-1 : ℝ) ^ n * cq n x * (1 / (4 * (n : ℝ) + 2)) := by
      have h4 : (-1 : ℝ) ^ n * cq (n + 1) x * (4 * (n : ℝ) + 2) + (-1 : ℝ) ^ n * cq n x
          = -(4 * x * ((-1 : ℝ) ^ n * cq (n + 2) x)) := by linear_combination (-1 : ℝ) ^ n * e
      have h5 : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by rw [pow_add]; norm_num
      rw [h5] at s2
      have h6 : 0 ≤ -(4 * x * ((-1 : ℝ) ^ n * cq (n + 2) x)) := by nlinarith
      have h7 : (-1 : ℝ) ^ n * cq (n + 1) x + (-1 : ℝ) ^ n * cq n x * (1 / (4 * (n : ℝ) + 2))
          = ((-1 : ℝ) ^ n * cq (n + 1) x * (4 * (n : ℝ) + 2) + (-1 : ℝ) ^ n * cq n x)
            / (4 * (n : ℝ) + 2) := by field_simp
      rw [h7, h4]; positivity
    nlinarith
  have h := hmono (Set.mem_Iic.mpr hs) (Set.mem_Iic.mpr le_rfl) hs
  rw [hf] at h
  simp only [zero_div, Real.exp_zero, mul_one] at h
  have hE := Real.exp_pos (s / (4 * (n : ℝ) + 2))
  have e2 : Real.exp (-s / (4 * (n : ℝ) + 2)) = (Real.exp (s / (4 * (n : ℝ) + 2)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [e2, ← div_eq_mul_inv, le_div_iff₀ hE]
  exact h

end LatticeFracture

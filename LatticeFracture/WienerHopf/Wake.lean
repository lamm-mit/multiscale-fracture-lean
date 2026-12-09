/-
# Transform of the wake

Behind the tip the profile is the wake plus an exponentially small remainder.  Reflected to
the positive half-line the wake is `w0 s = -ε s + c₀ + A cos(ξ₁ s - φ)`, and for `Im ξ > 0`

  `ξ² (ξ² - ξ₁²) · lap w0 ξ = wakePoly ξ`,

a cubic polynomial (`lap_wake`).  This is where the poles of the transform at the radiated
wavenumber `±ξ₁` and at `0` are made explicit.
-/
import LatticeFracture.WienerHopf.Equation

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

section

variable (ε c₀ A ξ₁ φ : ℝ)

/-- The wake, reflected to the positive half-line, and its derivatives. -/
noncomputable def w0 (s : ℝ) : ℝ := -ε * s + c₀ + A * Real.cos (ξ₁ * s - φ)
noncomputable def w1 (s : ℝ) : ℝ := -ε - A * ξ₁ * Real.sin (ξ₁ * s - φ)
noncomputable def w2 (s : ℝ) : ℝ := -(A * ξ₁ ^ 2 * Real.cos (ξ₁ * s - φ))
noncomputable def w3 (s : ℝ) : ℝ := A * ξ₁ ^ 3 * Real.sin (ξ₁ * s - φ)

/-- `ξ² (ξ² - ξ₁²)` times the transform of the wake. -/
noncomputable def wakePoly (ξ : ℂ) : ℂ :=
  ε * (ξ ^ 2 - ξ₁ ^ 2) + I * c₀ * ξ * (ξ ^ 2 - ξ₁ ^ 2)
    + A * ξ ^ 2 * (I * ξ * Real.cos φ - ξ₁ * Real.sin φ)

variable {ε c₀ A ξ₁ φ}

theorem w0_eq_wake (s : ℝ) : w0 ε c₀ A ξ₁ φ s = wakeU ε c₀ A ξ₁ φ (-s) := by
  unfold w0 wakeU
  have e : ξ₁ * -s + φ = -(ξ₁ * s - φ) := by ring
  rw [e, Real.cos_neg]
  ring

theorem w1_eq_wake (s : ℝ) : w1 ε A ξ₁ φ s = -wakeU1 ε A ξ₁ φ (-s) := by
  unfold w1 wakeU1
  have e : ξ₁ * -s + φ = -(ξ₁ * s - φ) := by ring
  rw [e, Real.sin_neg]
  ring

private theorem hasDerivAt_arg (s : ℝ) : HasDerivAt (fun x : ℝ => ξ₁ * x - φ) ξ₁ s := by
  have := ((hasDerivAt_id s).const_mul ξ₁).sub_const φ
  exact this.congr_deriv (by ring)

theorem w0_hasDerivAt (s : ℝ) : HasDerivAt (w0 ε c₀ A ξ₁ φ) (w1 ε A ξ₁ φ s) s := by
  have h := (((hasDerivAt_id s).const_mul (-ε)).add_const c₀).add
    ((hasDerivAt_arg (ξ₁ := ξ₁) (φ := φ) s).cos.const_mul A)
  refine h.congr_deriv ?_
  unfold w1; ring

theorem w1_hasDerivAt (s : ℝ) : HasDerivAt (w1 ε A ξ₁ φ) (w2 A ξ₁ φ s) s := by
  have h := ((hasDerivAt_arg (ξ₁ := ξ₁) (φ := φ) s).sin.const_mul (A * ξ₁)).const_sub (-ε)
  refine h.congr_deriv ?_
  unfold w2; ring

theorem w2_hasDerivAt (s : ℝ) : HasDerivAt (w2 A ξ₁ φ) (w3 A ξ₁ φ s) s := by
  have h := ((hasDerivAt_arg (ξ₁ := ξ₁) (φ := φ) s).cos.const_mul (A * ξ₁ ^ 2)).neg
  refine h.congr_deriv ?_
  unfold w3; ring

theorem w3_hasDerivAt (s : ℝ) : HasDerivAt (w3 A ξ₁ φ) (-(ξ₁ ^ 2) * w2 A ξ₁ φ s) s := by
  have h := (hasDerivAt_arg (ξ₁ := ξ₁) (φ := φ) s).sin.const_mul (A * ξ₁ ^ 3)
  refine h.congr_deriv ?_
  unfold w2; ring

theorem w0_continuous : Continuous (w0 ε c₀ A ξ₁ φ) := by unfold w0; fun_prop
theorem w1_continuous : Continuous (w1 ε A ξ₁ φ) := by unfold w1; fun_prop
theorem w2_continuous : Continuous (w2 A ξ₁ φ) := by unfold w2; fun_prop
theorem w3_continuous : Continuous (w3 A ξ₁ φ) := by unfold w3; fun_prop

private theorem abs_mul_cos_le (x t : ℝ) : |x * Real.cos t| ≤ |x| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one t)

private theorem abs_mul_sin_le (x t : ℝ) : |x * Real.sin t| ≤ |x| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one t)

/-- A common linear bound for the wake and its derivatives. -/
noncomputable def wakeConst (ε c₀ A ξ₁ : ℝ) : ℝ :=
  |c₀| + |A| + |ε| + |A * ξ₁| + |A * ξ₁ ^ 2| + |A * ξ₁ ^ 3| + |ξ₁ ^ 2 * (A * ξ₁ ^ 2)|

theorem w0_bdd (s : ℝ) (hs : 0 ≤ s) :
    |w0 ε c₀ A ξ₁ φ s| ≤ wakeConst ε c₀ A ξ₁ + |ε| * s := by
  unfold w0 wakeConst
  have h1 := abs_mul_cos_le A (ξ₁ * s - φ)
  have h2 : |-ε * s| = |ε| * s := by rw [abs_mul, abs_neg, abs_of_nonneg hs]
  have h3 := abs_add_le (-ε * s + c₀) (A * Real.cos (ξ₁ * s - φ))
  have h4 := abs_add_le (-ε * s) c₀
  linarith [abs_nonneg ε, abs_nonneg (A * ξ₁), abs_nonneg (A * ξ₁ ^ 2), abs_nonneg (A * ξ₁ ^ 3),
    abs_nonneg (ξ₁ ^ 2 * (A * ξ₁ ^ 2))]

theorem w1_bdd (s : ℝ) (hs : 0 ≤ s) : |w1 ε A ξ₁ φ s| ≤ wakeConst ε c₀ A ξ₁ + |ε| * s := by
  unfold w1 wakeConst
  have h1 := abs_mul_sin_le (A * ξ₁) (ξ₁ * s - φ)
  have h3 := abs_sub (-ε) (A * ξ₁ * Real.sin (ξ₁ * s - φ))
  rw [abs_neg] at h3
  have h5 : 0 ≤ |ε| * s := by positivity
  linarith [abs_nonneg c₀, abs_nonneg A, abs_nonneg (A * ξ₁ ^ 2), abs_nonneg (A * ξ₁ ^ 3),
    abs_nonneg (ξ₁ ^ 2 * (A * ξ₁ ^ 2))]

theorem w2_bdd (s : ℝ) (hs : 0 ≤ s) : |w2 A ξ₁ φ s| ≤ wakeConst ε c₀ A ξ₁ + |ε| * s := by
  unfold w2 wakeConst
  have h1 := abs_mul_cos_le (A * ξ₁ ^ 2) (ξ₁ * s - φ)
  rw [abs_neg]
  have h5 : 0 ≤ |ε| * s := by positivity
  linarith [abs_nonneg c₀, abs_nonneg A, abs_nonneg ε, abs_nonneg (A * ξ₁), abs_nonneg (A * ξ₁ ^ 3),
    abs_nonneg (ξ₁ ^ 2 * (A * ξ₁ ^ 2))]

theorem w3_bdd (s : ℝ) (hs : 0 ≤ s) : |w3 A ξ₁ φ s| ≤ wakeConst ε c₀ A ξ₁ + |ε| * s := by
  unfold w3 wakeConst
  have h1 := abs_mul_sin_le (A * ξ₁ ^ 3) (ξ₁ * s - φ)
  have h5 : 0 ≤ |ε| * s := by positivity
  linarith [abs_nonneg c₀, abs_nonneg A, abs_nonneg ε, abs_nonneg (A * ξ₁), abs_nonneg (A * ξ₁ ^ 2),
    abs_nonneg (ξ₁ ^ 2 * (A * ξ₁ ^ 2))]

theorem w4_bdd (s : ℝ) (hs : 0 ≤ s) :
    |-(ξ₁ ^ 2) * w2 A ξ₁ φ s| ≤ wakeConst ε c₀ A ξ₁ + |ε| * s := by
  unfold w2 wakeConst
  have e : -(ξ₁ ^ 2) * -(A * ξ₁ ^ 2 * Real.cos (ξ₁ * s - φ))
      = ξ₁ ^ 2 * (A * ξ₁ ^ 2) * Real.cos (ξ₁ * s - φ) := by ring
  rw [e]
  have h1 := abs_mul_cos_le (ξ₁ ^ 2 * (A * ξ₁ ^ 2)) (ξ₁ * s - φ)
  have h5 : 0 ≤ |ε| * s := by positivity
  linarith [abs_nonneg c₀, abs_nonneg A, abs_nonneg ε, abs_nonneg (A * ξ₁), abs_nonneg (A * ξ₁ ^ 2),
    abs_nonneg (A * ξ₁ ^ 3)]

theorem expBdd_real {f : ℝ → ℝ} {K L a : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hf : ∀ s : ℝ, 0 ≤ s → |f s| ≤ K + L * s) :
    ExpBdd (fun s => (f s : ℂ)) (|K| + L / a) a :=
  expBdd_of_linear ha hL fun s hs => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hf s hs

/-- **Transform of the wake.** -/
theorem lap_wake {ξ : ℂ} (hξ : 0 < ξ.im) :
    ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * lap (fun s => (w0 ε c₀ A ξ₁ φ s : ℂ)) ξ
      = wakePoly ε c₀ A ξ₁ φ ξ := by
  have ha : 0 < ξ.im / 2 := half_pos hξ
  have hlt : ξ.im / 2 < ξ.im := by linarith
  have hε := abs_nonneg ε
  have b0 := expBdd_real ha hε (w0_bdd (ε := ε) (c₀ := c₀) (A := A) (ξ₁ := ξ₁) (φ := φ))
  have b1 := expBdd_real ha hε (w1_bdd (ε := ε) (c₀ := c₀) (A := A) (ξ₁ := ξ₁) (φ := φ))
  have b2 := expBdd_real ha hε (w2_bdd (ε := ε) (c₀ := c₀) (A := A) (ξ₁ := ξ₁) (φ := φ))
  have b3 := expBdd_real ha hε (w3_bdd (ε := ε) (c₀ := c₀) (A := A) (ξ₁ := ξ₁) (φ := φ))
  have b4 := expBdd_real ha hε (w4_bdd (ε := ε) (c₀ := c₀) (A := A) (ξ₁ := ξ₁) (φ := φ))
  have e0 := lap_deriv (fun s => (w0_hasDerivAt (ε := ε) (c₀ := c₀) (A := A) (ξ₁ := ξ₁)
    (φ := φ) s).ofReal_comp) (Complex.continuous_ofReal.comp w1_continuous) b0 b1 hlt
  have e1 := lap_deriv (fun s => (w1_hasDerivAt (ε := ε) (A := A) (ξ₁ := ξ₁)
    (φ := φ) s).ofReal_comp) (Complex.continuous_ofReal.comp w2_continuous) b1 b2 hlt
  have e2 := lap_deriv (fun s => (w2_hasDerivAt (A := A) (ξ₁ := ξ₁)
    (φ := φ) s).ofReal_comp) (Complex.continuous_ofReal.comp w3_continuous) b2 b3 hlt
  have e3 := lap_deriv (fun s => (w3_hasDerivAt (A := A) (ξ₁ := ξ₁)
    (φ := φ) s).ofReal_comp)
    (Complex.continuous_ofReal.comp (continuous_const.mul w2_continuous)) b3 b4 hlt
  have e4 : lap (fun s => ((-(ξ₁ ^ 2) * w2 A ξ₁ φ s : ℝ) : ℂ)) ξ
      = -((ξ₁ : ℂ) ^ 2) * lap (fun s => (w2 A ξ₁ φ s : ℂ)) ξ := by
    unfold lap
    rw [← integral_const_mul]
    congr 1
    funext s
    push_cast
    ring
  rw [e4] at e3
  have v0 : ((w0 ε c₀ A ξ₁ φ 0 : ℝ) : ℂ) = c₀ + A * Real.cos φ := by
    simp [w0]
  have v1 : ((w1 ε A ξ₁ φ 0 : ℝ) : ℂ) = -ε + A * ξ₁ * Real.sin φ := by
    simp [w1]
  have v2 : ((w2 A ξ₁ φ 0 : ℝ) : ℂ) = -(A * ξ₁ ^ 2 * Real.cos φ) := by
    simp [w2]
  have v3 : ((w3 A ξ₁ φ 0 : ℝ) : ℂ) = -(A * ξ₁ ^ 3 * Real.sin φ) := by
    simp [w3]
  rw [v0] at e0
  rw [v1] at e1
  rw [v2] at e2
  rw [v3] at e3
  have I2 : I ^ 2 = -1 := Complex.I_sq
  unfold wakePoly
  linear_combination (((I * ξ) ^ 2 + (ξ₁ : ℂ) ^ 2) * (I * ξ)) * e0
    - ((I * ξ) ^ 2 + (ξ₁ : ℂ) ^ 2) * e1 + (I * ξ) * e2 - e3
    + (ξ ^ 2 * ξ₁ * A * Real.sin φ
        - ξ ^ 2 * (ξ₁ : ℂ) ^ 2 * lap (fun s => (w0 ε c₀ A ξ₁ φ s : ℂ)) ξ
        - ξ ^ 2 * ε - ξ ^ 3 * I * c₀ - ξ ^ 3 * I * A * Real.cos φ
        + ξ ^ 4 * lap (fun s => (w0 ε c₀ A ξ₁ φ s : ℂ)) ξ * (1 - I ^ 2)) * I2

end

end LatticeFracture

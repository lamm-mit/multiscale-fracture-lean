/-
# The plus function of the forced stiff solver: harmonic profile plus a small rest

`gqP` is built from the plus part `gqA` of the scaled force by two divided differences.  With
`gqA = (c/2) · i/(ξ + i) + A₃` (`GqaSplit`), the pole term gives an exact multiple of the
transform `Up` of the harmonic crack; the rest is the same operator applied to `A₃`.
-/
import LatticeFracture.WienerHopf.GqaSplit

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- `dslope` only depends on the function near the two points. -/
theorem dslope_congr_open {f g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (h : ∀ z ∈ S, f z = g z)
    {a ξ : ℂ} (ha : a ∈ S) (hξ : ξ ∈ S) : dslope f a ξ = dslope g a ξ := by
  by_cases hne : ξ = a
  · rw [hne, dslope_same, dslope_same]
    exact Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hS.mem_nhds ha) h)
  · rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field, h ξ hξ, h a ha]

/-- `dslope` is linear. -/
theorem dslope_lin {f g : ℂ → ℂ} {a : ℂ} (c : ℂ) (hf : DifferentiableAt ℂ f a)
    (hg : DifferentiableAt ℂ g a) (ξ : ℂ) :
    dslope (fun z => c * f z + g z) a ξ = c * dslope f a ξ + dslope g a ξ := by
  by_cases hne : ξ = a
  · rw [hne, dslope_same, dslope_same, dslope_same]
    exact ((hf.hasDerivAt.const_mul c).add hg.hasDerivAt).deriv
  · have h0 : ξ - a ≠ 0 := sub_ne_zero.mpr hne
    rw [dslope_of_ne _ hne, dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field,
      slope_def_field, slope_def_field]
    field_simp
    ring

/-- `dslope` of `m/(ξ + i)`. -/
theorem dslope_div_add_I (m : ℂ) {a ξ : ℂ} (ha : a + I ≠ 0) (hξ : ξ + I ≠ 0) :
    dslope (fun z => m / (z + I)) a ξ = -m / ((a + I) * (ξ + I)) := by
  by_cases hne : ξ = a
  · rw [hne, dslope_same]
    have h1 : HasDerivAt (fun z : ℂ => m / (z + I)) ((0 * (a + I) - m * 1) / (a + I) ^ 2) a :=
      (hasDerivAt_const a m).div ((hasDerivAt_id a).add_const I) ha
    rw [h1.deriv]
    field_simp
    ring
  · have h0 : ξ - a ≠ 0 := sub_ne_zero.mpr hne
    rw [dslope_of_ne _ hne, slope_def_field]
    field_simp
    ring

/-- First divided difference of `(ξ - i) A` at `ζ₁`. -/
noncomputable def dG (ζ₁ : ℝ) (A : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  A ξ + ((ζ₁ : ℂ) - I) * dslope A (ζ₁ : ℂ) ξ

/-- The plus function made from `A`. -/
noncomputable def dP (ζ₁ : ℝ) (Lp : ℂ → ℂ) (A : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  dslope (dG ζ₁ A) (-(ζ₁ : ℂ)) ξ / cexp (Lp ξ)

theorem gqG_eq_dG (q : ℂ → ℂ) (ζ₁ : ℝ) (Lm F : ℂ → ℂ) :
    gqG q ζ₁ Lm F = dG ζ₁ (gqA q Lm F) := rfl

theorem gqP_eq_dP (q : ℂ → ℂ) (ζ₁ : ℝ) (Lp Lm F : ℂ → ℂ) :
    gqP q ζ₁ Lp Lm F = dP ζ₁ Lp (gqA q Lm F) := rfl

theorem isOpen_im_gt (y : ℝ) : IsOpen {ξ : ℂ | y < ξ.im} :=
  isOpen_lt continuous_const continuous_im

theorem dG_congr {f g : ℂ → ℂ} {y : ℝ} (hy : y < 0) (h : ∀ z : ℂ, y < z.im → f z = g z)
    (ζ₁ : ℝ) {ξ : ℂ} (hξ : y < ξ.im) : dG ζ₁ f ξ = dG ζ₁ g ξ := by
  unfold dG
  rw [h ξ hξ, dslope_congr_open (isOpen_im_gt y) h (by simpa using hy) hξ]

theorem dG_lin {f g : ℂ → ℂ} (ζ₁ : ℝ) (c : ℂ) (hf : DifferentiableAt ℂ f (ζ₁ : ℂ))
    (hg : DifferentiableAt ℂ g (ζ₁ : ℂ)) (ξ : ℂ) :
    dG ζ₁ (fun z => c * f z + g z) ξ = c * dG ζ₁ f ξ + dG ζ₁ g ξ := by
  unfold dG
  rw [dslope_lin c hf hg]; ring

theorem dG_differentiableAt {f : ℂ → ℂ} {ζ₁ : ℝ} {ξ : ℂ} (hf : DifferentiableAt ℂ f ξ)
    (hne : ξ ≠ (ζ₁ : ℂ)) : DifferentiableAt ℂ (dG ζ₁ f) ξ := by
  unfold dG
  exact hf.add ((differentiableAt_const _).mul ((differentiableAt_dslope_of_ne hne).mpr hf))

theorem dP_congr {f g : ℂ → ℂ} {y : ℝ} (hy : y < 0) (h : ∀ z : ℂ, y < z.im → f z = g z)
    (ζ₁ : ℝ) (Lp : ℂ → ℂ) {ξ : ℂ} (hξ : y < ξ.im) : dP ζ₁ Lp f ξ = dP ζ₁ Lp g ξ := by
  unfold dP
  rw [dslope_congr_open (isOpen_im_gt y) (fun z hz => dG_congr hy h ζ₁ hz) (by simpa using hy) hξ]

theorem dP_lin {f g : ℂ → ℂ} {ζ₁ : ℝ} (hζ : 0 < ζ₁) (Lp : ℂ → ℂ) (c : ℂ)
    (hf : DifferentiableAt ℂ f (ζ₁ : ℂ)) (hg : DifferentiableAt ℂ g (ζ₁ : ℂ))
    (hf' : DifferentiableAt ℂ f (-(ζ₁ : ℂ))) (hg' : DifferentiableAt ℂ g (-(ζ₁ : ℂ))) (ξ : ℂ) :
    dP ζ₁ Lp (fun z => c * f z + g z) ξ = c * dP ζ₁ Lp f ξ + dP ζ₁ Lp g ξ := by
  have hne : -(ζ₁ : ℂ) ≠ (ζ₁ : ℂ) := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  unfold dP
  have e : dG ζ₁ (fun z => c * f z + g z) = fun z => c * dG ζ₁ f z + dG ζ₁ g z :=
    funext fun z => dG_lin ζ₁ c hf hg z
  rw [e, dslope_lin c (dG_differentiableAt hf' hne) (dG_differentiableAt hg' hne)]
  ring

/-- The pole term `i/(ξ + i)`: its first divided difference. -/
theorem dG_pole (ζ₁ : ℝ) {ξ : ℂ} (hξ : -1 < ξ.im) :
    dG ζ₁ (fun z => I / (z + I)) ξ = -2 / (((ζ₁ : ℂ) + I)) / (ξ + I) := by
  have h1 : (ζ₁ : ℂ) + I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  have h2 : ξ + I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  unfold dG
  rw [dslope_div_add_I I h1 h2]
  field_simp
  linear_combination (2 : ℂ) * I_mul_I

/-- **The pole term gives an exact multiple of the harmonic profile.** -/
theorem dP_pole {ζ₁ : ℝ} (Lp : ℂ → ℂ) {ξ : ℂ} (hξ : -1 < ξ.im) :
    dP ζ₁ Lp (fun z => I / (z + I)) ξ
      = -2 / (((ζ₁ : ℂ) ^ 2 + 1) * cN Lp) * Up Lp ξ := by
  have h1 : (ζ₁ : ℂ) + I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  have h1' : -(ζ₁ : ℂ) + I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  have h2 : ξ + I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have h3 : (ζ₁ : ℂ) ^ 2 + 1 ≠ 0 := by
    rw [sq_add_one_factor]
    exact mul_ne_zero h1 (fun h => h1' (by linear_combination -h))
  have hcN : cN Lp ≠ 0 := mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)
  have hE : cexp (Lp ξ) ≠ 0 := Complex.exp_ne_zero _
  unfold dP
  have hc := dslope_congr_open (isOpen_im_gt (-1)) (fun z hz => dG_pole ζ₁ hz)
    (a := -(ζ₁ : ℂ)) (ξ := ξ) (by simp) hξ
  rw [hc, dslope_div_add_I _ h1' h2]
  unfold Up
  field_simp
  linear_combination (1 : ℂ) * I_mul_I

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

/-- **The plus function of the forced solver: harmonic profile plus a rest.**  For
`Im ξ > -1`: `gqP F = -(gF(-i)/((ζ₁² + 1) c_N)) · Up + dP A₃`, with `A₃` the transform of the
integral of the scaled force on `Im ξ = -3`. -/
theorem WHData.gqP_split (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ}
    {N : ℝ} (hF : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ F ξ)
    (hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ξ‖ * ‖F ξ‖ ≤ N) {ξ : ℂ} (hξ : -1 < ξ.im) :
    gqP (qU k b ξ₁) ζ₁ Lp Lm F ξ
      = -(gF k b ξ₁ Lm F (-I)) / (((ζ₁ : ℂ) ^ 2 + 1) * cN Lp) * Up Lp ξ
        + dP ζ₁ Lp (lap (invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3))) ξ := by
  have hζ := W.kd.hζ
  set T := invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3) with hT
  have hTc : Continuous T := invT_continuous (W.scaled_lineBdd hb hb2 hF hF2)
  have hTb : ExpBdd T (N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (6 * k) / (2 * 0.216)) (-3) :=
    fun s _ => W.scaled_invT3 hb hb2 hF2 s
  have hA3 : ∀ z : ℂ, -3 < z.im → DifferentiableAt ℂ (lap T) z := fun z hz =>
    lap_differentiableAt hTc hTb hz
  have hA0 : ∀ z : ℂ, -1 < z.im → DifferentiableAt ℂ (fun z : ℂ => I / (z + I)) z := by
    intro z hz
    have hne : z + I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    have a1 : DifferentiableAt ℂ (fun _ : ℂ => I) z := differentiableAt_const _
    have a2 : DifferentiableAt ℂ (fun z : ℂ => z + I) z := by fun_prop
    exact a1.div a2 hne
  have hsplit : ∀ z : ℂ, -1 < z.im → gqA (qU k b ξ₁) Lm F z
      = (fun z => gF k b ξ₁ Lm F (-I) / 2 * (I / (z + I)) + lap T z) z :=
    fun z hz => W.gqA_pole hb hb2 hF hF2 hz
  rw [gqP_eq_dP, dP_congr (by norm_num) hsplit ζ₁ Lp hξ,
    dP_lin hζ Lp _ (hA0 _ (by simp)) (hA3 _ (by simp)) (hA0 _ (by simp)) (hA3 _ (by simp)),
    dP_pole Lp hξ]
  have hcN : cN Lp ≠ 0 := mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)
  have h3 : (ζ₁ : ℂ) ^ 2 + 1 ≠ 0 := by
    have : ((ζ₁ : ℂ) ^ 2 + 1) = ((ζ₁ ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_ne_zero]; positivity
  field_simp

end

end LatticeFracture

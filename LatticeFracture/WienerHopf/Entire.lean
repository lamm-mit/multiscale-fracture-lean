/-
# The entire function behind the lattice resistance

With `F₊ = lap (fwd U)` and `N(ξ) = ξ²(ξ² - ξ₁²) · lap (bwd U) ξ` (continued to
`Im ξ > -δ` through the explicit wake transform), the function `Ψ = F₊ · N` is analytic on
`Im ξ > -δ`.  The Wiener–Hopf equation shows that on the strip `|Im ξ| < δ`

* `h(ξ) N(ξ) = -ξ²(ξ² - ξ₁²)(k_p + h(ξ)) F₊(-ξ)` (`key_identity`),
* `Ψ(ξ) = Ψ(-ξ)` (`Psi_even`),
* `Ψ(±ζ₁) = 0` for a real zero `ζ₁` of `k_p + h` (`Psi_zero`).
-/
import LatticeFracture.WienerHopf.Wake
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

section

variable {k m kp w r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}

/-- The profile behind the tip minus the wake (reflected). -/
noncomputable def rb (ε c₀ A ξ₁ φ : ℝ) (U : ℝ → ℝ) (s : ℝ) : ℂ :=
  bwd U s - (w0 ε c₀ A ξ₁ φ s : ℂ)

noncomputable def rb1 (ε A ξ₁ φ : ℝ) (U1 : ℝ → ℝ) (s : ℝ) : ℂ :=
  bwd1 U1 s - (w1 ε A ξ₁ φ s : ℂ)

/-- `ξ²(ξ² - ξ₁²)` times the transform of the profile behind the tip, continued to
`Im ξ > -δ`. -/
noncomputable def Nfun (ε c₀ A ξ₁ φ : ℝ) (U : ℝ → ℝ) (ξ : ℂ) : ℂ :=
  wakePoly ε c₀ A ξ₁ φ ξ + ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * lap (rb ε c₀ A ξ₁ φ U) ξ

/-- The product of the two transforms. -/
noncomputable def Psi (ε c₀ A ξ₁ φ : ℝ) (U : ℝ → ℝ) (ξ : ℂ) : ℂ :=
  lap (fwd U) ξ * Nfun ε c₀ A ξ₁ φ U ξ

/-- The strip `|Im ξ| < δ`. -/
def strip (δ : ℝ) : Set ℂ := {ξ : ℂ | -δ < ξ.im ∧ ξ.im < δ}

theorem isOpen_strip (δ : ℝ) : IsOpen (strip δ) := by
  have : IsOpen ({ξ : ℂ | -δ < ξ.im} ∩ {ξ : ℂ | ξ.im < δ}) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  exact this

theorem isPreconnected_strip (δ : ℝ) : IsPreconnected (strip δ) :=
  ((convex_halfSpace_im_gt (-δ)).inter (convex_halfSpace_im_lt δ)).isPreconnected

theorem neg_mem_strip {δ : ℝ} {ξ : ℂ} (h : ξ ∈ strip δ) : -ξ ∈ strip δ := by
  constructor
  · rw [Complex.neg_im]; linarith [h.2]
  · rw [Complex.neg_im]; linarith [h.1]

theorem LatticeCrackSolution.rb_bdd
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    ExpBdd (rb ε c₀ A ξ₁ φ U) C (-δ) ∧ ExpBdd (rb1 ε A ξ₁ φ U1) C (-δ) := by
  constructor
  · intro s hs
    have h1 := (h.behind (-s) (by linarith)).1
    have e : rb ε c₀ A ξ₁ φ U s = ((U (-s) - wakeU ε c₀ A ξ₁ φ (-s) : ℝ) : ℂ) := by
      simp only [rb, bwd, w0_eq_wake]
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have e2 : δ * -s = -δ * s := by ring
    rwa [e2] at h1
  · intro s hs
    have h1 := (h.behind (-s) (by linarith)).2
    have e : rb1 ε A ξ₁ φ U1 s = ((-(U1 (-s) - wakeU1 ε A ξ₁ φ (-s)) : ℝ) : ℂ) := by
      simp only [rb1, bwd1, w1_eq_wake]
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have e2 : δ * -s = -δ * s := by ring
    rwa [e2] at h1

theorem LatticeCrackSolution.rb_hasDerivAt
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (s : ℝ) :
    HasDerivAt (rb ε c₀ A ξ₁ φ U) (rb1 ε A ξ₁ φ U1 s) s :=
  (h.bwd_solution.deriv s).sub (w0_hasDerivAt s).ofReal_comp

theorem LatticeCrackSolution.rb_continuous
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    Continuous (rb ε c₀ A ξ₁ φ U) :=
  continuous_iff_continuousAt.mpr fun s => (h.rb_hasDerivAt s).continuousAt

theorem LatticeCrackSolution.rb1_continuous
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    Continuous (rb1 ε A ξ₁ φ U1) :=
  h.bwd_solution.cont1.sub (Complex.continuous_ofReal.comp w1_continuous)

/-- For `Im ξ > 0`, `N` is `ξ²(ξ² - ξ₁²)` times the transform of the profile behind. -/
theorem LatticeCrackSolution.Nfun_eq
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {ξ : ℂ} (hξ : 0 < ξ.im) :
    Nfun ε c₀ A ξ₁ φ U ξ = ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * lap (bwd U) ξ := by
  have ha : 0 < ξ.im / 2 := half_pos hξ
  have b0 := expBdd_real ha (abs_nonneg ε)
    (w0_bdd (ε := ε) (c₀ := c₀) (A := A) (ξ₁ := ξ₁) (φ := φ))
  have i0 : IntegrableOn (fun s : ℝ => (fun s => (w0 ε c₀ A ξ₁ φ s : ℂ)) s * cexp (I * ξ * s))
      (Ioi 0) :=
    lap_integrableOn (f := fun s => (w0 ε c₀ A ξ₁ φ s : ℂ)) (Complex.continuous_ofReal.comp
    (w0_continuous (ε := ε) (c₀ := c₀) (A := A) (ξ₁ := ξ₁) (φ := φ))) b0
    (by linarith : ξ.im / 2 < ξ.im)
  have i1 := lap_integrableOn h.rb_continuous h.rb_bdd.1 (by linarith [h.δ_pos] : -δ < ξ.im)
  have split : lap (bwd U) ξ
      = lap (fun s => (w0 ε c₀ A ξ₁ φ s : ℂ)) ξ + lap (rb ε c₀ A ξ₁ φ U) ξ := by
    unfold lap
    rw [← integral_add i0 i1]
    congr 1
    funext s
    simp only [rb]
    ring
  rw [split, mul_add, lap_wake hξ]
  rfl

theorem wakePoly_differentiable (ε c₀ A ξ₁ φ : ℝ) : Differentiable ℂ (wakePoly ε c₀ A ξ₁ φ) := by
  unfold wakePoly; fun_prop

theorem LatticeCrackSolution.fwd_differentiableAt
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {ξ : ℂ} (hξ : -δ < ξ.im) :
    DifferentiableAt ℂ (lap (fwd U)) ξ :=
  lap_differentiableAt h.fwd_solution.cont h.fwd_bdd.1 hξ

theorem LatticeCrackSolution.Nfun_differentiableAt
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {ξ : ℂ} (hξ : -δ < ξ.im) :
    DifferentiableAt ℂ (Nfun ε c₀ A ξ₁ φ U) ξ := by
  have h1 := lap_differentiableAt h.rb_continuous h.rb_bdd.1 hξ
  have h2 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) ξ := by fun_prop
  exact (wakePoly_differentiable ε c₀ A ξ₁ φ ξ).add (h2.mul h1)

theorem LatticeCrackSolution.Psi_differentiableAt
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {ξ : ℂ} (hξ : -δ < ξ.im) :
    DifferentiableAt ℂ (Psi ε c₀ A ξ₁ φ U) ξ :=
  (h.fwd_differentiableAt hξ).mul (h.Nfun_differentiableAt hξ)

/-- **The Wiener–Hopf equation, continued to the whole strip.** -/
theorem LatticeCrackSolution.key_identity
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {ξ : ℂ} (hξ : ξ ∈ strip δ) :
    hsym k m w ξ * Nfun ε c₀ A ξ₁ φ U ξ
      = -(ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * ((kp + hsym k m w ξ) * lap (fwd U) (-ξ))) := by
  have hδ := h.δ_pos
  have hf : DifferentiableOn ℂ (fun ξ => hsym k m w ξ * Nfun ε c₀ A ξ₁ φ U ξ) (strip δ) :=
    fun z hz => ((hsym_differentiable k m w z).mul
      (h.Nfun_differentiableAt hz.1)).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun ξ => -(ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)
      * ((kp + hsym k m w ξ) * lap (fwd U) (-ξ)))) (strip δ) := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun ξ : ℂ => lap (fwd U) (-ξ)) z :=
      DifferentiableAt.comp (g := lap (fwd U)) (f := fun ξ : ℂ => -ξ) z
        (h.fwd_differentiableAt (neg_mem_strip hz).1) differentiable_neg.differentiableAt
    have h2 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) z := by fun_prop
    have h3 : DifferentiableAt ℂ (fun ξ : ℂ => (kp : ℂ) + hsym k m w ξ) z :=
      (differentiableAt_const _).add (hsym_differentiable k m w z)
    exact (h2.mul (h3.mul h1)).neg.differentiableWithinAt
  have hz₀ : ((δ / 2 : ℝ) : ℂ) * I ∈ strip δ := by
    have him : (((δ / 2 : ℝ) : ℂ) * I).im = δ / 2 := by simp
    exact ⟨by rw [him]; linarith, by rw [him]; linarith⟩
  have hev : (fun ξ => hsym k m w ξ * Nfun ε c₀ A ξ₁ φ U ξ) =ᶠ[𝓝 (((δ / 2 : ℝ) : ℂ) * I)]
      fun ξ => -(ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * ((kp + hsym k m w ξ) * lap (fwd U) (-ξ))) := by
    have hopen : IsOpen ({ξ : ℂ | 0 < ξ.im} ∩ {ξ : ℂ | ξ.im < δ}) :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have him : (((δ / 2 : ℝ) : ℂ) * I).im = δ / 2 := by simp
    have hmem : ((δ / 2 : ℝ) : ℂ) * I ∈ ({ξ : ℂ | 0 < ξ.im} ∩ {ξ : ℂ | ξ.im < δ}) :=
      ⟨by show (0:ℝ) < (((δ / 2 : ℝ) : ℂ) * I).im; rw [him]; linarith,
        by show (((δ / 2 : ℝ) : ℂ) * I).im < δ; rw [him]; linarith⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hz1 : 0 < z.im := hz.1
    have hz2 : z.im < δ := hz.2
    show hsym k m w z * Nfun ε c₀ A ξ₁ φ U z = _
    rw [h.Nfun_eq hz1]
    have := h.wienerHopf_equation hz1 hz2
    linear_combination (z ^ 2 * (z ^ 2 - (ξ₁ : ℂ) ^ 2)) * this
  exact (hf.analyticOnNhd (isOpen_strip δ)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (isOpen_strip δ)) (isPreconnected_strip δ) hz₀ hev hξ

variable {ζ₁ : ℝ}

/-- `Ψ` is even on the strip. -/
theorem LatticeCrackSolution.Psi_even
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hkp : kp ≠ 0)
    (hζ : (kp : ℂ) + hsym k m w (ζ₁ : ℂ) = 0) {ξ : ℂ} (hξ : ξ ∈ strip δ) :
    Psi ε c₀ A ξ₁ φ U ξ = Psi ε c₀ A ξ₁ φ U (-ξ) := by
  have hδ := h.δ_pos
  have hf : DifferentiableOn ℂ (Psi ε c₀ A ξ₁ φ U) (strip δ) :=
    fun z hz => (h.Psi_differentiableAt hz.1).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun ξ => Psi ε c₀ A ξ₁ φ U (-ξ)) (strip δ) :=
    fun z hz => (DifferentiableAt.comp (g := Psi ε c₀ A ξ₁ φ U) (f := fun ξ : ℂ => -ξ) z
      (h.Psi_differentiableAt (neg_mem_strip hz).1)
      differentiable_neg.differentiableAt).differentiableWithinAt
  have hz₀ : (ζ₁ : ℂ) ∈ strip δ :=
    ⟨by rw [Complex.ofReal_im]; linarith, by rw [Complex.ofReal_im]; linarith⟩
  have hne : hsym k m w (ζ₁ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hζ
    exact hkp (by exact_mod_cast hζ)
  have hev : (Psi ε c₀ A ξ₁ φ U) =ᶠ[𝓝 (ζ₁ : ℂ)] fun ξ => Psi ε c₀ A ξ₁ φ U (-ξ) := by
    filter_upwards [(hsym_differentiable k m w).continuous.continuousAt.eventually_ne hne,
      (isOpen_strip δ).mem_nhds hz₀] with z hz hzs
    have k1 := h.key_identity hzs
    have k2 := h.key_identity (neg_mem_strip hzs)
    rw [hsym_neg, neg_neg] at k2
    have : hsym k m w z * Psi ε c₀ A ξ₁ φ U z = hsym k m w z * Psi ε c₀ A ξ₁ φ U (-z) := by
      unfold Psi
      linear_combination (lap (fwd U) z) * k1 - (lap (fwd U) (-z)) * k2
    exact mul_left_cancel₀ hz this
  exact (hf.analyticOnNhd (isOpen_strip δ)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (isOpen_strip δ)) (isPreconnected_strip δ) hz₀ hev hξ

/-- `Ψ` vanishes at the real zeros `±ζ₁` of the bonded-chain symbol. -/
theorem LatticeCrackSolution.Psi_zero
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hkp : kp ≠ 0)
    (hζ : (kp : ℂ) + hsym k m w (ζ₁ : ℂ) = 0) :
    Psi ε c₀ A ξ₁ φ U (ζ₁ : ℂ) = 0 ∧ Psi ε c₀ A ξ₁ φ U (-(ζ₁ : ℂ)) = 0 := by
  have hδ := h.δ_pos
  have hz₀ : (ζ₁ : ℂ) ∈ strip δ :=
    ⟨by rw [Complex.ofReal_im]; linarith, by rw [Complex.ofReal_im]; linarith⟩
  have hne : hsym k m w (ζ₁ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hζ
    exact hkp (by exact_mod_cast hζ)
  have k1 := h.key_identity hz₀
  rw [hζ] at k1
  have hN : Nfun ε c₀ A ξ₁ φ U (ζ₁ : ℂ) = 0 := by
    have : hsym k m w (ζ₁ : ℂ) * Nfun ε c₀ A ξ₁ φ U (ζ₁ : ℂ) = 0 := by
      rw [k1]; ring
    exact (mul_eq_zero.mp this).resolve_left hne
  have h1 : Psi ε c₀ A ξ₁ φ U (ζ₁ : ℂ) = 0 := by
    unfold Psi; rw [hN, mul_zero]
  exact ⟨h1, by rw [← h.Psi_even hkp hζ hz₀]; exact h1⟩

end

end LatticeFracture

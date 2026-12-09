/-
# The Wiener–Hopf kernel on a strip

`hC ξ = 2k(1 - cos ξ) - b ξ²` is the symbol of the free chain (`b = m w²`), `gC = k_p + hC`
that of the bonded chain.  Their real zeros are divided out:

  `hC ξ = ξ² (ξ² - ξ₁²) H4 ξ`,   `gC ξ = (ξ² - ζ₁²) G2 ξ`,

with `H4`, `G2` entire and negative on the real axis.  The kernel
`Mfun = G2 / (H4 (ξ² + 1))` is positive on the real axis and tends to `1` at infinity;
`kernel_strip` gives a strip `|Im ξ| ≤ σ` on which its logarithm is defined and bounded by
`K / (1 + (Re ξ)²)`.
-/
import LatticeFracture.WienerHopf.Contour
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LatticeFracture

open Complex Set Filter Topology Metric

/-- The real facts about the two dispersion relations used by the construction. -/
structure KernelData (k b kp ξ₁ ζ₁ : ℝ) : Prop where
  hk : 0 < k
  hb : 0 < b
  hbk : b < k
  hkp : 0 < kp
  hξ : 0 < ξ₁
  hζ : 0 < ζ₁
  free_pos : ∀ x : ℝ, 0 < x → x < ξ₁ → 0 < 2 * k * (1 - Real.cos x) - b * x ^ 2
  free_neg : ∀ x : ℝ, ξ₁ < x → 2 * k * (1 - Real.cos x) - b * x ^ 2 < 0
  free_root : 2 * k * (1 - Real.cos ξ₁) - b * ξ₁ ^ 2 = 0
  free_deriv : 2 * k * Real.sin ξ₁ - 2 * b * ξ₁ < 0
  bond_pos : ∀ x : ℝ, 0 ≤ x → x < ζ₁ → 0 < kp + (2 * k * (1 - Real.cos x) - b * x ^ 2)
  bond_neg : ∀ x : ℝ, ζ₁ < x → kp + (2 * k * (1 - Real.cos x) - b * x ^ 2) < 0
  bond_root : kp + (2 * k * (1 - Real.cos ζ₁) - b * ζ₁ ^ 2) = 0
  bond_deriv : 2 * k * Real.sin ζ₁ - 2 * b * ζ₁ < 0

/-! ### Dividing out zeros -/

theorem dslope_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn

theorem mul_dslope (f : ℂ → ℂ) (a ξ : ℂ) : (ξ - a) * dslope f a ξ = f ξ - f a := by
  have := sub_smul_dslope f a ξ
  simpa [smul_eq_mul] using this

/-- An entire function vanishing at `±a` (`a ≠ 0`) is `(ξ² - a²)` times an entire function. -/
theorem factor_pair {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} (ha : a ≠ 0) (h1 : f a = 0)
    (h2 : f (-a) = 0) :
    Differentiable ℂ (dslope (dslope f a) (-a)) ∧
      ∀ ξ, f ξ = (ξ ^ 2 - a ^ 2) * dslope (dslope f a) (-a) ξ := by
  refine ⟨dslope_differentiable (dslope_differentiable hf a) (-a), fun ξ => ?_⟩
  have e1 := mul_dslope f a ξ
  have e2 := mul_dslope (dslope f a) (-a) ξ
  have e3 := mul_dslope f a (-a)
  rw [h1, sub_zero] at e1
  rw [h1, h2, sub_zero] at e3
  have h0 : dslope f a (-a) = 0 := by
    have hne : (-a - a) ≠ 0 := by
      intro h
      apply ha
      have : -(2 : ℂ) * a = 0 := by linear_combination h
      simpa using this
    exact (mul_eq_zero.mp e3).resolve_left hne
  rw [h0, sub_zero] at e2
  rw [← e1, ← e2]
  ring

/-! ### The symbols -/

/-- Free-chain symbol, `b = m w²`. -/
noncomputable def hC (k b : ℝ) (ξ : ℂ) : ℂ := 2 * k * (1 - Complex.cos ξ) - b * ξ ^ 2

/-- Bonded-chain symbol. -/
noncomputable def gC (k b kp : ℝ) (ξ : ℂ) : ℂ := kp + hC k b ξ

/-- `sin(ξ/2) / (ξ/2)` as an entire function. -/
noncomputable def sF (ξ : ℂ) : ℂ := dslope Complex.sin 0 (ξ / 2)

/-- `hC ξ / ξ²` as an entire function. -/
noncomputable def qF (k b : ℝ) (ξ : ℂ) : ℂ := k * sF ξ ^ 2 - b

noncomputable def H4 (k b ξ₁ : ℝ) : ℂ → ℂ := dslope (dslope (qF k b) (ξ₁ : ℂ)) (-(ξ₁ : ℂ))

noncomputable def G2 (k b kp ζ₁ : ℝ) : ℂ → ℂ := dslope (dslope (gC k b kp) (ζ₁ : ℂ)) (-(ζ₁ : ℂ))

/-- The kernel with its real zeros and poles divided out. -/
noncomputable def Mfun (k b kp ξ₁ ζ₁ : ℝ) (ξ : ℂ) : ℂ :=
  G2 k b kp ζ₁ ξ / (H4 k b ξ₁ ξ * (ξ ^ 2 + 1))

variable {k b kp ξ₁ ζ₁ : ℝ}

theorem hC_differentiable (k b : ℝ) : Differentiable ℂ (hC k b) := by unfold hC; fun_prop

theorem gC_differentiable (k b kp : ℝ) : Differentiable ℂ (gC k b kp) :=
  (differentiable_const _).add (hC_differentiable k b)

theorem hC_neg (k b : ℝ) (ξ : ℂ) : hC k b (-ξ) = hC k b ξ := by
  unfold hC; rw [Complex.cos_neg]; ring

theorem hC_ofReal (k b x : ℝ) :
    hC k b (x : ℂ) = ((2 * k * (1 - Real.cos x) - b * x ^ 2 : ℝ) : ℂ) := by
  unfold hC; push_cast; ring

theorem sF_differentiable : Differentiable ℂ sF := by
  have h : Differentiable ℂ (dslope Complex.sin 0) := dslope_differentiable Complex.differentiable_sin 0
  unfold sF
  exact h.comp (by fun_prop)

theorem sF_zero : sF 0 = 1 := by
  unfold sF
  rw [zero_div, dslope_same, (Complex.hasDerivAt_sin 0).deriv, Complex.cos_zero]

theorem sin_half (ξ : ℂ) : Complex.sin (ξ / 2) = ξ / 2 * sF ξ := by
  have := mul_dslope Complex.sin 0 (ξ / 2)
  rw [Complex.sin_zero, sub_zero, sub_zero] at this
  exact this.symm

theorem qF_differentiable (k b : ℝ) : Differentiable ℂ (qF k b) := by
  unfold qF
  exact ((differentiable_const _).mul (sF_differentiable.pow 2)).sub (differentiable_const _)

theorem hC_eq (k b : ℝ) (ξ : ℂ) : hC k b ξ = ξ ^ 2 * qF k b ξ := by
  unfold hC qF
  have h1 : 1 - Complex.cos ξ = 2 * Complex.sin (ξ / 2) ^ 2 := by
    have e := Complex.cos_two_mul (ξ / 2)
    rw [show 2 * (ξ / 2) = ξ by ring] at e
    have e2 := Complex.sin_sq_add_cos_sq (ξ / 2)
    linear_combination -e - 2 * e2
  rw [h1, sin_half]
  ring

theorem qF_zero (k b : ℝ) : qF k b 0 = k - b := by
  unfold qF; rw [sF_zero]; ring

section data

variable (h : KernelData k b kp ξ₁ ζ₁)
include h

theorem KernelData.qF_root : qF k b (ξ₁ : ℂ) = 0 ∧ qF k b (-(ξ₁ : ℂ)) = 0 := by
  have hne : (ξ₁ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr h.hξ.ne')
  have h0 : hC k b (ξ₁ : ℂ) = 0 := by rw [hC_ofReal, h.free_root]; simp
  constructor
  · have := hC_eq k b (ξ₁ : ℂ)
    rw [h0] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hne
  · have := hC_eq k b (-(ξ₁ : ℂ))
    rw [hC_neg, h0, neg_sq] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hne

theorem KernelData.gC_root : gC k b kp (ζ₁ : ℂ) = 0 ∧ gC k b kp (-(ζ₁ : ℂ)) = 0 := by
  have h0 : gC k b kp (ζ₁ : ℂ) = 0 := by
    unfold gC
    rw [hC_ofReal, ← ofReal_add, h.bond_root]; simp
  refine ⟨h0, ?_⟩
  unfold gC at h0 ⊢
  rw [hC_neg]; exact h0

theorem KernelData.H4_differentiable : Differentiable ℂ (H4 k b ξ₁) :=
  (factor_pair (qF_differentiable k b) (ofReal_ne_zero.mpr h.hξ.ne') h.qF_root.1 h.qF_root.2).1

theorem KernelData.G2_differentiable : Differentiable ℂ (G2 k b kp ζ₁) :=
  (factor_pair (gC_differentiable k b kp) (ofReal_ne_zero.mpr h.hζ.ne') h.gC_root.1 h.gC_root.2).1

theorem KernelData.qF_factor (ξ : ℂ) : qF k b ξ = (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * H4 k b ξ₁ ξ :=
  (factor_pair (qF_differentiable k b) (ofReal_ne_zero.mpr h.hξ.ne') h.qF_root.1 h.qF_root.2).2 ξ

theorem KernelData.hC_factor (ξ : ℂ) :
    hC k b ξ = ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * H4 k b ξ₁ ξ := by
  rw [hC_eq, h.qF_factor]; ring

theorem KernelData.gC_factor (ξ : ℂ) : gC k b kp ξ = (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * G2 k b kp ζ₁ ξ :=
  (factor_pair (gC_differentiable k b kp) (ofReal_ne_zero.mpr h.hζ.ne') h.gC_root.1 h.gC_root.2).2 ξ

omit h in
theorem hC_hasDerivAt (k b : ℝ) (ξ : ℂ) :
    HasDerivAt (hC k b) (2 * k * Complex.sin ξ - 2 * b * ξ) ξ := by
  have h1 := ((Complex.hasDerivAt_cos ξ).const_sub 1).const_mul (2 * (k : ℂ))
  have h2 := (hasDerivAt_pow 2 ξ).const_mul (b : ℂ)
  have := h1.sub h2
  refine this.congr_deriv ?_
  push_cast; ring

/-- On the real axis `H4` is real and negative. -/
theorem KernelData.H4_real (x : ℝ) : ∃ v : ℝ, v < 0 ∧ H4 k b ξ₁ (x : ℂ) = (v : ℂ) := by
  have hξ := h.hξ
  by_cases hx : x ^ 2 = ξ₁ ^ 2
  · -- a simple zero of the symbol: compare derivatives
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : ξ₁ ^ 2 = 0 := by rw [← hx]; ring
      exact hξ.ne' ((pow_eq_zero_iff (two_ne_zero)).mp this)
    have hP : HasDerivAt (fun ξ : ℂ => ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2))
        (2 * (x : ℂ) * ((x : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2) + (x : ℂ) ^ 2 * (2 * (x : ℂ))) (x : ℂ) := by
      have h1 := hasDerivAt_pow 2 (x : ℂ)
      have h2 := (hasDerivAt_pow 2 (x : ℂ)).sub_const ((ξ₁ : ℂ) ^ 2)
      have := h1.mul h2
      refine this.congr_deriv ?_
      push_cast; ring
    have hprod := hP.mul (h.H4_differentiable (x : ℂ)).hasDerivAt
    have hfun : (fun ξ : ℂ => ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * H4 k b ξ₁ ξ) = hC k b :=
      funext fun ξ => (h.hC_factor ξ).symm
    have hprod' : HasDerivAt (hC k b)
        ((2 * (x : ℂ) * ((x : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2) + (x : ℂ) ^ 2 * (2 * (x : ℂ)))
          * H4 k b ξ₁ (x : ℂ)
          + (x : ℂ) ^ 2 * ((x : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2) * deriv (H4 k b ξ₁) (x : ℂ)) (x : ℂ) := by
      rw [← hfun]; exact hprod
    have huniq := hprod'.unique (hC_hasDerivAt k b (x : ℂ))
    have hxc : (x : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2 = 0 := by
      rw [← ofReal_pow, ← ofReal_pow, hx]; ring
    rw [hxc] at huniq
    have hval : H4 k b ξ₁ (x : ℂ)
        = (((2 * k * Real.sin x - 2 * b * x) / (2 * x ^ 3) : ℝ) : ℂ) := by
      have hx3 : (2 * (x : ℂ) ^ 3) ≠ 0 :=
        mul_ne_zero two_ne_zero (pow_ne_zero 3 (ofReal_ne_zero.mpr hx0))
      push_cast
      rw [eq_div_iff hx3]
      linear_combination huniq
    refine ⟨_, ?_, hval⟩
    have hcase : x = ξ₁ ∨ x = -ξ₁ := sq_eq_sq_iff_eq_or_eq_neg.mp hx
    rcases hcase with rfl | rfl
    · exact div_neg_of_neg_of_pos h.free_deriv (by positivity)
    · have e : (2 * k * Real.sin (-ξ₁) - 2 * b * -ξ₁) / (2 * (-ξ₁) ^ 3)
          = (2 * k * Real.sin ξ₁ - 2 * b * ξ₁) / (2 * ξ₁ ^ 3) := by
        rw [Real.sin_neg]
        have : (2 * (-ξ₁) ^ 3) = -(2 * ξ₁ ^ 3) := by ring
        rw [this, div_neg, ← neg_div]
        congr 1; ring
      rw [e]
      exact div_neg_of_neg_of_pos h.free_deriv (by positivity)
  · have hxc : (x : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2 ≠ 0 := by
      rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_ne_zero]
      exact sub_ne_zero.mpr hx
    by_cases hx0 : x = 0
    · subst hx0
      have := h.qF_factor 0
      rw [qF_zero] at this
      refine ⟨-(k - b) / ξ₁ ^ 2, ?_, ?_⟩
      · exact div_neg_of_neg_of_pos (by linarith [h.hbk]) (by positivity)
      · have hne : (ξ₁ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hξ.ne')
        push_cast
        rw [eq_div_iff hne]
        linear_combination this
    · have hfac := h.hC_factor (x : ℂ)
      rw [hC_ofReal] at hfac
      set Hr : ℝ := 2 * k * (1 - Real.cos x) - b * x ^ 2 with hHr
      have hx2 : (x : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hx0)
      have hval : H4 k b ξ₁ (x : ℂ) = ((Hr / (x ^ 2 * (x ^ 2 - ξ₁ ^ 2)) : ℝ) : ℂ) := by
        push_cast
        rw [eq_div_iff (mul_ne_zero hx2 hxc)]
        linear_combination -hfac
      refine ⟨_, ?_, hval⟩
      have habs : 0 < |x| := abs_pos.mpr hx0
      have hHr' : Hr = 2 * k * (1 - Real.cos |x|) - b * |x| ^ 2 := by
        rw [hHr, Real.cos_abs, sq_abs]
      have hx2pos : 0 < x ^ 2 := by positivity
      rcases lt_or_gt_of_ne (show |x| ≠ ξ₁ by
        intro hc; apply hx; rw [← hc, sq_abs]) with hlt | hgt
      · have h1 : 0 < Hr := by rw [hHr']; exact h.free_pos _ habs hlt
        have h2 : x ^ 2 - ξ₁ ^ 2 < 0 := by
          have : |x| ^ 2 < ξ₁ ^ 2 := by nlinarith
          rw [sq_abs] at this; linarith
        exact div_neg_of_pos_of_neg h1 (mul_neg_of_pos_of_neg hx2pos h2)
      · have h1 : Hr < 0 := by rw [hHr']; exact h.free_neg _ hgt
        have h2 : 0 < x ^ 2 - ξ₁ ^ 2 := by
          have : ξ₁ ^ 2 < |x| ^ 2 := by nlinarith
          rw [sq_abs] at this; linarith
        exact div_neg_of_neg_of_pos h1 (mul_pos hx2pos h2)

/-- On the real axis `G2` is real and negative. -/
theorem KernelData.G2_real (x : ℝ) : ∃ v : ℝ, v < 0 ∧ G2 k b kp ζ₁ (x : ℂ) = (v : ℂ) := by
  have hζ := h.hζ
  by_cases hx : x ^ 2 = ζ₁ ^ 2
  · have hx0 : x ≠ 0 := by
      rintro rfl
      have : ζ₁ ^ 2 = 0 := by rw [← hx]; ring
      exact hζ.ne' ((pow_eq_zero_iff (two_ne_zero)).mp this)
    have hP : HasDerivAt (fun ξ : ℂ => ξ ^ 2 - (ζ₁ : ℂ) ^ 2) (2 * (x : ℂ)) (x : ℂ) := by
      have := (hasDerivAt_pow 2 (x : ℂ)).sub_const ((ζ₁ : ℂ) ^ 2)
      refine this.congr_deriv ?_
      push_cast; ring
    have hprod := hP.mul (h.G2_differentiable (x : ℂ)).hasDerivAt
    have hfun : (fun ξ : ℂ => (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * G2 k b kp ζ₁ ξ) = gC k b kp :=
      funext fun ξ => (h.gC_factor ξ).symm
    have hprod' : HasDerivAt (gC k b kp)
        (2 * (x : ℂ) * G2 k b kp ζ₁ (x : ℂ)
          + ((x : ℂ) ^ 2 - (ζ₁ : ℂ) ^ 2) * deriv (G2 k b kp ζ₁) (x : ℂ)) (x : ℂ) := by
      rw [← hfun]; exact hprod
    have hg : HasDerivAt (gC k b kp) (2 * k * Complex.sin x - 2 * b * x) (x : ℂ) := by
      have := (hC_hasDerivAt k b (x : ℂ)).const_add (kp : ℂ)
      exact this
    have huniq := hprod'.unique hg
    have hxc : (x : ℂ) ^ 2 - (ζ₁ : ℂ) ^ 2 = 0 := by
      rw [← ofReal_pow, ← ofReal_pow, hx]; ring
    rw [hxc] at huniq
    have hval : G2 k b kp ζ₁ (x : ℂ)
        = (((2 * k * Real.sin x - 2 * b * x) / (2 * x) : ℝ) : ℂ) := by
      have hx3 : (2 * (x : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hx0)
      push_cast
      rw [eq_div_iff hx3]
      linear_combination huniq
    refine ⟨_, ?_, hval⟩
    have hcase : x = ζ₁ ∨ x = -ζ₁ := sq_eq_sq_iff_eq_or_eq_neg.mp hx
    rcases hcase with rfl | rfl
    · exact div_neg_of_neg_of_pos h.bond_deriv (by positivity)
    · have e : (2 * k * Real.sin (-ζ₁) - 2 * b * -ζ₁) / (2 * -ζ₁)
          = (2 * k * Real.sin ζ₁ - 2 * b * ζ₁) / (2 * ζ₁) := by
        rw [Real.sin_neg]
        have : (2 * -ζ₁) = -(2 * ζ₁) := by ring
        rw [this, div_neg, ← neg_div]
        congr 1; ring
      rw [e]
      exact div_neg_of_neg_of_pos h.bond_deriv (by positivity)
  · have hxc : (x : ℂ) ^ 2 - (ζ₁ : ℂ) ^ 2 ≠ 0 := by
      rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_ne_zero]
      exact sub_ne_zero.mpr hx
    have hfac := h.gC_factor (x : ℂ)
    unfold gC at hfac
    rw [hC_ofReal, ← ofReal_add] at hfac
    set Gr : ℝ := kp + (2 * k * (1 - Real.cos x) - b * x ^ 2) with hGr
    have hval : G2 k b kp ζ₁ (x : ℂ) = ((Gr / (x ^ 2 - ζ₁ ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [eq_div_iff hxc]
      linear_combination -hfac
    refine ⟨_, ?_, hval⟩
    have habs : 0 ≤ |x| := abs_nonneg x
    have hGr' : Gr = kp + (2 * k * (1 - Real.cos |x|) - b * |x| ^ 2) := by
      rw [hGr, Real.cos_abs, sq_abs]
    rcases lt_or_gt_of_ne (show |x| ≠ ζ₁ by
      intro hc; apply hx; rw [← hc, sq_abs]) with hlt | hgt
    · have h1 : 0 < Gr := by rw [hGr']; exact h.bond_pos _ habs hlt
      have h2 : x ^ 2 - ζ₁ ^ 2 < 0 := by
        have : |x| ^ 2 < ζ₁ ^ 2 := by nlinarith
        rw [sq_abs] at this; linarith
      exact div_neg_of_pos_of_neg h1 h2
    · have h1 : Gr < 0 := by rw [hGr']; exact h.bond_neg _ hgt
      have h2 : 0 < x ^ 2 - ζ₁ ^ 2 := by
        have : ζ₁ ^ 2 < |x| ^ 2 := by nlinarith
        rw [sq_abs] at this; linarith
      exact div_neg_of_neg_of_pos h1 h2

/-- On the real axis the kernel is real and positive. -/
theorem KernelData.Mfun_real (x : ℝ) : ∃ v : ℝ, 0 < v ∧ Mfun k b kp ξ₁ ζ₁ (x : ℂ) = (v : ℂ) := by
  obtain ⟨vh, hvh, eh⟩ := h.H4_real x
  obtain ⟨vg, hvg, eg⟩ := h.G2_real x
  refine ⟨vg / (vh * (x ^ 2 + 1)), ?_, ?_⟩
  · exact div_pos_of_neg_of_neg hvg (mul_neg_of_neg_of_pos hvh (by positivity))
  · unfold Mfun
    rw [eh, eg]; push_cast; ring

omit h in
theorem norm_cos_le_three {ξ : ℂ} (hξ : |ξ.im| ≤ 1 / 2) : ‖Complex.cos ξ‖ ≤ 3 := by
  have he : Real.exp (1 / 2) ≤ 3 := by
    have h1 : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have h2 := Real.exp_one_lt_d9
    linarith
  have h1 : ‖cexp (ξ * I)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.mpr ?_).trans he
    simp only [mul_re, I_re, mul_zero, I_im, mul_one, zero_sub]
    linarith [(abs_le.mp hξ).1]
  have h2 : ‖cexp (-ξ * I)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.mpr ?_).trans he
    simp only [mul_re, neg_re, I_re, mul_zero, neg_im, I_im, mul_one, zero_sub, neg_neg]
    linarith [(abs_le.mp hξ).2]
  rw [Complex.cos, norm_div]
  have := norm_add_le (cexp (ξ * I)) (cexp (-ξ * I))
  have h3 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h3, div_le_iff₀ (by norm_num)]
  linarith

set_option maxHeartbeats 1000000 in
/-- Far from the origin, in the strip `|Im ξ| ≤ 1/2`, the kernel is close to `1`. -/
theorem KernelData.far : ∃ X K₁ : ℝ, 1 ≤ X ∧ 0 ≤ K₁ ∧ ∀ ξ : ℂ, |ξ.im| ≤ 1 / 2 → X ≤ |ξ.re| →
    H4 k b ξ₁ ξ ≠ 0 ∧ ‖Mfun k b kp ξ₁ ζ₁ ξ - 1‖ ≤ K₁ / ξ.re ^ 2 ∧
      ‖Mfun k b kp ξ₁ ζ₁ ξ - 1‖ ≤ 1 / 2 := by
  have hk := h.hk
  have hb := h.hb
  have hkp := h.hkp
  set c₁ : ℝ := |ζ₁ ^ 2 - ξ₁ ^ 2 - 1| + 1 with hc₁
  have hc₁pos : 0 < c₁ := by positivity
  set Kn : ℝ := 8 * (2 * b * c₁ + 2 * kp) / b with hKn
  have hKn0 : 0 ≤ Kn := by positivity
  set X : ℝ := 1 + 16 * k / b + 2 * ζ₁ ^ 2 + 2 * ξ₁ ^ 2 + 2 + 2 * Kn with hX
  have hkb : 0 ≤ 16 * k / b := by positivity
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith [sq_nonneg ζ₁, sq_nonneg ξ₁]
  refine ⟨X, Kn, hX1, hKn0, fun ξ him hre => ?_⟩
  set n : ℝ := ‖ξ‖ with hn
  have hren : |ξ.re| ≤ n := Complex.abs_re_le_norm ξ
  have hXn : X ≤ n := hre.trans hren
  have hn1 : 1 ≤ n := hX1.trans hXn
  have hN : X ≤ n ^ 2 := by nlinarith
  have hre2 : 0 < ξ.re ^ 2 := by
    have : 0 < |ξ.re| := by linarith
    have := abs_pos.mp this
    positivity
  have hre2n : ξ.re ^ 2 ≤ n ^ 2 := by
    rw [← sq_abs ξ.re]
    exact pow_le_pow_left₀ (abs_nonneg _) hren 2
  have hN1 : 16 * k / b ≤ n ^ 2 := by rw [hX] at hN; nlinarith [sq_nonneg ζ₁, sq_nonneg ξ₁]
  have hN1' : 16 * k ≤ b * n ^ 2 := by
    rw [div_le_iff₀ hb] at hN1; linarith
  have hN2 : 2 * ζ₁ ^ 2 ≤ n ^ 2 := by rw [hX] at hN; nlinarith [sq_nonneg ζ₁, sq_nonneg ξ₁]
  have hN3 : 2 * ξ₁ ^ 2 ≤ n ^ 2 := by rw [hX] at hN; nlinarith [sq_nonneg ζ₁, sq_nonneg ξ₁]
  have hN4 : 2 ≤ n ^ 2 := by rw [hX] at hN; nlinarith [sq_nonneg ζ₁, sq_nonneg ξ₁]
  have hN5 : 2 * Kn ≤ n ^ 2 := by rw [hX] at hN; nlinarith [sq_nonneg ζ₁, sq_nonneg ξ₁]
  have hn2 : 0 < n ^ 2 := by positivity
  have nsq : ‖ξ ^ 2‖ = n ^ 2 := by rw [norm_pow]
  -- norms of the pieces
  have hcosb : ‖2 * (k : ℂ) * (1 - Complex.cos ξ)‖ ≤ 8 * k := by
    rw [norm_mul, norm_mul]
    have h1 : ‖(2 : ℂ)‖ = 2 := by simp
    have h2 : ‖(k : ℂ)‖ = k := Complex.norm_of_nonneg hk.le
    have h3 : ‖1 - Complex.cos ξ‖ ≤ 4 := by
      have := norm_sub_le (1 : ℂ) (Complex.cos ξ)
      have := norm_cos_le_three him
      simp only [norm_one] at *
      linarith
    rw [h1, h2]
    nlinarith
  have hbξ : ‖(b : ℂ) * ξ ^ 2‖ = b * n ^ 2 := by
    rw [norm_mul, nsq, Complex.norm_of_nonneg hb.le]
  have hC_lo : b / 2 * n ^ 2 ≤ ‖hC k b ξ‖ := by
    have : ‖(b : ℂ) * ξ ^ 2‖ - ‖2 * (k : ℂ) * (1 - Complex.cos ξ)‖ ≤ ‖hC k b ξ‖ := by
      unfold hC
      have := norm_sub_norm_le ((b : ℂ) * ξ ^ 2) (2 * (k : ℂ) * (1 - Complex.cos ξ))
      rw [← norm_neg (2 * (k : ℂ) * (1 - Complex.cos ξ) - (b : ℂ) * ξ ^ 2), neg_sub]
      exact this
    rw [hbξ] at this
    nlinarith
  have hC_hi : ‖hC k b ξ‖ ≤ 2 * b * n ^ 2 := by
    have : ‖hC k b ξ‖ ≤ ‖2 * (k : ℂ) * (1 - Complex.cos ξ)‖ + ‖(b : ℂ) * ξ ^ 2‖ := by
      unfold hC; exact norm_sub_le _ _
    rw [hbξ] at this
    nlinarith
  have hA_lo : n ^ 2 / 2 ≤ ‖ξ ^ 2 - (ζ₁ : ℂ) ^ 2‖ := by
    have := norm_sub_norm_le (ξ ^ 2) ((ζ₁ : ℂ) ^ 2)
    rw [nsq, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    linarith
  have hE_lo : n ^ 2 / 2 ≤ ‖ξ ^ 2 + 1‖ := by
    have := norm_sub_norm_le (ξ ^ 2) (-1 : ℂ)
    rw [nsq, norm_neg, norm_one, sub_neg_eq_add] at this
    linarith
  have hB1_lo : n ^ 2 / 2 ≤ ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ := by
    have := norm_sub_norm_le (ξ ^ 2) ((ξ₁ : ℂ) ^ 2)
    rw [nsq, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    linarith
  have hB1_hi : ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ ≤ 2 * n ^ 2 := by
    have := norm_sub_le (ξ ^ 2) ((ξ₁ : ℂ) ^ 2)
    rw [nsq, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    linarith
  have hξ2 : ξ ^ 2 ≠ 0 := by
    rw [← norm_pos_iff, nsq]; exact hn2
  have hA : ξ ^ 2 - (ζ₁ : ℂ) ^ 2 ≠ 0 := by
    rw [← norm_pos_iff]; linarith
  have hE : ξ ^ 2 + 1 ≠ 0 := by
    rw [← norm_pos_iff]; linarith
  have hB1 : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 ≠ 0 := by
    rw [← norm_pos_iff]; linarith
  have hC0 : hC k b ξ ≠ 0 := by
    rw [← norm_pos_iff]
    have : 0 < b / 2 * n ^ 2 := by positivity
    linarith
  have hfacH := h.hC_factor ξ
  have hfacG := h.gC_factor ξ
  have hH4 : H4 k b ξ₁ ξ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfacH
    exact hC0 hfacH
  refine ⟨hH4, ?_⟩
  have hM : Mfun k b kp ξ₁ ζ₁ ξ - 1
      = (hC k b ξ * (((ζ₁ : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2 - 1) * ξ ^ 2 + (ζ₁ : ℂ) ^ 2)
          + kp * (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)))
        / ((ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * hC k b ξ * (ξ ^ 2 + 1)) := by
    have eG : G2 k b kp ζ₁ ξ = (kp + hC k b ξ) / (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) := by
      rw [eq_div_iff hA]
      unfold gC at hfacG
      linear_combination -hfacG
    have kp_eq : (kp : ℂ) = (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * G2 k b kp ζ₁ ξ
        - ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * H4 k b ξ₁ ξ := by
      unfold gC at hfacG
      rw [hfacH] at hfacG
      linear_combination hfacG
    have hHE : H4 k b ξ₁ ξ * (ξ ^ 2 + 1) ≠ 0 := mul_ne_zero hH4 hE
    have hD : (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * hC k b ξ * (ξ ^ 2 + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hA hC0) hE
    unfold Mfun
    rw [div_sub_one hHE, div_eq_div_iff hHE hD, hfacH, kp_eq]
    ring
  have hnum : ‖hC k b ξ * (((ζ₁ : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2 - 1) * ξ ^ 2 + (ζ₁ : ℂ) ^ 2)
      + kp * (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2))‖ ≤ (2 * b * c₁ + 2 * kp) * n ^ 4 := by
    have t1 : ‖((ζ₁ : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2 - 1) * ξ ^ 2 + (ζ₁ : ℂ) ^ 2‖ ≤ c₁ * n ^ 2 := by
      have e : ((ζ₁ : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2 - 1) = ((ζ₁ ^ 2 - ξ₁ ^ 2 - 1 : ℝ) : ℂ) := by
        push_cast; ring
      have := norm_add_le (((ζ₁ : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2 - 1) * ξ ^ 2) ((ζ₁ : ℂ) ^ 2)
      rw [norm_mul, nsq, e, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] at this
      rw [e]
      rw [hc₁]
      nlinarith
    have t2 : ‖(kp : ℂ) * (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2))‖ ≤ kp * (n ^ 2 * (2 * n ^ 2)) := by
      rw [norm_mul, norm_mul, nsq, Complex.norm_of_nonneg hkp.le]
      gcongr
    have t3 : ‖hC k b ξ * (((ζ₁ : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2 - 1) * ξ ^ 2 + (ζ₁ : ℂ) ^ 2)‖
        ≤ 2 * b * n ^ 2 * (c₁ * n ^ 2) := by
      rw [norm_mul]
      exact mul_le_mul hC_hi t1 (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    nlinarith
  have hden : b * n ^ 6 / 8 ≤ ‖(ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * hC k b ξ * (ξ ^ 2 + 1)‖ := by
    rw [norm_mul, norm_mul]
    have h1 : n ^ 2 / 2 * (b / 2 * n ^ 2) ≤ ‖ξ ^ 2 - (ζ₁ : ℂ) ^ 2‖ * ‖hC k b ξ‖ :=
      mul_le_mul hA_lo hC_lo (by positivity) (norm_nonneg _)
    have h2 : n ^ 2 / 2 * (b / 2 * n ^ 2) * (n ^ 2 / 2)
        ≤ ‖ξ ^ 2 - (ζ₁ : ℂ) ^ 2‖ * ‖hC k b ξ‖ * ‖ξ ^ 2 + 1‖ :=
      mul_le_mul h1 hE_lo (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) h2
    ring
  have hbound : ‖Mfun k b kp ξ₁ ζ₁ ξ - 1‖ ≤ Kn / n ^ 2 := by
    rw [hM, norm_div]
    have hd0 : 0 < b * n ^ 6 / 8 := by positivity
    calc ‖hC k b ξ * (((ζ₁ : ℂ) ^ 2 - (ξ₁ : ℂ) ^ 2 - 1) * ξ ^ 2 + (ζ₁ : ℂ) ^ 2)
            + kp * (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2))‖
          / ‖(ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * hC k b ξ * (ξ ^ 2 + 1)‖
        ≤ ((2 * b * c₁ + 2 * kp) * n ^ 4) / (b * n ^ 6 / 8) :=
          div_le_div₀ (by positivity) hnum hd0 hden
      _ = Kn / n ^ 2 := by
          have hKb : Kn * b = 8 * (2 * b * c₁ + 2 * kp) := by
            rw [hKn]; field_simp
          rw [div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (-(n ^ 6 / 8)) * hKb
  constructor
  · exact hbound.trans (div_le_div_of_nonneg_left hKn0 hre2 hre2n)
  · refine hbound.trans ?_
    rw [div_le_iff₀ hn2]
    linarith

/-- **The kernel on a strip.**  There is a strip `|Im ξ| ≤ σ` on which `H4` does not vanish
and the logarithm of the kernel is defined and bounded by `K / (1 + (Re ξ)²)`. -/
theorem KernelData.kernel_strip : ∃ σ K : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ ∀ ξ : ℂ, |ξ.im| ≤ σ →
    H4 k b ξ₁ ξ ≠ 0 ∧ Mfun k b kp ξ₁ ζ₁ ξ ∈ slitPlane ∧
      ‖Complex.log (Mfun k b kp ξ₁ ζ₁ ξ)‖ ≤ K / (1 + ξ.re ^ 2) := by
  obtain ⟨X, K₁, hX1, hK₁, hfar⟩ := h.far
  -- the open set on which everything is defined
  set U₀ : Set ℂ := {ξ : ℂ | H4 k b ξ₁ ξ * (ξ ^ 2 + 1) ≠ 0} with hU₀
  have hden_cont : Continuous fun ξ : ℂ => H4 k b ξ₁ ξ * (ξ ^ 2 + 1) :=
    h.H4_differentiable.continuous.mul (by fun_prop)
  have hU₀open : IsOpen U₀ := isOpen_ne_fun hden_cont continuous_const
  have hMcont : ContinuousOn (Mfun k b kp ξ₁ ζ₁) U₀ := by
    unfold Mfun
    exact h.G2_differentiable.continuous.continuousOn.div hden_cont.continuousOn fun ξ hξ => hξ
  set O : Set ℂ := U₀ ∩ Mfun k b kp ξ₁ ζ₁ ⁻¹' slitPlane with hO
  have hOopen : IsOpen O := hMcont.isOpen_inter_preimage hU₀open isOpen_slitPlane
  set Kset : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (-X) X with hKset
  have hKc : IsCompact Kset := isCompact_Icc.image continuous_ofReal
  have hKO : Kset ⊆ O := by
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨vh, hvh, eh⟩ := h.H4_real x
    obtain ⟨v, hv, ev⟩ := h.Mfun_real x
    refine ⟨?_, ?_⟩
    · show H4 k b ξ₁ (x : ℂ) * ((x : ℂ) ^ 2 + 1) ≠ 0
      rw [eh]
      have : ((vh : ℂ) * ((x : ℂ) ^ 2 + 1)) = ((vh * (x ^ 2 + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_ne_zero]
      exact (mul_neg_of_neg_of_pos hvh (by positivity)).ne
    · show Mfun k b kp ξ₁ ζ₁ (x : ℂ) ∈ slitPlane
      rw [ev]; exact ofReal_mem_slitPlane.mpr hv
  obtain ⟨δ, hδ, hδO⟩ := hKc.exists_cthickening_subset_open hOopen hKO
  set σ : ℝ := min δ (1 / 2) with hσ
  have hσ0 : 0 < σ := lt_min hδ (by norm_num)
  have hσδ : σ ≤ δ := min_le_left _ _
  have hσh : σ ≤ 1 / 2 := min_le_right _ _
  -- the compact rectangle
  set R : Set ℂ := Icc (-X) X ×ℂ Icc (-σ) σ with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRO : R ⊆ O := by
    intro ξ hξ
    apply hδO
    have hre : ξ.re ∈ Icc (-X) X := hξ.1
    have him : ξ.im ∈ Icc (-σ) σ := hξ.2
    refine mem_cthickening_of_dist_le ξ (ξ.re : ℂ) δ Kset ⟨ξ.re, hre, rfl⟩ ?_
    rw [Complex.dist_eq]
    have e : ξ - (ξ.re : ℂ) = (ξ.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨him.1, him.2⟩).trans hσδ
  have hlogc : ContinuousOn (fun ξ => Complex.log (Mfun k b kp ξ₁ ζ₁ ξ)) R :=
    (hMcont.mono fun ξ hξ => (hRO hξ).1).clog fun ξ hξ => (hRO hξ).2
  obtain ⟨B, hB⟩ := hRc.exists_bound_of_continuousOn hlogc
  have hB0 : 0 ≤ B := by
    have h0 : (0 : ℂ) ∈ R := by
      refine ⟨?_, ?_⟩
      · show (0 : ℂ).re ∈ Icc (-X) X
        simp; linarith
      · show (0 : ℂ).im ∈ Icc (-σ) σ
        simp; linarith
    exact (norm_nonneg _).trans (hB 0 h0)
  refine ⟨σ, max (B * (1 + X ^ 2)) (3 * K₁), hσ0, hσh, fun ξ him => ?_⟩
  by_cases hre : X ≤ |ξ.re|
  · obtain ⟨hH, hb1, hb2⟩ := hfar ξ (him.trans hσh) hre
    refine ⟨hH, ?_, ?_⟩
    · have : Mfun k b kp ξ₁ ζ₁ ξ = 1 + (Mfun k b kp ξ₁ ζ₁ ξ - 1) := by ring
      rw [this]
      exact mem_slitPlane_of_norm_lt_one (by linarith)
    · have hlog := Complex.norm_log_one_add_half_le_self hb2
      have e : (1 : ℂ) + (Mfun k b kp ξ₁ ζ₁ ξ - 1) = Mfun k b kp ξ₁ ζ₁ ξ := by ring
      rw [e] at hlog
      have hx2 : 1 ≤ ξ.re ^ 2 := by
        have : 1 ≤ |ξ.re| := hX1.trans hre
        rw [← sq_abs]; nlinarith
      have h1 : K₁ / ξ.re ^ 2 ≤ 2 * K₁ / (1 + ξ.re ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc ‖Complex.log (Mfun k b kp ξ₁ ζ₁ ξ)‖ ≤ 3 / 2 * ‖Mfun k b kp ξ₁ ζ₁ ξ - 1‖ := hlog
        _ ≤ 3 / 2 * (2 * K₁ / (1 + ξ.re ^ 2)) := by
            gcongr; exact hb1.trans h1
        _ = 3 * K₁ / (1 + ξ.re ^ 2) := by ring
        _ ≤ max (B * (1 + X ^ 2)) (3 * K₁) / (1 + ξ.re ^ 2) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hre' : |ξ.re| < X := not_le.mp hre
    have hξR : ξ ∈ R :=
      ⟨⟨(abs_lt.mp hre').1.le, (abs_lt.mp hre').2.le⟩, ⟨(abs_le.mp him).1, (abs_le.mp him).2⟩⟩
    have hξO := hRO hξR
    refine ⟨fun h0 => hξO.1 (by rw [h0, zero_mul]), hξO.2, ?_⟩
    have hx2 : ξ.re ^ 2 ≤ X ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre'.le 2
    calc ‖Complex.log (Mfun k b kp ξ₁ ζ₁ ξ)‖ ≤ B := hB ξ hξR
      _ ≤ B * (1 + X ^ 2) / (1 + ξ.re ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ max (B * (1 + X ^ 2)) (3 * K₁) / (1 + ξ.re ^ 2) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

end data

end LatticeFracture

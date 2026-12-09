/-
# The reduced kernel on the real axis, without cancellation

With `s = t²`, `a = ξ₁²`, `c = ζ₁²`, `q = -β²`, `G(s) = 2k(1 - cos √s)/s` and
`Ψ(s) = (s - a)/(b - G(s))`:

* `KernelData.Gf0_a`, `Gf0_c`, `Gf0_q`: the three root relations `G(a) = b`,
  `c (b - G(c)) = k_p`, `β² (G(-β²) - b) = k_p`;
* `KernelData.Phi0_pos`: `Φ = (b - G(s))/(s - a) > 0` for every real `s`;
* `KernelData.H4_eq`: `H4(t) = -Φ(t²)`;
* `KernelData.Ered_eq`: **`E(t) = 1 - k_p Ψ[t², ζ₁², -β²]`** for every real `t`.

The last identity expresses `E - 1` as `k_p` times a second divided difference of the smooth
function `Ψ`: there is no cancellation left, and the bound is uniform in the crack speed.
-/
import LatticeFracture.WienerHopf.SoftPsi
import LatticeFracture.WienerHopf.WeakFactor
import LatticeFracture.WienerHopf.SoftBounds

namespace LatticeFracture

open Set

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- Two continuous functions on the line which agree off a finite set agree everywhere. -/
theorem eq_of_eq_off_finite {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {F : Set ℝ}
    (hF : F.Finite) (h : ∀ t, t ∉ F → f t = g t) (t : ℝ) : f t = g t := by
  have hd : Dense (univ \ F : Set ℝ) := dense_univ.diff_finite hF
  have := Continuous.ext_on hd hf hg (fun t ht => h t ht.2)
  exact congrFun this t

section data

variable (h : KernelData k b kp ξ₁ ζ₁)
include h

theorem KernelData.Gf0_a : Gf0 k (ξ₁ ^ 2) = b := by
  have e := Gf0_sq k ξ₁
  have r := h.free_root
  have hne : ξ₁ ^ 2 ≠ 0 := pow_ne_zero 2 h.hξ.ne'
  have : ξ₁ ^ 2 * Gf0 k (ξ₁ ^ 2) = ξ₁ ^ 2 * b := by linarith
  exact mul_left_cancel₀ hne this

theorem KernelData.Gf0_c : ζ₁ ^ 2 * (b - Gf0 k (ζ₁ ^ 2)) = kp := by
  have e := Gf0_sq k ζ₁
  have r := h.bond_root
  linear_combination -e - r

omit h in
theorem Gf0_q (hroot : kp = 2 * k * (Real.cosh β - 1) - b * β ^ 2) :
    β ^ 2 * (Gf0 k (-β ^ 2) - b) = kp := by
  have e := Gf0_neg_sq k β
  linear_combination e - hroot

theorem KernelData.Phi0_mul' (s : ℝ) : Phi0 k (ξ₁ ^ 2) s * (s - ξ₁ ^ 2) = b - Gf0 k s := by
  rw [Phi0_mul, h.Gf0_a]

theorem KernelData.Gf1_a_neg : Gf1 k (ξ₁ ^ 2) < 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ξ₁) ξ₁ := by simpa using hasDerivAt_pow 2 ξ₁
  have h2 := HasDerivAt.comp (h₂ := Gf0 k) (h := fun t : ℝ => t ^ 2) ξ₁
    (Gf0_hasDerivAt k (ξ₁ ^ 2)) h1
  have h3 : HasDerivAt (fun t : ℝ => t ^ 2 * Gf0 k (t ^ 2))
      (2 * ξ₁ * Gf0 k (ξ₁ ^ 2) + ξ₁ ^ 2 * (Gf1 k (ξ₁ ^ 2) * (2 * ξ₁))) ξ₁ := h1.fun_mul h2
  have e : (fun t : ℝ => t ^ 2 * Gf0 k (t ^ 2)) = fun t => 2 * k * (1 - Real.cos t) := by
    funext t; exact Gf0_sq k t
  rw [e] at h3
  have h4 : HasDerivAt (fun t : ℝ => 2 * k * (1 - Real.cos t)) (2 * k * Real.sin ξ₁) ξ₁ := by
    have := ((Real.hasDerivAt_cos ξ₁).const_sub 1).const_mul (2 * k)
    exact this.congr_deriv (by ring)
  have h5 := h3.unique h4
  rw [h.Gf0_a] at h5
  have h6 := h.free_deriv
  have h7 : 2 * ξ₁ ^ 3 * Gf1 k (ξ₁ ^ 2) < 0 := by nlinarith
  have h8 : 0 < 2 * ξ₁ ^ 3 := by have := h.hξ; positivity
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg h8.le hc]

/-- `Φ > 0` on the whole real line. -/
theorem KernelData.Phi0_pos (s : ℝ) : 0 < Phi0 k (ξ₁ ^ 2) s := by
  have hm := h.Phi0_mul' s
  have hξ := h.hξ
  rcases lt_trichotomy s (ξ₁ ^ 2) with hs | hs | hs
  · -- `s < a`: `G(s) > b`
    have hG : b < Gf0 k s := by
      rcases le_or_gt s 0 with h0 | h0
      · have := Gf0_ge_of_nonpos h.hk.le h0
        linarith [h.hbk]
      · have ht0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr h0
        have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt h0.le
        have ht1 : Real.sqrt s < ξ₁ := by
          rw [← Real.sqrt_sq hξ.le]
          exact Real.sqrt_lt_sqrt h0.le hs
        have hp := h.free_pos _ ht0 ht1
        have e := Gf0_sq k (Real.sqrt s)
        rw [hsq] at e hp
        by_contra hc
        push_neg at hc
        nlinarith [mul_le_mul_of_nonneg_left hc h0.le]
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr hs.le)]
  · rw [hs]
    unfold Phi0
    rw [slopeInt_self]
    have := h.Gf1_a_neg
    simp only [Nat.cast_zero, zero_add, div_one]
    linarith
  · have h0 : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt h0.le
    have ht1 : ξ₁ < Real.sqrt s := by
      rw [← Real.sqrt_sq hξ.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hs
    have hp := h.free_neg _ ht1
    have e := Gf0_sq k (Real.sqrt s)
    rw [hsq] at e hp
    have hG : Gf0 k s < b := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_le_mul_of_nonneg_left hc h0.le]
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr hs.le), sub_pos.mpr hs,
      mul_nonpos_of_nonpos_of_nonneg hc (sub_pos.mpr hs).le]

/-- `c (c - a) Φ(c) = k_p`. -/
theorem KernelData.Phi0_c : ζ₁ ^ 2 * (ζ₁ ^ 2 - ξ₁ ^ 2) * Phi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) = kp := by
  have e := h.Phi0_mul' (ζ₁ ^ 2)
  have e2 := h.Gf0_c
  linear_combination ζ₁ ^ 2 * e + e2

/-- `q (q - a) Φ(q) = k_p` at `q = -β²`. -/
theorem KernelData.Phi0_q (hroot : kp = 2 * k * (Real.cosh β - 1) - b * β ^ 2) :
    -β ^ 2 * (-β ^ 2 - ξ₁ ^ 2) * Phi0 k (ξ₁ ^ 2) (-β ^ 2) = kp := by
  have e := h.Phi0_mul' (-β ^ 2)
  have e2 := Gf0_q (k := k) (b := b) hroot
  linear_combination -β ^ 2 * e + e2

/-- On the real axis `H4(t) = -Φ(t²)`. -/
theorem KernelData.H4_eq (t : ℝ) :
    H4 k b ξ₁ (t : ℂ) = ((-Phi0 k (ξ₁ ^ 2) (t ^ 2) : ℝ) : ℂ) := by
  have hf : Continuous fun t : ℝ => H4 k b ξ₁ (t : ℂ) :=
    h.H4_differentiable.continuous.comp Complex.continuous_ofReal
  have hg : Continuous fun t : ℝ => ((-Phi0 k (ξ₁ ^ 2) (t ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (((Phi0_continuous k (ξ₁ ^ 2)).comp (continuous_pow 2)).neg)
  refine eq_of_eq_off_finite hf hg (F := {0, ξ₁, -ξ₁}) (Set.toFinite _) ?_ t
  intro t ht
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
  obtain ⟨h0, h1, h2⟩ := ht
  have hne : t ^ 2 * (t ^ 2 - ξ₁ ^ 2) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 h0) ?_
    intro hc
    have : t ^ 2 = ξ₁ ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with r | r
    · exact h1 r
    · exact h2 r
  have e1 := h.hC_factor (t : ℂ)
  rw [hC_ofReal] at e1
  have e2 := Gf0_sq k t
  have e3 := h.Phi0_mul' (t ^ 2)
  have e4 : (2 * k * (1 - Real.cos t) - b * t ^ 2 : ℝ)
      = t ^ 2 * (t ^ 2 - ξ₁ ^ 2) * (-Phi0 k (ξ₁ ^ 2) (t ^ 2)) := by
    linear_combination -e2 + t ^ 2 * e3
  rw [e4] at e1
  have hneC : ((t ^ 2 * (t ^ 2 - ξ₁ ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  apply mul_left_cancel₀ hneC
  rw [← Complex.ofReal_mul, e1]; push_cast; ring

end data

/-- The imaginary roots `±iβ` divide the bonded symbol (no smallness needed). -/
theorem KernelData.G3_factor (h : KernelData k b kp ξ₁ ζ₁) (hβ : 0 < β)
    (hroot : kp = 2 * k * (Real.cosh β - 1) - b * β ^ 2) :
    Differentiable ℂ (G3 k b kp ζ₁ β) ∧
      ∀ ξ, G2 k b kp ζ₁ ξ = (ξ ^ 2 + (β : ℂ) ^ 2) * G3 k b kp ζ₁ β ξ := by
  open Complex in
  have hg : ∀ s : ℂ, s = β * I ∨ s = -(β * I) → G2 k b kp ζ₁ s = 0 := by
    intro s hs
    have hcos : Complex.cos s = (Real.cosh β : ℂ) := by
      rcases hs with rfl | rfl
      · rw [Complex.cos_mul_I, Complex.ofReal_cosh]
      · rw [Complex.cos_neg, Complex.cos_mul_I, Complex.ofReal_cosh]
    have hsq : s ^ 2 = -(β : ℂ) ^ 2 := by
      rcases hs with rfl | rfl
      · rw [mul_pow, I_sq]; ring
      · rw [neg_sq, mul_pow, I_sq]; ring
    have hg0 : gC k b kp s = 0 := by
      unfold gC hC
      rw [hcos, hsq]
      have e : ((kp : ℝ) : ℂ) = ((2 * k * (Real.cosh β - 1) - b * β ^ 2 : ℝ) : ℂ) := by
        rw [← hroot]
      rw [e]; push_cast; ring
    have hf := h.gC_factor s
    rw [hg0, hsq] at hf
    have hne : -(β : ℂ) ^ 2 - (ζ₁ : ℂ) ^ 2 ≠ 0 := by
      have e : (-(β : ℂ) ^ 2 - (ζ₁ : ℂ) ^ 2) = ((-(β ^ 2) - ζ₁ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      have : -(β ^ 2) - ζ₁ ^ 2 ≠ 0 := by nlinarith [h.hζ, sq_nonneg β]
      exact_mod_cast this
    exact (mul_eq_zero.mp hf.symm).resolve_left hne
  have hβI : (β : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hβ.ne') Complex.I_ne_zero
  obtain ⟨hd, hfac⟩ := factor_pair h.G2_differentiable hβI (hg _ (Or.inl rfl))
    (hg _ (Or.inr rfl))
  refine ⟨hd, fun ξ => ?_⟩
  rw [hfac ξ]
  unfold G3
  have : ((β : ℂ) * Complex.I) ^ 2 = -(β : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  rw [this]; ring

section ident

variable (h : KernelData k b kp ξ₁ ζ₁) (hβ : 0 < β)
  (hroot : kp = 2 * k * (Real.cosh β - 1) - b * β ^ 2)
include h hβ hroot

omit hβ in
/-- `k_p Ψ[c, q] = c + q - a`. -/
theorem KernelData.Dt0_c :
    kp * Dt0 k (ξ₁ ^ 2) (-β ^ 2) (ζ₁ ^ 2) = ζ₁ ^ 2 - β ^ 2 - ξ₁ ^ 2 := by
  have hpos := h.Phi0_pos
  have e3 := Dt0_mul hpos (q := -β ^ 2) (ζ₁ ^ 2)
  have e5 := h.Phi0_c
  have e6 := h.Phi0_q hroot
  have p1 : Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) * Phi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) = 1 := by
    unfold Psi0; field_simp [(hpos _).ne']
  have p2 : Psi0 k (ξ₁ ^ 2) (-β ^ 2) * Phi0 k (ξ₁ ^ 2) (-β ^ 2) = 1 := by
    unfold Psi0; field_simp [(hpos _).ne']
  have c1 : kp * Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) = ζ₁ ^ 2 * (ζ₁ ^ 2 - ξ₁ ^ 2) := by
    linear_combination (-Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2)) * e5 + ζ₁ ^ 2 * (ζ₁ ^ 2 - ξ₁ ^ 2) * p1
  have c2 : kp * Psi0 k (ξ₁ ^ 2) (-β ^ 2) = -β ^ 2 * (-β ^ 2 - ξ₁ ^ 2) := by
    linear_combination (-Psi0 k (ξ₁ ^ 2) (-β ^ 2)) * e6 + -β ^ 2 * (-β ^ 2 - ξ₁ ^ 2) * p2
  have hne : ζ₁ ^ 2 - -β ^ 2 ≠ 0 := by
    have := h.hζ
    have : 0 < ζ₁ ^ 2 := by positivity
    nlinarith [sq_nonneg β]
  apply mul_right_cancel₀ hne
  linear_combination kp * e3 + c1 - c2

/-- The real identity behind `E = 1 - k_p Ψ[s, c, q]`. -/
theorem KernelData.kernel_real (s : ℝ) :
    (1 - kp * Tf0 k (ξ₁ ^ 2) (-β ^ 2) (ζ₁ ^ 2) s) * ((s - ζ₁ ^ 2) * (s + β ^ 2))
        * Phi0 k (ξ₁ ^ 2) s
      = s * (s - ξ₁ ^ 2) * Phi0 k (ξ₁ ^ 2) s - kp := by
  have hpos := h.Phi0_pos
  have e1 := Tf0_mul hpos (q := -β ^ 2) (c := ζ₁ ^ 2) s
  have e2 := Dt0_mul hpos (q := -β ^ 2) s
  have e4 : Psi0 k (ξ₁ ^ 2) s * Phi0 k (ξ₁ ^ 2) s = 1 := by
    unfold Psi0; field_simp [(hpos _).ne']
  have e6 := h.Phi0_q hroot
  have p2 : Psi0 k (ξ₁ ^ 2) (-β ^ 2) * Phi0 k (ξ₁ ^ 2) (-β ^ 2) = 1 := by
    unfold Psi0; field_simp [(hpos _).ne']
  have c2 : kp * Psi0 k (ξ₁ ^ 2) (-β ^ 2) = -β ^ 2 * (-β ^ 2 - ξ₁ ^ 2) := by
    linear_combination (-Psi0 k (ξ₁ ^ 2) (-β ^ 2)) * e6 + -β ^ 2 * (-β ^ 2 - ξ₁ ^ 2) * p2
  have e7 := h.Dt0_c hroot
  have hx : kp * Tf0 k (ξ₁ ^ 2) (-β ^ 2) (ζ₁ ^ 2) s * (s - ζ₁ ^ 2) * (s - -β ^ 2)
      = kp * Psi0 k (ξ₁ ^ 2) s - -β ^ 2 * (-β ^ 2 - ξ₁ ^ 2)
        - (ζ₁ ^ 2 - β ^ 2 - ξ₁ ^ 2) * (s - -β ^ 2) := by
    linear_combination (kp * (s - -β ^ 2)) * e1 + kp * e2 - c2 - (s - -β ^ 2) * e7
  linear_combination (-Phi0 k (ξ₁ ^ 2) s) * hx + (-kp) * e4

/-- On the real axis `G3(t) = -(1 - k_p Ψ[t², c, q]) Φ(t²)`. -/
theorem KernelData.G3_eq (t : ℝ) :
    G3 k b kp ζ₁ β (t : ℂ) = ((-((1 - kp * Tf0 k (ξ₁ ^ 2) (-β ^ 2) (ζ₁ ^ 2) (t ^ 2))
      * Phi0 k (ξ₁ ^ 2) (t ^ 2)) : ℝ) : ℂ) := by
  have hpos := h.Phi0_pos
  have hG := h.G3_factor hβ hroot
  have hf : Continuous fun t : ℝ => G3 k b kp ζ₁ β (t : ℂ) :=
    hG.1.continuous.comp Complex.continuous_ofReal
  have hg : Continuous fun t : ℝ => ((-((1 - kp * Tf0 k (ξ₁ ^ 2) (-β ^ 2) (ζ₁ ^ 2) (t ^ 2))
      * Phi0 k (ξ₁ ^ 2) (t ^ 2)) : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.comp ?_
    have hT : Continuous fun t : ℝ => Tf0 k (ξ₁ ^ 2) (-β ^ 2) (ζ₁ ^ 2) (t ^ 2) :=
      (Tf0_continuous hpos).comp (continuous_pow 2)
    have hP : Continuous fun t : ℝ => Phi0 k (ξ₁ ^ 2) (t ^ 2) :=
      (Phi0_continuous k (ξ₁ ^ 2)).comp (continuous_pow 2)
    exact (((continuous_const.sub (continuous_const.mul hT))).mul hP).neg
  refine eq_of_eq_off_finite hf hg (F := {ζ₁, -ζ₁}) (Set.toFinite _) ?_ t
  intro t ht
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
  obtain ⟨h1, h2⟩ := ht
  have hne : (t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2) ≠ 0 := by
    refine mul_ne_zero ?_ (by positivity)
    intro hc
    have : t ^ 2 = ζ₁ ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with r | r
    · exact h1 r
    · exact h2 r
  have e1 := h.gC_factor (t : ℂ)
  rw [hG.2 (t : ℂ)] at e1
  have e0 : gC k b kp (t : ℂ) = (kp : ℂ) + hC k b (t : ℂ) := rfl
  rw [e0, hC_ofReal] at e1
  have e2 := Gf0_sq k t
  have e3 := h.Phi0_mul' (t ^ 2)
  have e5 := h.kernel_real hβ hroot (t ^ 2)
  have e4 : kp + (2 * k * (1 - Real.cos t) - b * t ^ 2 : ℝ)
      = (t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2) * (-((1 - kp * Tf0 k (ξ₁ ^ 2) (-β ^ 2) (ζ₁ ^ 2) (t ^ 2))
        * Phi0 k (ξ₁ ^ 2) (t ^ 2))) := by
    linear_combination -e2 + t ^ 2 * e3 + e5
  have hneC : (((t ^ 2 - ζ₁ ^ 2) * (t ^ 2 + β ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  apply mul_left_cancel₀ hneC
  rw [← Complex.ofReal_mul, ← e4, Complex.ofReal_add, e1]; push_cast; ring

/-- **The reduced kernel on the real axis**: `E(t) = 1 - k_p Ψ[t², ζ₁², -β²]`. -/
theorem KernelData.Ered_eq (t : ℝ) :
    Ered k b kp ξ₁ ζ₁ β (t : ℂ)
      = ((1 - kp * Tf0 k (ξ₁ ^ 2) (-β ^ 2) (ζ₁ ^ 2) (t ^ 2) : ℝ) : ℂ) := by
  unfold Ered
  rw [h.G3_eq hβ hroot, h.H4_eq]
  have hne : ((-Phi0 k (ξ₁ ^ 2) (t ^ 2) : ℝ) : ℂ) ≠ 0 := by
    have := h.Phi0_pos (t ^ 2)
    exact_mod_cast (neg_neg_of_pos this).ne
  rw [div_eq_iff hne]
  push_cast; ring

end ident

end LatticeFracture

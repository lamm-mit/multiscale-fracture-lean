/-
# Weak pinning: the roots of the bonded symbol for small `k_p`

Real-variable facts used for the weak-pinning analysis, with constants that do not depend on
`k_p`:

* `zeta_close`: the real root `ζ₁` of the bonded symbol lies within `c · k_p` of the root
  `ξ₁` of the free symbol.
* `exists_beta`: the bonded symbol has an imaginary root `iβ`, with `β² ≤ k_p / (k - b)`.
-/
import LatticeFracture.WienerHopf.Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace LatticeFracture

open Set Filter Topology

variable {k b kp ξ₁ ζ₁ : ℝ}

/-- `cosh x - 1 ≥ x² / 2`. -/
theorem half_sq_le_cosh_sub_one (x : ℝ) : x ^ 2 / 2 ≤ Real.cosh x - 1 := by
  have h1 : Real.cosh x = 2 * Real.sinh (x / 2) ^ 2 + 1 := by
    have := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, Real.cosh_sq] at this
    linarith
  have h2 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    apply sq_le_sq.mpr
    rcases le_total 0 (x / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
      exact Real.self_le_sinh_iff.mpr h
    · have h' : 0 ≤ -(x / 2) := by linarith
      rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h), ← Real.sinh_neg]
      exact Real.self_le_sinh_iff.mpr h'
  nlinarith

/-- The real root of the bonded symbol is within `c · k_p` of the root of the free symbol,
with `c` and the threshold independent of `k_p`. -/
theorem zeta_close (hξ : 0 < ξ₁)
    (free_neg : ∀ x : ℝ, ξ₁ < x → 2 * k * (1 - Real.cos x) - b * x ^ 2 < 0)
    (free_root : 2 * k * (1 - Real.cos ξ₁) - b * ξ₁ ^ 2 = 0)
    (free_deriv : 2 * k * Real.sin ξ₁ - 2 * b * ξ₁ < 0) :
    ∃ c kp₂ : ℝ, 0 < c ∧ 0 < kp₂ ∧ ∀ kp ζ₁ : ℝ, KernelData k b kp ξ₁ ζ₁ → kp < kp₂ →
      ξ₁ < ζ₁ ∧ ζ₁ ≤ ξ₁ + 1 ∧ ζ₁ - ξ₁ ≤ c * kp := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun x => 2 * k * (1 - Real.cos x) - b * x ^ 2 := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : ℝ → ℝ, f' = fun x => 2 * k * Real.sin x - 2 * b * x := ⟨_, rfl⟩
  have hder : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    rw [hf, hf']
    have h1 : HasDerivAt (fun x : ℝ => 2 * k * (1 - Real.cos x)) (2 * k * Real.sin x) x := by
      have := ((Real.hasDerivAt_cos x).const_sub 1).const_mul (2 * k)
      simpa using this
    have h2 : HasDerivAt (fun x : ℝ => b * x ^ 2) (2 * b * x) x := by
      have := ((hasDerivAt_id x).pow 2).const_mul b
      refine this.congr_deriv ?_
      simp; ring
    exact h1.sub h2
  have hf'c : Continuous f' := by rw [hf']; fun_prop
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = -(f' ξ₁) / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd, hf']; beta_reduce; linarith
  have hev : ∀ᶠ x in 𝓝 ξ₁, f' x < -d :=
    hf'c.continuousAt.eventually (gt_mem_nhds (by rw [hd]; linarith))
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (ρ₀ / 2) 1 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; exact lt_min (by linarith) one_pos
  have hρle : ρ ≤ 1 := by rw [hρ]; exact min_le_right _ _
  have hρlt : ρ < ρ₀ := by
    rw [hρ]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hloc : ∀ x, ξ₁ ≤ x → x ≤ ξ₁ + ρ → f' x ≤ -d := by
    intro x h1 h2
    refine (hball ?_).le
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have hfneg : f (ξ₁ + ρ) < 0 := by
    rw [hf]; exact free_neg _ (by linarith)
  refine ⟨1 / d, -f (ξ₁ + ρ), by positivity, by linarith, fun kp ζ₁ h hkp => ?_⟩
  have hg1 : kp + f ξ₁ = kp := by rw [hf]; beta_reduce; rw [free_root, add_zero]
  have h1 : ξ₁ < ζ₁ := by
    by_contra hcon
    rcases (not_lt.mp hcon).eq_or_lt with heq | hlt
    · have := h.bond_root
      rw [heq] at this
      have h2 : kp + f ξ₁ = 0 := by rw [hf]; exact this
      linarith [h.hkp]
    · have := h.bond_neg ξ₁ hlt
      have h2 : kp + f ξ₁ < 0 := by rw [hf]; exact this
      linarith [h.hkp]
  have h2 : ζ₁ < ξ₁ + ρ := by
    by_contra hcon
    have hg : kp + f (ξ₁ + ρ) < 0 := by linarith
    rcases (not_lt.mp hcon).eq_or_lt with heq | hlt
    · have := h.bond_root
      rw [← heq] at this
      have h3 : kp + f (ξ₁ + ρ) = 0 := by rw [hf]; exact this
      linarith
    · have := h.bond_pos (ξ₁ + ρ) (by linarith) hlt
      have h3 : 0 < kp + f (ξ₁ + ρ) := by rw [hf]; exact this
      linarith
  refine ⟨h1, by linarith, ?_⟩
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hmv := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc ξ₁ ζ₁) hfc.continuousOn
    (fun x _ => (hder x).differentiableAt.differentiableWithinAt) (C := -d)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hder x).deriv]
      exact hloc x hx.1.le (by linarith [hx.2]))
    ξ₁ (left_mem_Icc.mpr h1.le) ζ₁ (right_mem_Icc.mpr h1.le) h1.le
  have hfζ : f ζ₁ = -kp := by
    have := h.bond_root
    rw [hf]; beta_reduce; linarith
  have hfξ : f ξ₁ = 0 := by rw [hf]; exact free_root
  rw [hfζ, hfξ] at hmv
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hd0]
  nlinarith

/-- The bonded symbol has an imaginary root `iβ`: `k_p = 2k(cosh β - 1) - b β²`, with
`0 < β` and `β² ≤ k_p / (k - b)`. -/
theorem exists_beta (hk : 0 < k) (hbk : b < k) (hkp : 0 < kp) :
    ∃ β : ℝ, 0 < β ∧ β ^ 2 ≤ kp / (k - b) ∧ kp = 2 * k * (Real.cosh β - 1) - b * β ^ 2 := by
  have hkb : 0 < k - b := by linarith
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun x => 2 * k * (Real.cosh x - 1) - b * x ^ 2 := ⟨_, rfl⟩
  have hφc : Continuous φ := by rw [hφ]; fun_prop
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.sqrt (kp / (k - b)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact Real.sqrt_nonneg _
  have hB2 : B ^ 2 = kp / (k - b) := by rw [hB]; exact Real.sq_sqrt (by positivity)
  have hφ0 : φ 0 = 0 := by rw [hφ]; simp
  have hφB : kp ≤ φ B := by
    rw [hφ]; beta_reduce
    have h1 := half_sq_le_cosh_sub_one B
    have h2 : kp = (k - b) * B ^ 2 := by rw [hB2]; field_simp
    nlinarith
  obtain ⟨β, hβmem, hβ⟩ := intermediate_value_Icc hB0 hφc.continuousOn
    (show kp ∈ Icc (φ 0) (φ B) from ⟨by rw [hφ0]; exact hkp.le, hφB⟩)
  have hβ0 : 0 < β := by
    rcases hβmem.1.eq_or_lt with h | h
    · rw [← h, hφ0] at hβ; linarith
    · exact h
  refine ⟨β, hβ0, ?_, ?_⟩
  · rw [← hB2]
    exact pow_le_pow_left₀ hβmem.1 hβmem.2 2
  · rw [hφ] at hβ; exact hβ.symm

end LatticeFracture

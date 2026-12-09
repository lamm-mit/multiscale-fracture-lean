/-
# Shifting the inversion contour across the real poles

Generic tools for the wake behind the crack tip:

* `strip_shift`: for `Ψ` analytic on a closed strip with a `K/(1+x²)` bound the inverse
  transform can be taken on the upper edge, where it is exponentially small for `η → -∞`;
* `pole_split`: a quotient `N(ξ) / (ξ² (ξ² - c²))` is an analytic function plus four explicit
  pole terms;
* `strip_bound_of_far`: a continuous function on a strip with cubic decay far away is bounded
  by `K/(1+x²)`, also after multiplication by `1 + ‖ξ‖`.
-/
import LatticeFracture.WienerHopf.WakeInv

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Contour shift from the lower to the upper edge of a strip. -/
theorem strip_shift {Ψ : ℂ → ℂ} {τ K : ℝ} (hτ : 0 < τ)
    (hd : ∀ ξ : ℂ, |ξ.im| ≤ τ → DifferentiableAt ℂ Ψ ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ τ → ‖Ψ ξ‖ ≤ K / (1 + ξ.re ^ 2)) :
    LineBdd Ψ (-τ) K ∧ ∀ η : ℝ, invT Ψ (-τ) η = invT Ψ τ η ∧
      ‖invT Ψ τ η‖ ≤ K / 2 * Real.exp (τ * η) := by
  have hl : ∀ y : ℝ, |y| ≤ τ → LineBdd Ψ y K := by
    intro y hy
    refine ⟨line_continuous fun ξ hξ => hd ξ (by rw [hξ]; exact hy), fun x => ?_⟩
    have := hb ((x : ℂ) + (y : ℂ) * I) (by rw [line_im]; exact hy)
    rwa [line_re] at this
  have hm : |(-τ)| ≤ τ := by rw [abs_neg, abs_of_pos hτ]
  have hp : |τ| ≤ τ := by rw [abs_of_pos hτ]
  refine ⟨hl _ hm, fun η => ⟨?_, invT_norm_le (hl _ hp) η⟩⟩
  rw [invT_eq_lineInt, invT_eq_lineInt]
  refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
  have hK : 0 ≤ K := (hl _ hp).nonneg
  refine lineInt_eq (K := K * Real.exp (τ * |η|)) (by linarith) (fun ξ h1 h2 => ?_)
    (fun ξ h1 h2 => ?_)
  · exact (hd ξ (abs_le.mpr ⟨h1, h2⟩)).mul (by fun_prop)
  · have hξ : |ξ.im| ≤ τ := abs_le.mpr ⟨h1, h2⟩
    rw [norm_mul, norm_cexp_neg_I_mul, mul_div_right_comm]
    have he : Real.exp (ξ.im * η) ≤ Real.exp (τ * |η|) := by
      apply Real.exp_le_exp.mpr
      calc ξ.im * η ≤ |ξ.im * η| := le_abs_self _
        _ = |ξ.im| * |η| := abs_mul _ _
        _ ≤ τ * |η| := mul_le_mul_of_nonneg_right hξ (abs_nonneg _)
    exact mul_le_mul (hb ξ hξ) he (Real.exp_nonneg _) (by positivity)

/-- **Splitting off the poles.**  For `N` analytic on an open set containing `0`, `c`, `-c`
(`c ≠ 0`), the quotient `N(ξ) / (ξ² (ξ² - c²))` is an analytic function plus a double pole
at `0` and simple poles at `0`, `c`, `-c`, with the displayed coefficients. -/
theorem pole_split {N : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hN : DifferentiableOn ℂ N S)
    {c : ℂ} (hc : c ≠ 0) (h0 : (0 : ℂ) ∈ S) (h1 : c ∈ S) (h2 : -c ∈ S) :
    ∃ (Ω : ℂ → ℂ) (α₁ : ℂ), DifferentiableOn ℂ Ω S ∧ ∀ ξ : ℂ, ξ ≠ 0 → ξ ≠ c → ξ ≠ -c →
      N ξ / (ξ ^ 2 * (ξ ^ 2 - c ^ 2)) = Ω ξ + (-(N 0) / c ^ 2) / ξ ^ 2 + α₁ / ξ
        + (N c / (2 * c ^ 3)) / (ξ - c) + (-(N (-c)) / (2 * c ^ 3)) / (ξ + c) := by
  set a : ℂ := -(N 0) / c ^ 2 with ha
  set α₁ : ℂ := -(dslope N 0 0) / c ^ 2 with hα
  set β₁ : ℂ := N c / (2 * c ^ 3) with hβ₁
  set β₂ : ℂ := -(N (-c)) / (2 * c ^ 3) with hβ₂
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc3 : (2 : ℂ) * c ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hc)
  set Q : ℂ → ℂ := fun ξ => a * ξ + α₁ * (ξ ^ 2 - c ^ 2) + β₁ * ξ * (ξ + c) + β₂ * ξ * (ξ - c)
    with hQ
  set g1 : ℂ → ℂ := fun ξ => dslope N 0 ξ - Q ξ with hg1
  set g2 : ℂ → ℂ := dslope g1 0 with hg2
  set g3 : ℂ → ℂ := dslope g2 c with hg3
  set Ω : ℂ → ℂ := dslope g3 (-c) with hΩ
  have hQd : Differentiable ℂ Q := by rw [hQ]; fun_prop
  have d0 : DifferentiableOn ℂ (dslope N 0) S :=
    (Complex.differentiableOn_dslope (hS.mem_nhds h0)).mpr hN
  have d1 : DifferentiableOn ℂ g1 S := d0.sub hQd.differentiableOn
  have d2 : DifferentiableOn ℂ g2 S := (Complex.differentiableOn_dslope (hS.mem_nhds h0)).mpr d1
  have d3 : DifferentiableOn ℂ g3 S := (Complex.differentiableOn_dslope (hS.mem_nhds h1)).mpr d2
  have d4 : DifferentiableOn ℂ Ω S := (Complex.differentiableOn_dslope (hS.mem_nhds h2)).mpr d3
  -- the chain of divisions
  have e0 : ∀ ξ, ξ * dslope N 0 ξ = N ξ - N 0 := by
    intro ξ; have := mul_dslope N 0 ξ; rwa [sub_zero] at this
  have g10 : g1 0 = 0 := by
    have hαc : α₁ * c ^ 2 = -(dslope N 0 0) := by rw [hα]; field_simp
    show dslope N 0 0 - (a * 0 + α₁ * ((0 : ℂ) ^ 2 - c ^ 2) + β₁ * 0 * (0 + c)
      + β₂ * 0 * (0 - c)) = 0
    linear_combination hαc
  have e1 : ∀ ξ, ξ * g2 ξ = g1 ξ := by
    intro ξ; have := mul_dslope g1 0 ξ; rwa [sub_zero, g10, sub_zero] at this
  -- `N - P₃ = ξ² g2`
  have key : ∀ ξ, ξ ^ 2 * g2 ξ = N ξ - (a * (ξ ^ 2 - c ^ 2) + α₁ * ξ * (ξ ^ 2 - c ^ 2)
      + β₁ * ξ ^ 2 * (ξ + c) + β₂ * ξ ^ 2 * (ξ - c)) := by
    intro ξ
    have h := e1 ξ
    have h' := e0 ξ
    have hN0 : N 0 = -(a * c ^ 2) := by rw [ha]; field_simp
    have : g1 ξ = dslope N 0 ξ - Q ξ := rfl
    rw [this, hQ] at h; beta_reduce at h
    linear_combination ξ * h + h' - hN0
  have g2c : g2 c = 0 := by
    have h := key c
    have : N c = β₁ * (2 * c ^ 3) := by rw [hβ₁]; field_simp
    have h3 : c ^ 2 * g2 c = 0 := by rw [h, this]; ring
    exact (mul_eq_zero.mp h3).resolve_left hc2
  have e2 : ∀ ξ, (ξ - c) * g3 ξ = g2 ξ := by
    intro ξ; have := mul_dslope g2 c ξ; rwa [g2c, sub_zero] at this
  have g3c : g3 (-c) = 0 := by
    have h := key (-c)
    have : N (-c) = -(β₂ * (2 * c ^ 3)) := by rw [hβ₂]; field_simp
    have h3 : (-c) ^ 2 * g2 (-c) = 0 := by rw [h, this]; ring
    have h4 : g2 (-c) = 0 := (mul_eq_zero.mp h3).resolve_left (by rw [neg_sq]; exact hc2)
    have h5 := e2 (-c)
    rw [h4] at h5
    have hne : (-c - c) ≠ 0 := by
      intro h
      apply hc
      have : -(2 : ℂ) * c = 0 := by linear_combination h
      simpa using this
    exact (mul_eq_zero.mp h5).resolve_left hne
  have e3 : ∀ ξ, (ξ + c) * Ω ξ = g3 ξ := by
    intro ξ; have := mul_dslope g3 (-c) ξ; rwa [g3c, sub_zero, sub_neg_eq_add] at this
  refine ⟨Ω, α₁, d4, fun ξ hξ0 hξc hξc' => ?_⟩
  have n1 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ0
  have n2 : ξ - c ≠ 0 := sub_ne_zero.mpr hξc
  have n3 : ξ + c ≠ 0 := by
    intro h; exact hξc' (eq_neg_of_add_eq_zero_left h)
  have n4 : ξ ^ 2 - c ^ 2 ≠ 0 := by
    have : ξ ^ 2 - c ^ 2 = (ξ - c) * (ξ + c) := by ring
    rw [this]; exact mul_ne_zero n2 n3
  have hfull : N ξ = ξ ^ 2 * (ξ - c) * (ξ + c) * Ω ξ + (a * (ξ ^ 2 - c ^ 2)
      + α₁ * ξ * (ξ ^ 2 - c ^ 2) + β₁ * ξ ^ 2 * (ξ + c) + β₂ * ξ ^ 2 * (ξ - c)) := by
    have := key ξ
    rw [← e2 ξ, ← e3 ξ] at this
    linear_combination -this
  rw [hfull]
  field_simp
  ring

/-- A function continuous on a strip and with cubic decay in the far field is bounded by
`K / (1 + x²)` on the strip, even after multiplication by `1 + ‖ξ‖`. -/
theorem strip_bound_of_far {Ψ : ℂ → ℂ} {τ X K : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) (hX : 1 ≤ X)
    (hc : ∀ ξ : ℂ, |ξ.im| ≤ τ → ContinuousAt Ψ ξ)
    (hfar : ∀ ξ : ℂ, |ξ.im| ≤ τ → X ≤ |ξ.re| → ‖Ψ ξ‖ ≤ K / |ξ.re| ^ 3) :
    ∃ K' : ℝ, ∀ ξ : ℂ, |ξ.im| ≤ τ → ‖Ψ ξ‖ * (1 + ‖ξ‖) ≤ K' / (1 + ξ.re ^ 2) := by
  set R : Set ℂ := Icc (-X) X ×ℂ Icc (-τ) τ with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hQc : ContinuousOn (fun ξ : ℂ => ‖Ψ ξ‖ * (1 + ‖ξ‖) * (1 + ξ.re ^ 2)) R := by
    intro ξ hξ
    have him : |ξ.im| ≤ τ := abs_le.mpr ⟨hξ.2.1, hξ.2.2⟩
    have h1 : ContinuousAt (fun ξ : ℂ => ‖Ψ ξ‖) ξ := (hc ξ him).norm
    have h2 : ContinuousAt (fun ξ : ℂ => (1 + ‖ξ‖) * (1 + ξ.re ^ 2)) ξ := by fun_prop
    have h3 := h1.mul h2
    refine ContinuousAt.continuousWithinAt ?_
    refine h3.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply]; ring
  obtain ⟨M, hM⟩ := hRc.exists_bound_of_continuousOn hQc
  refine ⟨|M| + 6 * |K|, fun ξ him => ?_⟩
  have hpos : (0 : ℝ) < 1 + ξ.re ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  rcases le_or_gt X |ξ.re| with hfarx | hnear
  · have hx1 : 1 ≤ |ξ.re| := hX.trans hfarx
    have hx0 : 0 < |ξ.re| := by linarith
    have h1 := hfar ξ him hfarx
    have h2 : ‖Ψ ξ‖ ≤ |K| / |ξ.re| ^ 3 :=
      h1.trans (div_le_div_of_nonneg_right (le_abs_self K) (by positivity))
    have h3 : 1 + ‖ξ‖ ≤ 3 * |ξ.re| := by
      have := Complex.norm_le_abs_re_add_abs_im ξ
      linarith
    have h4 : 1 + ξ.re ^ 2 ≤ 2 * |ξ.re| ^ 2 := by
      rw [sq_abs]; nlinarith [sq_abs ξ.re]
    have h5 : ‖Ψ ξ‖ * (1 + ‖ξ‖) * (1 + ξ.re ^ 2)
        ≤ |K| / |ξ.re| ^ 3 * (3 * |ξ.re|) * (2 * |ξ.re| ^ 2) := by
      apply mul_le_mul (mul_le_mul h2 h3 (by positivity) (by positivity)) h4 hpos.le
        (by positivity)
    have h6 : |K| / |ξ.re| ^ 3 * (3 * |ξ.re|) * (2 * |ξ.re| ^ 2) = 6 * |K| := by
      field_simp; ring
    linarith [abs_nonneg M]
  · have hmem : ξ ∈ R := by
      have := abs_lt.mp hnear
      exact ⟨⟨this.1.le, this.2.le⟩, abs_le.mp him⟩
    have := hM ξ hmem
    rw [Real.norm_eq_abs] at this
    have h7 := le_abs_self (‖Ψ ξ‖ * (1 + ‖ξ‖) * (1 + ξ.re ^ 2))
    linarith [le_abs_self M, abs_nonneg K]

end LatticeFracture

/-
# Complex-analysis tools for the lattice resistance

* `quadratic_of_growth`: an entire function of at most quadratic growth with zeros at `±ζ`
  is `c (ξ² - ζ²)` (Liouville's theorem applied to the twice divided function).
* `PolyBdd`: polynomial growth in the closed upper half-plane, closed under sums and products.
* `hsym_div_tendsto`: `h(ξ)/ξ² → k - m w²` as `ξ → 0`.
-/
import LatticeFracture.WienerHopf.Transform
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace LatticeFracture

open Complex Set Filter Topology Bornology

/-- **Liouville step.** An entire function with `‖E ξ‖ ≤ B (1 + ‖ξ‖)²` and zeros at `±ζ`,
`ζ ≠ 0`, is a constant multiple of `ξ² - ζ²`. -/
theorem quadratic_of_growth {E : ℂ → ℂ} (hE : Differentiable ℂ E) {B : ℝ}
    (hB : ∀ ξ, ‖E ξ‖ ≤ B * (1 + ‖ξ‖) ^ 2) {ζ : ℂ} (hζ : ζ ≠ 0) (h1 : E ζ = 0)
    (h2 : E (-ζ) = 0) : ∃ c : ℂ, ∀ ξ, E ξ = c * (ξ ^ 2 - ζ ^ 2) := by
  have hB0 : 0 ≤ B := by
    have := (norm_nonneg _).trans (hB 0)
    simpa using this
  set g1 : ℂ → ℂ := dslope E ζ with hg1
  set g2 : ℂ → ℂ := dslope g1 (-ζ) with hg2
  have d1 : Differentiable ℂ g1 := fun z =>
    ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr hE.differentiableOn).differentiableAt
      univ_mem
  have d2 : Differentiable ℂ g2 := fun z =>
    ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr d1.differentiableOn).differentiableAt
      univ_mem
  have e1 : ∀ ξ, (ξ - ζ) * g1 ξ = E ξ := by
    intro ξ
    have := sub_smul_dslope E ζ ξ
    rw [h1, sub_zero, smul_eq_mul] at this
    exact this
  have e2 : ∀ ξ, (ξ + ζ) * g2 ξ = g1 ξ - g1 (-ζ) := by
    intro ξ
    have := sub_smul_dslope g1 (-ζ) ξ
    rw [sub_neg_eq_add, smul_eq_mul] at this
    exact this
  have g10 : g1 (-ζ) = 0 := by
    have := e1 (-ζ)
    rw [h2] at this
    have hne : -ζ - ζ ≠ 0 := by
      intro h0
      apply hζ
      have : (2 : ℂ) * ζ = 0 := by linear_combination -h0
      simpa using this
    exact (mul_eq_zero.mp this).resolve_left hne
  -- boundedness of g2
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : ℂ) (‖ζ‖ + 1)).exists_bound_of_continuousOn
    d2.continuous.continuousOn
  set M : ℝ := 2 + ‖ζ‖ with hM
  have hbdd : IsBounded (range g2) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max C1 (B * M ^ 2), ?_⟩
    rintro _ ⟨ξ, rfl⟩
    by_cases hξ : ‖ξ‖ ≤ ‖ζ‖ + 1
    · exact (hC1 ξ (by simpa using hξ)).trans (le_max_left _ _)
    · push_neg at hξ
      refine le_trans ?_ (le_max_right _ _)
      set d : ℝ := ‖ξ‖ - ‖ζ‖ with hd
      have hd1 : 1 < d := by rw [hd]; linarith
      have hdpos : 0 < d := by linarith
      have n1 : d ≤ ‖ξ - ζ‖ := by
        have := norm_sub_norm_le ξ ζ
        linarith
      have n2 : d ≤ ‖ξ + ζ‖ := by
        have := norm_sub_norm_le ξ (-ζ)
        rw [norm_neg, sub_neg_eq_add] at this
        linarith
      have hX : 1 + ‖ξ‖ ≤ M * d := by
        rw [hM, hd]
        nlinarith [norm_nonneg ζ]
      have hX0 : 0 ≤ 1 + ‖ξ‖ := by positivity
      have hE1 : ‖E ξ‖ ≤ B * M ^ 2 * d * d := by
        have h3 : (1 + ‖ξ‖) ^ 2 ≤ (M * d) ^ 2 := pow_le_pow_left₀ hX0 hX 2
        calc ‖E ξ‖ ≤ B * (1 + ‖ξ‖) ^ 2 := hB ξ
          _ ≤ B * (M * d) ^ 2 := mul_le_mul_of_nonneg_left h3 hB0
          _ = B * M ^ 2 * d * d := by ring
      have hg1b : ‖g1 ξ‖ ≤ B * M ^ 2 * d := by
        have h3 : ‖ξ - ζ‖ * ‖g1 ξ‖ = ‖E ξ‖ := by rw [← norm_mul, e1]
        have h4 : d * ‖g1 ξ‖ ≤ d * (B * M ^ 2 * d) := by
          calc d * ‖g1 ξ‖ ≤ ‖ξ - ζ‖ * ‖g1 ξ‖ :=
                mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
            _ = ‖E ξ‖ := h3
            _ ≤ B * M ^ 2 * d * d := hE1
            _ = d * (B * M ^ 2 * d) := by ring
        exact le_of_mul_le_mul_left h4 hdpos
      have h3 : ‖ξ + ζ‖ * ‖g2 ξ‖ = ‖g1 ξ‖ := by rw [← norm_mul, e2, g10, sub_zero]
      have h4 : d * ‖g2 ξ‖ ≤ d * (B * M ^ 2) := by
        calc d * ‖g2 ξ‖ ≤ ‖ξ + ζ‖ * ‖g2 ξ‖ := mul_le_mul_of_nonneg_right n2 (norm_nonneg _)
          _ = ‖g1 ξ‖ := h3
          _ ≤ B * M ^ 2 * d := hg1b
          _ = d * (B * M ^ 2) := by ring
      exact le_of_mul_le_mul_left h4 hdpos
  refine ⟨g2 0, fun ξ => ?_⟩
  have hc : g2 ξ = g2 0 := d2.apply_eq_apply_of_bounded hbdd ξ 0
  have a1 := e1 ξ
  have a2 := e2 ξ
  rw [g10, sub_zero, hc] at a2
  rw [← a1, ← a2]
  ring

/-- Polynomial growth of order `n` in the closed upper half-plane. -/
def PolyBdd (f : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ K : ℝ, ∀ ξ : ℂ, 0 ≤ ξ.im → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ n

theorem one_le_one_add_norm (ξ : ℂ) : (1 : ℝ) ≤ 1 + ‖ξ‖ := by
  linarith [norm_nonneg ξ]

theorem PolyBdd.mono {f : ℂ → ℂ} {n m : ℕ} (h : PolyBdd f n) (hnm : n ≤ m) : PolyBdd f m := by
  obtain ⟨K, hK⟩ := h
  refine ⟨|K|, fun ξ hξ => ?_⟩
  have h1 : (1 + ‖ξ‖) ^ n ≤ (1 + ‖ξ‖) ^ m := pow_le_pow_right₀ (one_le_one_add_norm ξ) hnm
  have h0 : 0 ≤ (1 + ‖ξ‖) ^ n := by positivity
  calc ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ n := hK ξ hξ
    _ ≤ |K| * (1 + ‖ξ‖) ^ n := mul_le_mul_of_nonneg_right (le_abs_self K) h0
    _ ≤ |K| * (1 + ‖ξ‖) ^ m := mul_le_mul_of_nonneg_left h1 (abs_nonneg K)

theorem PolyBdd.add {f g : ℂ → ℂ} {n : ℕ} (hf : PolyBdd f n) (hg : PolyBdd g n) :
    PolyBdd (fun ξ => f ξ + g ξ) n := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨K + L, fun ξ hξ => ?_⟩
  calc ‖f ξ + g ξ‖ ≤ ‖f ξ‖ + ‖g ξ‖ := norm_add_le _ _
    _ ≤ K * (1 + ‖ξ‖) ^ n + L * (1 + ‖ξ‖) ^ n := add_le_add (hK ξ hξ) (hL ξ hξ)
    _ = (K + L) * (1 + ‖ξ‖) ^ n := by ring

theorem PolyBdd.mul {f g : ℂ → ℂ} {n m : ℕ} (hf : PolyBdd f n) (hg : PolyBdd g m) :
    PolyBdd (fun ξ => f ξ * g ξ) (n + m) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨K * L, fun ξ hξ => ?_⟩
  have h1 := hK ξ hξ
  have h2 := hL ξ hξ
  calc ‖f ξ * g ξ‖ = ‖f ξ‖ * ‖g ξ‖ := norm_mul _ _
    _ ≤ (K * (1 + ‖ξ‖) ^ n) * (L * (1 + ‖ξ‖) ^ m) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = K * L * (1 + ‖ξ‖) ^ (n + m) := by rw [pow_add]; ring

/-- A cubic polynomial has growth of order three. -/
theorem polyBdd_cubic (a0 a1 a2 a3 : ℂ) :
    PolyBdd (fun ξ => a0 + a1 * ξ + a2 * ξ ^ 2 + a3 * ξ ^ 3) 3 := by
  refine ⟨‖a0‖ + ‖a1‖ + ‖a2‖ + ‖a3‖, fun ξ _ => ?_⟩
  set X : ℝ := 1 + ‖ξ‖ with hX
  have hX1 : 1 ≤ X := one_le_one_add_norm ξ
  have hx : ‖ξ‖ ≤ X := by rw [hX]; linarith
  have p0 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ hX1
  have p1 : ‖ξ‖ ≤ X ^ 3 := hx.trans (le_self_pow₀ hX1 (by norm_num))
  have p2 : ‖ξ‖ ^ 2 ≤ X ^ 3 :=
    (pow_le_pow_left₀ (norm_nonneg ξ) hx 2).trans (pow_le_pow_right₀ hX1 (by norm_num))
  have p3 : ‖ξ‖ ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (norm_nonneg ξ) hx 3
  have t0 : ‖a0‖ ≤ ‖a0‖ * X ^ 3 := le_mul_of_one_le_right (norm_nonneg _) p0
  have t1 : ‖a1 * ξ‖ ≤ ‖a1‖ * X ^ 3 := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left p1 (norm_nonneg _)
  have t2 : ‖a2 * ξ ^ 2‖ ≤ ‖a2‖ * X ^ 3 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left p2 (norm_nonneg _)
  have t3 : ‖a3 * ξ ^ 3‖ ≤ ‖a3‖ * X ^ 3 := by
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left p3 (norm_nonneg _)
  have s1 := norm_add_le (a0 + a1 * ξ + a2 * ξ ^ 2) (a3 * ξ ^ 3)
  have s2 := norm_add_le (a0 + a1 * ξ) (a2 * ξ ^ 2)
  have s3 := norm_add_le a0 (a1 * ξ)
  calc ‖a0 + a1 * ξ + a2 * ξ ^ 2 + a3 * ξ ^ 3‖
      ≤ ‖a0‖ * X ^ 3 + ‖a1‖ * X ^ 3 + ‖a2‖ * X ^ 3 + ‖a3‖ * X ^ 3 := by linarith
    _ = (‖a0‖ + ‖a1‖ + ‖a2‖ + ‖a3‖) * X ^ 3 := by ring

/-- The chain symbol in terms of the cosine. -/
theorem hsym_eq_cos (k m w : ℝ) (ξ : ℂ) :
    hsym k m w ξ = 2 * k * (1 - Complex.cos ξ) - m * w ^ 2 * ξ ^ 2 := by
  unfold hsym
  have e1 : I * ξ = ξ * I := mul_comm _ _
  have e2 : -(ξ * I) = -ξ * I := (neg_mul ξ I).symm
  rw [e1, e2, Complex.cos]
  ring

/-- The chain symbol at a real wavenumber. -/
theorem hsym_ofReal (k m w ζ : ℝ) :
    hsym k m w (ζ : ℂ) = ((2 * k * (1 - Real.cos ζ) - m * w ^ 2 * ζ ^ 2 : ℝ) : ℂ) := by
  rw [hsym_eq_cos]
  push_cast
  ring

theorem hsym_zero (k m w : ℝ) : hsym k m w 0 = 0 := by
  rw [hsym_eq_cos]; simp

/-- The chain symbol in terms of the half-angle sine. -/
theorem hsym_eq_sin (k m w : ℝ) (ξ : ℂ) :
    hsym k m w ξ = k * (2 * Complex.sin (ξ / 2)) ^ 2 - m * w ^ 2 * ξ ^ 2 := by
  rw [hsym_eq_cos]
  have e : ξ = 2 * (ξ / 2) := by ring
  have h1 : Complex.cos ξ = 2 * Complex.cos (ξ / 2) ^ 2 - 1 := by
    conv_lhs => rw [e]
    exact Complex.cos_two_mul _
  have h2 := Complex.sin_sq_add_cos_sq (ξ / 2)
  rw [h1]
  linear_combination (-4 * (k : ℂ)) * h2

/-- Long-wave limit of the chain symbol: `h(ξ)/ξ² → k - m w²`. -/
theorem hsym_div_tendsto (k m w : ℝ) :
    Tendsto (fun ξ : ℂ => hsym k m w ξ / ξ ^ 2) (𝓝[≠] 0) (𝓝 ((k : ℂ) - m * w ^ 2)) := by
  have hd : HasDerivAt (fun z : ℂ => 2 * Complex.sin (z / 2)) 1 0 := by
    have h1 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) 0 := (hasDerivAt_id (0 : ℂ)).div_const 2
    have h2 := (h1.csin).const_mul (2 : ℂ)
    refine h2.congr_deriv ?_
    simp
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have h3 : Tendsto (fun ξ : ℂ => (k : ℂ) * (slope (fun z : ℂ => 2 * Complex.sin (z / 2)) 0 ξ) ^ 2
      - m * w ^ 2) (𝓝[≠] 0) (𝓝 ((k : ℂ) * 1 ^ 2 - m * w ^ 2)) :=
    ((hs.pow 2).const_mul (k : ℂ)).sub_const _
  rw [one_pow, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  have hne : ξ ≠ 0 := hξ
  rw [hsym_eq_sin, slope_def_field]
  simp only [sub_zero, zero_div, Complex.sin_zero, mul_zero]
  field_simp

end LatticeFracture

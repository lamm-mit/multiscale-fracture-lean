/-
# Liouville step for any number of zero pairs

An entire function with `‖E ξ‖ ≤ B (1 + ‖ξ‖)^(2n)` and zeros at `±z` for `n` distinct
positive reals `z` is a constant multiple of `∏ (ξ² - z²)` (`poly_of_growth`).
-/
import LatticeFracture.WienerHopf.Liouville

namespace LatticeFracture

open Complex Set Filter Topology Bornology

/-- Dividing an entire function by `ξ² - ζ²` at a pair of zeros lowers the growth order by
two. -/
theorem divide_zero_pair {E : ℂ → ℂ} (hE : Differentiable ℂ E) {B : ℝ} {n : ℕ}
    (hB : ∀ ξ, ‖E ξ‖ ≤ B * (1 + ‖ξ‖) ^ (2 * (n + 1))) {ζ : ℂ} (hζ : ζ ≠ 0) (h1 : E ζ = 0)
    (h2 : E (-ζ) = 0) :
    ∃ E' : ℂ → ℂ, Differentiable ℂ E' ∧ (∀ ξ, E ξ = (ξ ^ 2 - ζ ^ 2) * E' ξ) ∧
      ∃ B' : ℝ, ∀ ξ, ‖E' ξ‖ ≤ B' * (1 + ‖ξ‖) ^ (2 * n) := by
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
  have e3 : ∀ ξ, E ξ = (ξ ^ 2 - ζ ^ 2) * g2 ξ := by
    intro ξ
    have a1 := e1 ξ
    have a2 := e2 ξ
    rw [g10, sub_zero] at a2
    rw [← a1, ← a2]
    ring
  refine ⟨g2, d2, e3, ?_⟩
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall (0 : ℂ) (‖ζ‖ + 1)).exists_bound_of_continuousOn
    d2.continuous.continuousOn
  set M : ℝ := 2 + ‖ζ‖ with hM
  refine ⟨|C1| + B * M ^ 2, fun ξ => ?_⟩
  have hX1 : (1 : ℝ) ≤ 1 + ‖ξ‖ := one_le_one_add_norm ξ
  have hXn : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (2 * n) := one_le_pow₀ hX1
  have hBM : 0 ≤ B * M ^ 2 := by positivity
  by_cases hξ : ‖ξ‖ ≤ ‖ζ‖ + 1
  · have h3 := hC1 ξ (by simpa using hξ)
    calc ‖g2 ξ‖ ≤ |C1| := h3.trans (le_abs_self C1)
      _ ≤ |C1| * (1 + ‖ξ‖) ^ (2 * n) := le_mul_of_one_le_right (abs_nonneg _) hXn
      _ ≤ (|C1| + B * M ^ 2) * (1 + ‖ξ‖) ^ (2 * n) := by nlinarith
  · have hξ' : ‖ζ‖ + 1 < ‖ξ‖ := not_le.mp hξ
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
    have hsq : (1 + ‖ξ‖) ^ 2 ≤ (M * d) ^ 2 := pow_le_pow_left₀ hX0 hX 2
    have hprod : ‖E ξ‖ = ‖ξ - ζ‖ * ‖ξ + ζ‖ * ‖g2 ξ‖ := by
      rw [e3, ← norm_mul, ← norm_mul]
      congr 1
      ring
    have hle : d * d * ‖g2 ξ‖ ≤ ‖ξ - ζ‖ * ‖ξ + ζ‖ * ‖g2 ξ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul n1 n2 hdpos.le (hdpos.le.trans n1)) (norm_nonneg _)
    have hup : ‖E ξ‖ ≤ d * d * (B * M ^ 2 * (1 + ‖ξ‖) ^ (2 * n)) := by
      calc ‖E ξ‖ ≤ B * (1 + ‖ξ‖) ^ (2 * (n + 1)) := hB ξ
        _ = B * ((1 + ‖ξ‖) ^ (2 * n) * (1 + ‖ξ‖) ^ 2) := by
            rw [← pow_add]; congr 2
        _ ≤ B * ((1 + ‖ξ‖) ^ (2 * n) * (M * d) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hB0
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = d * d * (B * M ^ 2 * (1 + ‖ξ‖) ^ (2 * n)) := by ring
    have h4 : d * d * ‖g2 ξ‖ ≤ d * d * (B * M ^ 2 * (1 + ‖ξ‖) ^ (2 * n)) := by
      rw [hprod] at hup
      exact hle.trans hup
    have h5 := le_of_mul_le_mul_left h4 (mul_pos hdpos hdpos)
    have h6 : 0 ≤ |C1| * (1 + ‖ξ‖) ^ (2 * n) := by positivity
    linarith

/-- **Liouville step, general.** -/
theorem poly_of_growth (Z : Finset ℝ) : ∀ {E : ℂ → ℂ} (_ : Differentiable ℂ E) {B : ℝ}
    (_ : ∀ ξ, ‖E ξ‖ ≤ B * (1 + ‖ξ‖) ^ (2 * Z.card))
    (_ : ∀ z ∈ Z, 0 < z ∧ E (z : ℂ) = 0 ∧ E (-(z : ℂ)) = 0),
    ∃ c : ℂ, ∀ ξ, E ξ = c * ∏ z ∈ Z, (ξ ^ 2 - (z : ℂ) ^ 2) := by
  induction Z using Finset.induction_on with
  | empty =>
    intro E hE B hB _
    refine ⟨E 0, fun ξ => ?_⟩
    have hbdd : IsBounded (range E) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨B, ?_⟩
      rintro _ ⟨ξ, rfl⟩
      simpa using hB ξ
    simpa using hE.apply_eq_apply_of_bounded hbdd ξ 0
  | insert z Z hz ih =>
    intro E hE B hB hzero
    rw [Finset.card_insert_of_notMem hz] at hB
    obtain ⟨hzpos, hz1, hz2⟩ := hzero z (Finset.mem_insert_self z Z)
    have hzne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzpos.ne'
    obtain ⟨E', hE', hfac, B', hB'⟩ := divide_zero_pair hE hB hzne hz1 hz2
    have hzero' : ∀ y ∈ Z, 0 < y ∧ E' (y : ℂ) = 0 ∧ E' (-(y : ℂ)) = 0 := by
      intro y hy
      obtain ⟨hypos, hy1, hy2⟩ := hzero y (Finset.mem_insert_of_mem hy)
      have hne : ((y : ℂ)) ^ 2 - (z : ℂ) ^ 2 ≠ 0 := by
        have hyz : y ≠ z := fun h => hz (h ▸ hy)
        have : y ^ 2 - z ^ 2 ≠ 0 := by
          intro h0
          have : (y - z) * (y + z) = 0 := by ring_nf; ring_nf at h0; linarith
          rcases mul_eq_zero.mp this with h | h
          · exact hyz (by linarith)
          · linarith
        exact_mod_cast this
      refine ⟨hypos, ?_, ?_⟩
      · have := hfac (y : ℂ)
        rw [hy1] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hne
      · have := hfac (-(y : ℂ))
        rw [hy2, neg_sq] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hne
    obtain ⟨c, hc⟩ := ih hE' hB' hzero'
    refine ⟨c, fun ξ => ?_⟩
    rw [Finset.prod_insert hz, hfac, hc]
    ring

end LatticeFracture

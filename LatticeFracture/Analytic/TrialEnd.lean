/-
# Tools for a trial position defined by a wave phase

Range of the trial position from the enclosure of the wave phase, exponentials of negative
numbers, and cosines near `π`.
-/
import LatticeFracture.Analytic.PieceGen

namespace LatticeFracture

open Set Real

/-- The trial position with phase `ψ = χ − ξ (ηs + 1/2)`, from enclosures of `χ`, `ξ`, `ψ`. -/
theorem eta_range {χ ξ ηs ψ a θ xl xu tA tB ψ1 ψ2 elo ehi : ℝ}
    (hψ : ψ = χ - ξ * (ηs + 1 / 2)) (hχ : χ = a + θ) (hθ : |θ| ≤ 0.079) (ha1 : tA < a)
    (ha2 : a < tB) (hx1 : xl < ξ) (hx2 : ξ < xu) (hxl : 0 < xl) (h1 : ψ1 ≤ ψ) (h2 : ψ ≤ ψ2)
    (h3 : tB + 0.079 - ψ1 ≤ 0) (hlo : xl * (elo + 1 / 2) ≤ tA - 0.079 - ψ2)
    (hhi : tB + 0.079 - ψ1 ≤ xu * (ehi + 1 / 2)) : elo ≤ ηs ∧ ηs ≤ ehi := by
  obtain ⟨t1, t2⟩ := abs_le.mp hθ
  have hξ : 0 < ξ := by linarith
  have hN1 : tA - 0.079 - ψ2 ≤ ξ * (ηs + 1 / 2) := by linarith
  have hN2 : ξ * (ηs + 1 / 2) ≤ tB + 0.079 - ψ1 := by linarith
  have hneg : ηs + 1 / 2 ≤ 0 := by
    by_contra h
    push_neg at h
    nlinarith [mul_pos hξ h]
  constructor
  · have : xl * (elo + 1 / 2) ≤ xl * (ηs + 1 / 2) := by nlinarith
    have := le_of_mul_le_mul_left this hxl
    linarith
  · have hxu : 0 < xu := by linarith
    have : xu * (ηs + 1 / 2) ≤ xu * (ehi + 1 / 2) := by nlinarith
    have := le_of_mul_le_mul_left this hxu
    linarith

/-- Exponential of a negative number: `e^x ≤ (1 + y/n + (y/n)²/2)^{-n}` for `x ≤ −y ≤ 0`. -/
theorem exp_le_of_neg {x y u : ℝ} (n : ℕ) (hn : 0 < n) (hy : 0 ≤ y) (hx : x ≤ -y)
    (hu : (1 / (1 + y / n + (y / n) ^ 2 / 2)) ^ n ≤ u) : Real.exp x ≤ u := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 ≤ y / n := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg ht
  have hpos : 0 < 1 + y / n + (y / n) ^ 2 / 2 := by positivity
  have h1 : Real.exp (-(y / n)) ≤ 1 / (1 + y / n + (y / n) ^ 2 / 2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos hq
  have e : Real.exp (-y) = Real.exp (-(y / n)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  calc Real.exp x ≤ Real.exp (-y) := Real.exp_le_exp.mpr hx
    _ = Real.exp (-(y / n)) ^ n := e
    _ ≤ (1 / (1 + y / n + (y / n) ^ 2 / 2)) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
    _ ≤ u := hu

/-- Cosine near `π`: `π − θ ∈ [A, B] ⊂ [0, 1.57]`. -/
theorem cos_pi_sub_encl {θ A B : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ π - θ) (h2 : π - θ ≤ B)
    (h3 : B ≤ 157 / 100) : -cosU A ≤ cos θ ∧ cos θ ≤ -cosL B := by
  obtain ⟨t1, t2, -, -⟩ := trig_encl h0 h1 h2 h3
  have e : cos θ = -cos (π - θ) := by rw [Real.cos_pi_sub]; ring
  rw [e]
  constructor <;> linarith

/-- Cosine as a sine: `π/2 − θ ∈ [A, B] ⊂ [0, 1.57]`. -/
theorem cos_half_pi_sub_encl {θ A B : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ π / 2 - θ) (h2 : π / 2 - θ ≤ B)
    (h3 : B ≤ 157 / 100) : sinL A ≤ cos θ ∧ cos θ ≤ sinU B := by
  obtain ⟨-, -, t3, t4⟩ := trig_encl h0 h1 h2 h3
  have e : cos θ = sin (π / 2 - θ) := by rw [Real.sin_pi_div_two_sub]
  rw [e]
  exact ⟨t3, t4⟩

end LatticeFracture

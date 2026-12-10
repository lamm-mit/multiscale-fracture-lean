/-
# Closing an a-priori bound with a contraction

If a property `P B` ("`B` bounds the quantity") is stable under limits, holds for some unknown
`B₀`, and `P B` implies `P (α B + β)` with `0 ≤ α < 1`, then `P (β / (1 - α))`: the unknown
finite bound is replaced by the fixed point of the affine map.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace LatticeFracture

open Filter Topology

theorem affine_closure {P : ℝ → Prop} {α β B₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hclosed : ∀ (u : ℕ → ℝ) (L : ℝ), Tendsto u atTop (𝓝 L) → (∀ n, P (u n)) → P L)
    (hstep : ∀ B, P B → P (α * B + β)) (h0 : P B₀) : P (β / (1 - α)) := by
  have h1 : (1 - α) ≠ 0 := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = β / (1 - α) := ⟨_, rfl⟩
  have hfix : α * L + β = L := by rw [hL]; field_simp; ring
  have hall : ∀ n : ℕ, P (α ^ n * (B₀ - L) + L) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have := hstep _ ih
      have e : α * (α ^ n * (B₀ - L) + L) + β = α ^ (n + 1) * (B₀ - L) + L := by
        rw [pow_succ]; linear_combination hfix
      rwa [e] at this
  have hlim : Tendsto (fun n : ℕ => α ^ n * (B₀ - L) + L) atTop (𝓝 L) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const (B₀ - L)).add_const L
    simpa using this
  rw [← hL]
  exact hclosed _ L hlim hall

/-- Upper bounds of a family are stable under limits. -/
theorem bound_closed {ι : Type*} (f : ι → ℝ) (u : ℕ → ℝ) (L : ℝ)
    (hu : Tendsto u atTop (𝓝 L)) (h : ∀ n, ∀ i, f i ≤ u n) : ∀ i, f i ≤ L :=
  fun i => ge_of_tendsto' hu fun n => h n i

end LatticeFracture

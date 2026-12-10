/-
Taylor polynomial of the exponential in a Banach algebra: tail bound and Horner form.
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace LatticeFracture.Period

open Finset

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Tail of the exponential series. -/
theorem norm_exp_sub_partial_le (x : 𝔸) {N : ℕ} (hN0 : 0 < N) {r : ℝ} (hr : ‖x‖ ≤ r)
    (hN : 2 * r ≤ N + 1) :
    ‖NormedSpace.exp x - ∑ i ∈ range N, ((i.factorial : ℝ)⁻¹) • x ^ i‖
      ≤ 2 * r ^ N / N.factorial := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hr
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) x
  have e : NormedSpace.exp x = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • x ^ n :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) x
  rw [e, ← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hg : HasSum (fun i : ℕ => r ^ N / N.factorial * (1 / 2 : ℝ) ^ i) (r ^ N / N.factorial * 2) :=
    hasSum_geometric_two.mul_left _
  have hb : ∀ i : ℕ, ‖(((i + N).factorial : ℝ)⁻¹) • x ^ (i + N)‖
      ≤ r ^ N / N.factorial * (1 / 2 : ℝ) ^ i := by
    intro i
    have hfac : (N.factorial : ℝ) * (N + 1 : ℝ) ^ i ≤ ((i + N).factorial : ℝ) := by
      have : N.factorial * (N + 1) ^ i ≤ (N + i).factorial := Nat.factorial_mul_pow_le_factorial
      rw [add_comm i N]
      exact_mod_cast this
    have hNf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hpow : ‖x ^ (i + N)‖ ≤ r ^ (i + N) :=
      le_trans (norm_pow_le' x (by omega)) (pow_le_pow_left₀ (norm_nonneg _) hr _)
    have hri : r ^ i ≤ ((N + 1 : ℝ) / 2) ^ i := pow_le_pow_left₀ hr0 (by linarith) _
    rw [norm_smul, norm_inv, Real.norm_natCast]
    calc ((i + N).factorial : ℝ)⁻¹ * ‖x ^ (i + N)‖
        ≤ ((N.factorial : ℝ) * (N + 1 : ℝ) ^ i)⁻¹ * r ^ (i + N) := by
          apply mul_le_mul _ hpow (norm_nonneg _) (by positivity)
          exact inv_anti₀ (by positivity) hfac
      _ = r ^ N / N.factorial * (r ^ i / (N + 1 : ℝ) ^ i) := by
          rw [pow_add]; field_simp
      _ ≤ r ^ N / N.factorial * (((N + 1 : ℝ) / 2) ^ i / (N + 1 : ℝ) ^ i) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hri (by positivity)
      _ = r ^ N / N.factorial * (1 / 2 : ℝ) ^ i := by
          rw [div_pow, div_pow, one_pow]; field_simp
  calc ‖∑' i : ℕ, (((i + N).factorial : ℝ)⁻¹) • x ^ (i + N)‖ ≤ r ^ N / N.factorial * 2 :=
        tsum_of_norm_bounded hg hb
    _ = 2 * r ^ N / N.factorial := by ring

/-- Horner recursion for the Taylor polynomial of degree `J`. -/
noncomputable def hpoly (x : 𝔸) (J : ℕ) : ℕ → 𝔸
  | 0 => 1
  | k + 1 => 1 + (((J - k : ℕ) : ℝ)⁻¹) • (x * hpoly x J k)

omit [CompleteSpace 𝔸] in
theorem hpoly_eq (x : 𝔸) (J k : ℕ) (hk : k ≤ J) :
    hpoly x J k = ∑ i ∈ range (k + 1),
      (((J - k).factorial : ℝ) / ((J - k + i).factorial : ℝ)) • x ^ i := by
  induction k with
  | zero =>
    have : ((J.factorial : ℝ)) ≠ 0 := by exact_mod_cast J.factorial_ne_zero
    simp [hpoly, this]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, J = m + (k + 1) := ⟨J - (k + 1), by omega⟩
    have e1 : m + (k + 1) - k = m + 1 := by omega
    have e2 : m + (k + 1) - (k + 1) = m := by omega
    rw [hpoly, ih (by omega), e1, e2, Finset.sum_range_succ' _ (k + 1)]
    have hm : ((m.factorial : ℝ)) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    simp only [pow_zero, add_zero, div_self hm, one_smul]
    rw [add_comm, Finset.mul_sum, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm, smul_smul, pow_succ']
    congr 1
    have h1 : (((m + 1 + i).factorial : ℝ)) ≠ 0 := by exact_mod_cast (m + 1 + i).factorial_ne_zero
    rw [show m + (i + 1) = m + 1 + i by ring, Nat.factorial_succ m]
    push_cast
    field_simp

omit [CompleteSpace 𝔸] in
theorem hpoly_top (x : 𝔸) (J : ℕ) :
    hpoly x J J = ∑ i ∈ range (J + 1), ((i.factorial : ℝ)⁻¹) • x ^ i := by
  rw [hpoly_eq x J J le_rfl]
  apply Finset.sum_congr rfl
  intro i _
  simp

end LatticeFracture.Period

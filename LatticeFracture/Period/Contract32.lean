/-
The linear period map of the supersonic lattice crack problem: 32 periods contract in the
weighted maximum norm, for every switch time within 4·10⁻⁹ of τ₀ = 0.2230450068.
-/
import LatticeFracture.Period.Cert32B
import LatticeFracture.Period.FixedPt

namespace LatticeFracture.Period

open LatticeFracture.Cert Finset

/-- Centre of the interval of switch times. -/
noncomputable def τ₀ : ℝ := 2230450068 / 10000000000

/-- Linear part of the period map (crack speed `19/20`, period `20/19`) as a function of the
switch time `τ`: flow of phase A for the time `τ`, flow of phase B for the time `20/19 - τ`,
shift by one atom; the constant coordinate is removed. -/
noncomputable def Lτ (τ : ℝ) : E →L[ℝ] E := linOp (2 ^ 256) τ (20 / 19 - τ)

theorem par1 {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) :
    |τ - 4 * (((Q0.a1 : ℕ) : ℝ) / (Q0.b1 : ℕ))| ≤ ((Q0.h : ℚ) : ℝ) := by
  have e : τ - 4 * (((Q0.a1 : ℕ) : ℝ) / (Q0.b1 : ℕ)) = τ - τ₀ := by
    show τ - 4 * (((2230450068 : ℕ) : ℝ) / ((40000000000 : ℕ) : ℝ)) = _
    unfold τ₀; push_cast; ring
  rw [e]
  show _ ≤ (((4 : ℚ) / 10 ^ 9 : ℚ) : ℝ)
  push_cast
  exact h

theorem par2 {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) :
    |20 / 19 - τ - 16 * (((Q0.a2 : ℕ) : ℝ) / (Q0.b2 : ℕ))| ≤ ((Q0.h : ℚ) : ℝ) := by
  have e : 20 / 19 - τ - 16 * (((Q0.a2 : ℕ) : ℝ) / (Q0.b2 : ℕ)) = -(τ - τ₀) := by
    show 20 / 19 - τ - 16 * (((200000000000 - 19 * 2230450068 : ℕ) : ℝ)
      / ((19 * 10000000000 * 16 : ℕ) : ℝ)) = _
    unfold τ₀; norm_num; ring
  rw [e, abs_neg]
  show _ ≤ (((4 : ℚ) / 10 ^ 9 : ℚ) : ℝ)
  push_cast
  exact h

/-- Norms of the powers `L^(2^k)`, `k = 0, …, 5`. -/
theorem norm_Lτ_pow {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) :
    ‖Lτ τ ^ 2 ^ 0‖ ≤ 2197 / 1000 ∧ ‖Lτ τ ^ 2 ^ 1‖ ≤ 2018 / 1000 ∧ ‖Lτ τ ^ 2 ^ 2‖ ≤ 1672 / 1000
      ∧ ‖Lτ τ ^ 2 ^ 3‖ ≤ 1420 / 1000 ∧ ‖Lτ τ ^ 2 ^ 4‖ ≤ 1245 / 1000
      ∧ ‖Lτ τ ^ 2 ^ 5‖ ≤ 807 / 1000 := by
  have hN := Q0_okN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
  obtain ⟨⟨⟨⟨⟨⟨⟨h5, h4⟩, h3⟩, h2⟩, h1⟩, h0⟩, b5⟩, b0, b1, b2, b3, b4⟩ := hN
  have key : ∀ k, Q0.okN k = true → ∀ c : ℚ, Q0.nb k ≤ c → ‖Lτ τ ^ 2 ^ k‖ ≤ (c : ℝ) := by
    intro k hk c hc
    refine le_trans (norm_pow_le Q0 k Q0_okA hk _ _ (par1 h) (par2 h)) ?_
    exact_mod_cast hc
  have r0 := key 0 h0 _ b0
  have r1 := key 1 h1 _ b1
  have r2 := key 2 h2 _ b2
  have r3 := key 3 h3 _ b3
  have r4 := key 4 h4 _ b4
  have r5 := key 5 h5 _ b5
  push_cast at r0 r1 r2 r3 r4 r5
  exact ⟨r0, r1, r2, r3, r4, r5⟩

/-- **Contraction of 32 periods.** -/
theorem norm_Lτ_pow32 {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) : ‖Lτ τ ^ 32‖ ≤ 807 / 1000 :=
  (norm_Lτ_pow h).2.2.2.2.2

/-- Partial geometric sum over 32 periods. -/
theorem norm_Lτ_geom {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) :
    ‖∑ i ∈ range 32, Lτ τ ^ i‖ ≤ 141 := by
  obtain ⟨r0, r1, r2, r3, r4, -⟩ := norm_Lτ_pow h
  let b : ℕ → ℝ := fun j => if j = 0 then 2197 / 1000 else if j = 1 then 2018 / 1000
    else if j = 2 then 1672 / 1000 else if j = 3 then 1420 / 1000 else 1245 / 1000
  have hb : ∀ j < 5, ‖Lτ τ ^ 2 ^ j‖ ≤ b j := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa [b] using r0
    · simpa [b] using r1
    · simpa [b] using r2
    · simpa [b] using r3
    · simpa [b] using r4
  have := norm_geom_pow_two_le ContinuousLinearMap.norm_id_le (Lτ τ) b 5 hb
  refine le_trans this ?_
  simp only [prod_range_succ, prod_range_zero, b]
  norm_num

/-- `1 - L` is invertible. -/
theorem isUnit_one_sub_Lτ {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) : IsUnit (1 - Lτ τ) :=
  isUnit_one_sub_of_pow (Lτ τ) 32 (lt_of_le_of_lt (norm_Lτ_pow32 h) (by norm_num))

end LatticeFracture.Period

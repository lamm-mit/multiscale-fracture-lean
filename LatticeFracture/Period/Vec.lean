/-
Vectors as tables applied to the constant sequence 1: signed row sums by remainders.
-/
import LatticeFracture.Period.TabSem

namespace LatticeFracture.Cert

/-- Signed digit sum of a packed row, by remainders modulo `B - 1`. -/
def rowSumZ (B : ℕ) (r : ℕ × ℕ) : ℤ := ((r.1 % (B - 1) : ℕ) : ℤ) - ((r.2 % (B - 1) : ℕ) : ℤ)

theorem digsum_le {B len M x : ℕ} (hx : ∀ z ∈ dgN B len x, z ≤ M) :
    ∑ j ∈ Finset.range len, dig B x j ≤ len * M := by
  calc ∑ j ∈ Finset.range len, dig B x j ≤ ∑ _j ∈ Finset.range len, M := by
        apply Finset.sum_le_sum
        intro j hj
        apply hx
        rw [← getD_dgN B x (Finset.mem_range.mp hj), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_dgN]; exact Finset.mem_range.mp hj)]
        exact List.getElem_mem _
    _ = len * M := by simp

theorem sum_rowZg {B len M : ℕ} {r : ℕ × ℕ} (h : rowOK B len M r = true) (hM : len * M < B - 1) :
    ∑ j ∈ Finset.range len, rowZg B len r j = rowSumZ B r := by
  obtain ⟨r1, r2, r3, r4⟩ := rowOK_spec h
  have hB : 1 < B := by omega
  unfold rowSumZ
  rw [digsum_eq hB r3 (by have := digsum_le r1; omega),
    digsum_eq hB r4 (by have := digsum_le r2; omega)]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  unfold rowZg
  rw [if_pos (Finset.mem_range.mp hj)]

namespace Tab

/-- Signed row sum of row `p`. -/
def rsum (T : Tab) (p : ℤ) : ℤ := rowSumZ T.B (T.row p)

/-- Largest absolute signed row sum over the tabulated rows. -/
def rsMax (T : Tab) : ℕ := (T.rows.map fun r => (rowSumZ T.B r).natAbs).foldr max 0

/-- Side conditions for the row-sum formulas. -/
def vecOK (T : Tab) (M : ℕ) : Bool := T.ok M && decide (T.len * M < T.B - 1)

theorem natAbs_rsum_le {T : Tab} {M : ℕ} (h : T.vecOK M = true) (p : ℤ) :
    (T.rsum p).natAbs ≤ T.rsMax := by
  simp only [vecOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := ok_len h.1
  unfold rsum rsMax row
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (T.idx_lt h2 p)]
  exact le_foldr_max (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)

end Tab

end LatticeFracture.Cert

namespace LatticeFracture.Period

open LatticeFracture.Cert

/-- The constant sequence 1. -/
noncomputable def one : E := E.mk (fun _ => 1) 1 (fun _ => by simp)

@[simp] theorem one_apply (p : ℤ) : one p = 1 := rfl

/-- Components of a table applied to the constant sequence. -/
theorem op_one_apply {T : Tab} {M : ℕ} (h : T.vecOK M = true) (S : ℕ) (p : ℤ) :
    op T S one p = (T.rsum p : ℝ) / S := by
  have h' := h
  simp only [Tab.vecOK, Bool.and_eq_true, decide_eq_true_eq] at h'
  simp only [op, KOp_apply, kact, sem, one_apply, mul_one, Tab.get_off]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  congr 1
  have := sum_rowZg (Tab.ok_row h'.1 p) h'.2
  unfold Tab.rsum
  rw [← this]
  push_cast
  rfl

theorem norm_op_one_le {T : Tab} {M : ℕ} (h : T.vecOK M = true) (S : ℕ) :
    ‖op T S one‖ ≤ (T.rsMax : ℝ) / S := by
  rw [E.norm_le (by positivity)]
  intro p
  rw [op_one_apply h, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have := Tab.natAbs_rsum_le h p
  have e : |(T.rsum p : ℝ)| = ((T.rsum p).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  rw [e]
  exact_mod_cast this

end LatticeFracture.Period

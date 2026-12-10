/-
Tables as bounded operators: the real kernel of a table at scale `S` is `get / S`.
-/
import LatticeFracture.Period.TabOps
import LatticeFracture.Period.KOp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace LatticeFracture.Period

open LatticeFracture.Cert

/-- Real kernel of a table at scale `S`. -/
noncomputable def sem (T : Tab) (S : ℕ) (p q : ℤ) : ℝ := (T.get p q : ℝ) / S

theorem isBK_sem (T : Tab) (S : ℕ) : IsBK (sem T S) T.off T.len ((T.nrm : ℝ) / S) where
  supp := fun p q h => by
    unfold sem
    rw [T.get_eq_zero p q h]
    simp
  rowsum := fun p => by
    have h := T.sum_abs_get_le p
    have h' : ∑ j ∈ Finset.range T.len, |(T.get p (p + T.off + j) : ℝ)| ≤ (T.nrm : ℝ) := by
      exact_mod_cast h
    unfold sem
    simp only [div_eq_mul_inv, abs_mul, abs_inv, Nat.abs_cast]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The bounded operator of a table at scale `S`. -/
noncomputable def op (T : Tab) (S : ℕ) : E →L[ℝ] E := KOp (isBK_sem T S)

theorem norm_op_le (T : Tab) (S : ℕ) : ‖op T S‖ ≤ (T.nrm : ℝ) / S := norm_KOp_le _

theorem op_congr {T T' : Tab} {S S' : ℕ} (h : ∀ p q, sem T S p q = sem T' S' p q) :
    op T S = op T' S' := KOp_congr _ _ h

theorem op_mul {A C : Tab} {lo : ℤ} {n Ma Mc : ℕ} (h : Tab.mulOK A C lo n Ma Mc = true)
    (SA SC : ℕ) : op (A.mul C lo n) (SA * SC) = (op A SA).comp (op C SC) := by
  unfold op
  rw [KOp_comp]
  apply KOp_congr
  intro p q
  unfold sem kmul
  rw [Tab.get_mul h]
  push_cast
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_inv]
  ring

theorem op_lin {a c : ℕ} {X H : Tab} {Mx Mh : ℕ} (h : Tab.linOK a X c H Mx Mh = true) (S : ℕ) :
    op (Tab.lin a X c H) S = (a : ℝ) • op X S + (c : ℝ) • op H S := by
  have e : (fun p q => (a : ℝ) * sem X S p q + (c : ℝ) * sem H S p q) = sem (Tab.lin a X c H) S := by
    funext p q
    unfold sem
    rw [Tab.get_lin h]
    push_cast
    ring
  have h₃ : IsBK (fun p q => (a : ℝ) * sem X S p q + (c : ℝ) * sem H S p q) (Tab.lin a X c H).off
      (Tab.lin a X c H).len (((Tab.lin a X c H).nrm : ℝ) / S) := e ▸ isBK_sem _ _
  unfold op
  rw [KOp_lin (a : ℝ) (c : ℝ) (isBK_sem X S) (isBK_sem H S) h₃]
  exact KOp_congr _ _ fun p q => (congrFun (congrFun e p) q).symm

theorem op_neg (T : Tab) (S : ℕ) : op T.neg S = -op T S := by
  ext x p
  simp only [op, KOp_apply, ContinuousLinearMap.neg_apply, E.neg_apply]
  unfold kact
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sem, Tab.get_neg, show T.neg.off = T.off from rfl]
  push_cast
  ring

theorem op_one {B : ℕ} (hB : 1 < B) (lo : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    op (Tab.one B lo n) 1 = ContinuousLinearMap.id ℝ E := by
  rw [← KOp_one]
  apply KOp_congr
  intro p q
  unfold sem
  rw [Tab.get_one hB lo hn]
  split_ifs <;> simp

theorem op_widen (T : Tab) (S : ℕ) (lo : ℤ) (n : ℕ) (h2 : 2 ≤ T.rows.length) (hn : 2 ≤ n)
    (hlo : lo ≤ T.lo) (hhi : T.lo + T.rows.length ≤ lo + n) : op (T.widen lo n) S = op T S :=
  op_congr fun p q => by unfold sem; rw [Tab.get_widen T lo n h2 hn hlo hhi]

theorem op_scale (T : Tab) (S k : ℕ) : op T (S * k) = ((k : ℝ)⁻¹) • op T S := by
  ext x p
  simp only [op, KOp_apply, ContinuousLinearMap.smul_apply, E.smul_apply]
  unfold kact
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold sem
  push_cast
  ring

end LatticeFracture.Period

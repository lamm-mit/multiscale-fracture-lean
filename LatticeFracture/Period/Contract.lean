/-
Contraction of 32 periods: the coarse chain of squarings and its soundness.  The coarse table
of the linear period map is a literal (in a smaller base), checked against the fine table.
-/
import LatticeFracture.Period.ChainThm

namespace LatticeFracture.Cert

/-- Coarse base `B'`, coarse scale `SC`, rounding factor `c` with `SC * c = S`, the coarse
table `L` of the linear period map and a bound `e1` for its error. -/
structure CPar extends Par where
  B' : ℕ
  SC : ℕ
  c : ℕ
  L : Tab
  e1 : ℚ

/-- Coarse table computed from the fine period-map table (still in the fine base). -/
def CPar.N1 (Q : CPar) : AState := mulStep Q.c 0 Q.S 1 68 1 28 Q.M ⟨projTab Q.B, 0, true⟩

/-- Stage A: the literal is the computed coarse table. -/
def CPar.okA (Q : CPar) : Bool :=
  Q.N1.ok && Q.okM && decide (0 < Q.SC ∧ 0 < Q.c ∧ Q.SC * Q.c = Q.S)
    && Q.N1.T.ok (2 ^ 28 - 1) && decide (2 ^ 28 - 1 < Q.B') && decide (Q.N1.T.rebase Q.B' = Q.L)
    && decide (Q.N1.err ≤ Q.e1)

def CPar.N (Q : CPar) : ℕ → AState
  | 0 => ⟨Q.L, Q.e1, true⟩
  | k + 1 => mulStep Q.SC 0 Q.SC Q.SC 28 28 28 (Q.N k) (Q.N k)

/-- Norm bound for the `2^k`-th power of the period map without the constant coordinate. -/
def CPar.nb (Q : CPar) (k : ℕ) : ℚ := ((Q.N k).T.nrmF : ℚ) / Q.SC + (Q.N k).err

/-- Stage B: the chain of squarings up to level `k`. -/
def CPar.okN (Q : CPar) (k : ℕ) : Bool :=
  (Q.N k).ok && (Q.N k).T.nrmOK (Q.N k).T (2 ^ 28 - 1) (2 ^ 28 - 1)

end LatticeFracture.Cert

namespace LatticeFracture.Period

open LatticeFracture.Cert

/-- Projection that removes the constant coordinate. -/
noncomputable def projOp (B : ℕ) : E →L[ℝ] E := op (projTab B) 1

/-- Linear part of the period map. -/
noncomputable def linOp (B : ℕ) (t1 t2 : ℝ) : E →L[ℝ] E := periodOp B t1 t2 * projOp B

theorem op_rebase {T : Tab} {M B' : ℕ} (h : T.ok M = true) (hM : M < B') (S : ℕ) :
    op (T.rebase B') S = op T S :=
  op_congr fun p q => by unfold sem; rw [Tab.get_rebase h hM]

theorem N_ok (Q : CPar) (k : ℕ) (h : (Q.N (k + 1)).ok = true) : (Q.N k).ok = true :=
  mulStep_ok_left _ _ _ _ _ _ _ _ _ h

theorem N_sound (Q : CPar) (k : ℕ) (hA : Q.okA = true) (hN : (Q.N k).ok = true) (t1 t2 : ℝ)
    (h1 : |t1 - 4 * ((Q.a1 : ℝ) / Q.b1)| ≤ Q.h) (h2 : |t2 - 16 * ((Q.a2 : ℝ) / Q.b2)| ≤ Q.h) :
    ‖linOp Q.B t1 t2 ^ 2 ^ k - op (Q.N k).T Q.SC‖ ≤ ((Q.N k).err : ℝ) := by
  have hA' := hA
  unfold CPar.okA at hA'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hA'
  obtain ⟨⟨⟨⟨⟨⟨hN1, hM⟩, hSC, hc, hS⟩, hT⟩, hB'⟩, hL⟩, he⟩ := hA'
  have hSpos : 0 < Q.S := by rw [← hS]; positivity
  induction k with
  | zero =>
    have hm := (M_sound Q.toPar hM t1 t2 h1 h2).1
    have hp : ‖projOp Q.B - op (projTab Q.B) 1‖ ≤ ((0 : ℚ) : ℝ) := by unfold projOp; simp
    have := mulStep_sound Q.c 0 Q.S 1 68 1 28 Q.SC Q.M ⟨projTab Q.B, 0, true⟩ _ _ hc hSpos
      one_pos (by rw [hS, mul_one]) hm hp hN1
    rw [pow_zero, pow_one]
    show ‖linOp Q.B t1 t2 - op Q.L Q.SC‖ ≤ ((Q.e1 : ℚ) : ℝ)
    rw [← hL, op_rebase hT hB']
    exact le_trans this (by exact_mod_cast he)
  | succ k ih =>
    have ih' := ih (N_ok Q k hN)
    have := mulStep_sound Q.SC 0 Q.SC Q.SC 28 28 28 Q.SC (Q.N k) (Q.N k) _ _ hSC hSC hSC
      rfl ih' ih' hN
    rw [pow_succ, pow_mul, pow_two]
    exact this

/-- Norm of the `2^k`-th power of the linear period map. -/
theorem norm_pow_le (Q : CPar) (k : ℕ) (hA : Q.okA = true) (hok : Q.okN k = true) (t1 t2 : ℝ)
    (h1 : |t1 - 4 * ((Q.a1 : ℝ) / Q.b1)| ≤ Q.h) (h2 : |t2 - 16 * ((Q.a2 : ℝ) / Q.b2)| ≤ Q.h) :
    ‖linOp Q.B t1 t2 ^ 2 ^ k‖ ≤ (Q.nb k : ℝ) := by
  unfold CPar.okN at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hN, hn⟩ := hok
  have h := N_sound Q k hA hN t1 t2 h1 h2
  have h3 : ‖op (Q.N k).T Q.SC‖ ≤ ((Q.N k).T.nrmF : ℝ) / Q.SC := by
    refine le_trans (norm_op_le _ _) ?_
    have h' : ((Q.N k).T.nrm : ℝ) ≤ ((Q.N k).T.nrmF : ℝ) := by
      exact_mod_cast Tab.nrm_le_nrmF hn
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
  have e : linOp Q.B t1 t2 ^ 2 ^ k
      = op (Q.N k).T Q.SC + (linOp Q.B t1 t2 ^ 2 ^ k - op (Q.N k).T Q.SC) := by abel
  rw [e]
  refine le_trans (norm_add_le _ _) ?_
  unfold CPar.nb
  push_cast
  linarith

end LatticeFracture.Period

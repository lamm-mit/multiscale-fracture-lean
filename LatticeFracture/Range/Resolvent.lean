/-
Bounded inverse of `1 - L` at the nominal point of a contraction certificate, from seven
squarings of the coarse table of the linear period map.  The chain of squarings is checked
in two stages with a literal checkpoint table after four squarings, so that each kernel
computation stays small.
-/
import LatticeFracture.Range.BoxLine

namespace LatticeFracture.Cert

/-- Chain of squarings of a coarse table. -/
def sqN (SC : ℕ) (s : AState) : ℕ → AState
  | 0 => s
  | k + 1 => mulStep SC 0 SC SC 28 28 28 (sqN SC s k) (sqN SC s k)

def sqNb (SC : ℕ) (s : AState) (k : ℕ) : ℚ := ((sqN SC s k).T.nrmF : ℚ) / SC + (sqN SC s k).err

/-- Lower stage: four squarings from the coarse table, norm bounds, and the checkpoint: the
literal `L4` is the table after four squarings, with error at most `e4`. -/
def RCPar.okLo (Q : Range.RCPar) (b : List ℚ) (L4 : Tab) (e4 : ℚ) : Bool :=
  ((List.range 5).all fun k => Q.okN k && decide (Q.nb k ≤ b.getD k 0))
    && decide ((Q.N 4).T = L4) && decide ((Q.N 4).err ≤ e4)

/-- Middle stage: one squaring from a checkpoint `(L, e)` to the next checkpoint `(L', e')`,
with the norm bound `b` for the result. -/
def okS (SC : ℕ) (L : Tab) (e : ℚ) (L' : Tab) (e' b : ℚ) : Bool :=
  (sqN SC ⟨L, e, true⟩ 1).ok && decide ((sqN SC ⟨L, e, true⟩ 1).T = L')
    && decide ((sqN SC ⟨L, e, true⟩ 1).err ≤ e') && L'.nrmOK L' (2 ^ 28 - 1) (2 ^ 28 - 1)
    && decide ((L'.nrmF : ℚ) / SC + e' ≤ b)

/-- Top stage: one squaring from a checkpoint, with the norm bound `b` for the result. -/
def okTop (SC : ℕ) (L : Tab) (e b : ℚ) : Bool :=
  (sqN SC ⟨L, e, true⟩ 1).ok
    && (sqN SC ⟨L, e, true⟩ 1).T.nrmOK (sqN SC ⟨L, e, true⟩ 1).T (2 ^ 28 - 1) (2 ^ 28 - 1)
    && decide (sqNb SC ⟨L, e, true⟩ 1 ≤ b)

end LatticeFracture.Cert

namespace LatticeFracture.Range

open LatticeFracture.Cert Finset
open LatticeFracture.Period (E op norm_op_le mulStep_sound mulStep_ok_left)

theorem sqN_ok (SC : ℕ) (s : AState) (k : ℕ) (h : (sqN SC s (k + 1)).ok = true) :
    (sqN SC s k).ok = true :=
  mulStep_ok_left _ _ _ _ _ _ _ _ _ h

theorem sqN_sound (SC : ℕ) (hSC : 0 < SC) (s : AState) (X : E →L[ℝ] E)
    (h0 : ‖X - op s.T SC‖ ≤ (s.err : ℝ)) (k : ℕ) (hok : (sqN SC s k).ok = true) :
    ‖X ^ 2 ^ k - op (sqN SC s k).T SC‖ ≤ ((sqN SC s k).err : ℝ) := by
  induction k with
  | zero => rw [pow_zero, pow_one]; exact h0
  | succ k ih =>
    have ih' := ih (sqN_ok SC s k hok)
    have := mulStep_sound SC 0 SC SC 28 28 28 SC (sqN SC s k) (sqN SC s k) _ _ hSC hSC hSC
      rfl ih' ih' hok
    rw [pow_succ, pow_mul, pow_two]
    exact this

theorem sqN_norm (SC : ℕ) (hSC : 0 < SC) (s : AState) (X : E →L[ℝ] E)
    (h0 : ‖X - op s.T SC‖ ≤ (s.err : ℝ)) (k : ℕ) (hok : (sqN SC s k).ok = true)
    (hn : (sqN SC s k).T.nrmOK (sqN SC s k).T (2 ^ 28 - 1) (2 ^ 28 - 1) = true) :
    ‖X ^ 2 ^ k‖ ≤ (sqNb SC s k : ℝ) := by
  have h := sqN_sound SC hSC s X h0 k hok
  have h3 : ‖op (sqN SC s k).T SC‖ ≤ ((sqN SC s k).T.nrmF : ℝ) / SC := by
    refine le_trans (norm_op_le _ _) ?_
    have h' : ((sqN SC s k).T.nrm : ℝ) ≤ ((sqN SC s k).T.nrmF : ℝ) := by
      exact_mod_cast Tab.nrm_le_nrmF hn
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
  have e : X ^ 2 ^ k = op (sqN SC s k).T SC + (X ^ 2 ^ k - op (sqN SC s k).T SC) := by abel
  rw [e]
  refine le_trans (norm_add_le _ _) ?_
  unfold sqNb
  push_cast
  linarith

/-- **Bounded inverse at the nominal point of a contraction certificate**, from the stages
of the chain of six squarings (`64` periods). -/
theorem resolvent_of_chain (Q : RCPar) (hA : Q.okA = true) (b : List ℚ) (L4 : Tab) (e4 : ℚ)
    (L5 : Tab) (e5 : ℚ) (hLo : RCPar.okLo Q b L4 e4 = true)
    (hS : okS Q.SC L4 e4 L5 e5 (b.getD 5 0) = true) (hTop : okTop Q.SC L5 e5 (b.getD 6 0) = true)
    (hB : Q.B = 2 ^ 256) (hns : Q.ns = -1) (h0 : Q.h = 0) (C₀ : ℚ) (hb7 : b.getD 6 0 < 1)
    (hC : (1 + b.getD 0 0) * (1 + b.getD 1 0) * (1 + b.getD 2 0) * (1 + b.getD 3 0)
        * (1 + b.getD 4 0) * (1 + b.getD 5 0) ≤ C₀ * (1 - b.getD 6 0)) :
    IsUnit (1 - Lτ ((Q.toRPar.τn : ℝ) + Q.toRPar.t2n) Q.toRPar.τn)
    ∧ ∀ y : E, ‖y‖ ≤ (C₀ : ℝ) * ‖y - Lτ ((Q.toRPar.τn : ℝ) + Q.toRPar.t2n) Q.toRPar.τn y‖ := by
  set L := Lτ ((Q.toRPar.τn : ℝ) + Q.toRPar.t2n) Q.toRPar.τn with hL
  have h1 : |(Q.toRPar.τn : ℝ) - 2 ^ Q.kA * ((Q.a1 : ℝ) / Q.b1)| ≤ Q.h := by
    rw [h0]; unfold RPar.τn; push_cast; simp
  have h2 : |(Q.toRPar.t2n : ℝ) - 2 ^ Q.kB * ((Q.a2 : ℝ) / Q.b2)| ≤ Q.h := by
    rw [h0]; unfold RPar.t2n; push_cast; simp
  have eL : L = linOpN Q.B Q.ns (Q.toRPar.τn : ℝ) (Q.toRPar.t2n : ℝ) := by
    rw [hL, hB, hns]; unfold Lτ; congr 1; ring
  unfold RCPar.okLo at hLo
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hLo
  obtain ⟨⟨lo, hT4⟩, he4⟩ := hLo
  unfold okS at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨o5, hT5⟩, he5⟩, n5⟩, b5⟩ := hS
  unfold okTop at hTop
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hTop
  obtain ⟨⟨o6, n6⟩, b6⟩ := hTop
  have hSC : 0 < Q.SC := by
    have hA' := hA
    unfold RCPar.okA at hA'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hA'
    exact hA'.1.1.1.1.2.1
  have klo : ∀ k, k < 5 → ‖L ^ 2 ^ k‖ ≤ ((b.getD k 0 : ℚ) : ℝ) := by
    intro k hk
    have := Rnorm_pow_le Q k hA (lo k hk).1 _ _ h1 h2
    rw [eL]
    exact le_trans this (by exact_mod_cast (lo k hk).2)
  have h16 : ‖L ^ 2 ^ 4 - op (⟨L4, e4, true⟩ : AState).T Q.SC‖
      ≤ (((⟨L4, e4, true⟩ : AState).err : ℚ) : ℝ) := by
    have hN : (Q.N 4).ok = true := by
      have := (lo 4 (by norm_num)).1
      unfold RCPar.okN at this
      simp only [Bool.and_eq_true] at this
      exact this.1
    have := RN_sound Q 4 hA hN _ _ h1 h2
    rw [← eL, hT4] at this
    exact le_trans this (by exact_mod_cast he4)
  have h32 : ‖L ^ 2 ^ 5 - op (⟨L5, e5, true⟩ : AState).T Q.SC‖
      ≤ (((⟨L5, e5, true⟩ : AState).err : ℚ) : ℝ) := by
    have := sqN_sound Q.SC hSC ⟨L4, e4, true⟩ (L ^ 2 ^ 4) h16 1 o5
    rw [← pow_mul, ← pow_add, hT5] at this
    exact le_trans this (by exact_mod_cast he5)
  have k5 : ‖L ^ 2 ^ 5‖ ≤ ((b.getD 5 0 : ℚ) : ℝ) := by
    have h3 : ‖op L5 Q.SC‖ ≤ (L5.nrmF : ℝ) / Q.SC := by
      refine le_trans (norm_op_le _ _) ?_
      have h' : (L5.nrm : ℝ) ≤ (L5.nrmF : ℝ) := by exact_mod_cast Tab.nrm_le_nrmF n5
      exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
    have e : L ^ 2 ^ 5 = op L5 Q.SC + (L ^ 2 ^ 5 - op L5 Q.SC) := by abel
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    have hb : (((L5.nrmF : ℚ) / Q.SC + e5 : ℚ) : ℝ) ≤ ((b.getD 5 0 : ℚ) : ℝ) := by
      exact_mod_cast b5
    push_cast at hb
    have h32' : ‖L ^ 2 ^ 5 - op L5 Q.SC‖ ≤ (e5 : ℝ) := h32
    linarith
  have k6 : ‖L ^ 2 ^ 6‖ ≤ ((b.getD 6 0 : ℚ) : ℝ) := by
    have := sqN_norm Q.SC hSC ⟨L5, e5, true⟩ (L ^ 2 ^ 5) h32 1 o6 n6
    rw [← pow_mul, ← pow_add] at this
    exact le_trans this (by exact_mod_cast b6)
  have key : ∀ k, k ≤ 6 → ‖L ^ 2 ^ k‖ ≤ (((fun k => b.getD k 0) k : ℚ) : ℝ) := by
    intro k hk
    by_cases h5 : k < 5
    · exact klo k h5
    · rcases (by omega : k = 5 ∨ k = 6) with rfl | rfl
      · exact k5
      · exact k6
  exact resolvent_of_pows L (fun k => b.getD k 0) key C₀ hb7 hC

end LatticeFracture.Range

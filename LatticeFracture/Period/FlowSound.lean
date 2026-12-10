/-
The Horner table approximates the exponential of the generator: packaging as an `AState`.
-/
import LatticeFracture.Period.ChainSound

namespace LatticeFracture.Cert

/-- Horner table of degree `J` for `exp ((a / b) (G / g))` with the complete error bound
(rounding defects and Taylor tail) and all side conditions. -/
def expState (G : Tab) (g a b S : ℕ) (offH : ℤ) (lenH : ℕ) (MG tH tD : ℕ) (α : ℚ) (J : ℕ) : AState :=
  let h := horner G g a b S offH lenH MG tH tD α J J
  let r : ℚ := (a : ℚ) / b * α
  { T := h.H
    err := h.err + 2 * r ^ (J + 1) / (J + 1).factorial
    ok := h.ok && decide ((G.nrm : ℚ) / g ≤ α) && decide (2 * r ≤ J + 2)
      && decide (offH ≤ 0 ∧ 0 < offH + lenH ∧ S < G.B ∧ 2 ≤ G.rows.length)
      && decide (0 < g ∧ 0 < b ∧ 0 < S) }

end LatticeFracture.Cert

namespace LatticeFracture.Period

open LatticeFracture.Cert

theorem op_ofFn_one (B S : ℕ) (offH : ℤ) (lenH : ℕ) (lo : ℤ) (n : ℕ) (hn : 2 ≤ n) (hS : 0 < S)
    (hSB : S < B) (h1 : offH ≤ 0) (h2 : 0 < offH + lenH) :
    op (Tab.ofFn B (fun p q => if p = q then (S : ℤ) else 0) offH lenH lo n) S = 1 := by
  show _ = ContinuousLinearMap.id ℝ E
  rw [← KOp_one]
  apply KOp_congr
  intro p q
  unfold sem
  rw [Tab.get_ofFn B _ offH lenH lo n hn]
  · have : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    split_ifs <;> simp [this]
  · intro p q
    split_ifs
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hSB
    · simpa using (by omega : 0 < B)
  · intro p q h
    rw [if_neg]; omega
  · intro p _ q
    by_cases h : p = q
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · intro p _ q
    by_cases h : p = q
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

/-- **The Horner table approximates the flow.** -/
theorem expState_sound (G : Tab) (g a b S : ℕ) (offH : ℤ) (lenH : ℕ) (MG tH tD : ℕ) (α : ℚ) (J : ℕ)
    (hok : (expState G g a b S offH lenH MG tH tD α J).ok = true) :
    ‖NormedSpace.exp (((a : ℝ) / b) • op G g) - op (expState G g a b S offH lenH MG tH tD α J).T S‖
      ≤ ((expState G g a b S offH lenH MG tH tD α J).err : ℝ) := by
  have hokeq : (expState G g a b S offH lenH MG tH tD α J).ok
      = ((horner G g a b S offH lenH MG tH tD α J J).ok && decide ((G.nrm : ℚ) / g ≤ α)
        && decide (2 * ((a : ℚ) / b * α) ≤ J + 2)
        && decide (offH ≤ 0 ∧ 0 < offH + lenH ∧ S < G.B ∧ 2 ≤ G.rows.length)
        && decide (0 < g ∧ 0 < b ∧ 0 < S)) := rfl
  rw [hokeq] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hh, hα⟩, hr⟩, h1, h2, hSB, hrows⟩, hg, hb, hS⟩ := hok
  have hαr : ‖op G g‖ ≤ (α : ℝ) := by
    refine le_trans (norm_op_le G g) ?_
    have : (((G.nrm : ℚ) / g : ℚ) : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    simpa using this
  have hα0 : (0 : ℝ) ≤ α := le_trans (norm_nonneg _) hαr
  have h0 : op (horner G g a b S offH lenH MG tH tD α J 0).H S = 1 :=
    op_ofFn_one G.B S offH lenH G.lo G.rows.length hrows hS hSB h1 h2
  have hs := horner_sound G g a b S offH lenH MG tH tD α J hg hb hS hαr h0 J le_rfl hh
  set x : E →L[ℝ] E := ((a : ℝ) / b) • op G g with hx
  have hxn : ‖x‖ ≤ (a : ℝ) / b * α := by
    rw [hx, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hαr (by positivity)
  have hr' : 2 * ((a : ℝ) / b * α) ≤ ((J + 1 : ℕ) : ℝ) + 1 := by
    have : ((2 * ((a : ℚ) / b * α) : ℚ) : ℝ) ≤ ((J + 2 : ℚ) : ℝ) := by exact_mod_cast hr
    push_cast at this ⊢
    linarith
  have ht := norm_exp_sub_partial_le x (Nat.succ_pos J) hxn hr'
  rw [← hpoly_top x J] at ht
  have herr : (expState G g a b S offH lenH MG tH tD α J).err
      = (horner G g a b S offH lenH MG tH tD α J J).err
        + 2 * ((a : ℚ) / b * α) ^ (J + 1) / (J + 1).factorial := rfl
  have hT : (expState G g a b S offH lenH MG tH tD α J).T
      = (horner G g a b S offH lenH MG tH tD α J J).H := rfl
  rw [herr, hT]
  have e : NormedSpace.exp x - op (horner G g a b S offH lenH MG tH tD α J J).H S
      = (NormedSpace.exp x - hpoly x J J)
        + (hpoly x J J - op (horner G g a b S offH lenH MG tH tD α J J).H S) := by abel
  rw [e]
  refine le_trans (norm_add_le _ _) ?_
  push_cast
  rw [Nat.succ_eq_add_one] at ht
  linarith

end LatticeFracture.Period

/-
Soundness of the rounded table product: error bookkeeping of `mulStep`.
-/
import LatticeFracture.Period.Chain
import LatticeFracture.Period.HornerSound

namespace LatticeFracture.Period

open LatticeFracture.Cert

/-- Error of a product of two approximations plus a rounding defect. -/
theorem mul_approx_bound {𝔸 : Type*} [NormedRing 𝔸] (P Q A C R : 𝔸) (ea eb nA nC d : ℝ)
    (hP : ‖P - A‖ ≤ ea) (hQ : ‖Q - C‖ ≤ eb) (hA : ‖A‖ ≤ nA) (hC : ‖C‖ ≤ nC)
    (hd : ‖A * C - R‖ ≤ d) : ‖P * Q - R‖ ≤ ea * (nC + eb) + nA * eb + d := by
  have e : P * Q - R = (P - A) * Q + A * (Q - C) + (A * C - R) := by noncomm_ring
  have hQn : ‖Q‖ ≤ nC + eb := by
    have : Q = C + (Q - C) := by abel
    rw [this]
    exact le_trans (norm_add_le _ _) (add_le_add hC hQ)
  have hea : 0 ≤ ea := le_trans (norm_nonneg _) hP
  have hnA : 0 ≤ nA := le_trans (norm_nonneg _) hA
  rw [e]
  refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) (add_le_add ?_ ?_)) hd)
  · exact le_trans (norm_mul_le _ _) (mul_le_mul hP hQn (norm_nonneg _) hea)
  · exact le_trans (norm_mul_le _ _) (mul_le_mul hA hQ (norm_nonneg _) hnA)

/-- **Soundness of the rounded product.** -/
theorem mulStep_sound (c h SA SC tA tC tR S' : ℕ) (a b : AState) (P Q : E →L[ℝ] E)
    (hc : 0 < c) (hSA : 0 < SA) (hSC : 0 < SC) (hS : S' * c = SA * SC)
    (hP : ‖P - op a.T SA‖ ≤ (a.err : ℝ)) (hQ : ‖Q - op b.T SC‖ ≤ (b.err : ℝ))
    (hok : (mulStep c h SA SC tA tC tR a b).ok = true) :
    ‖P * Q - op (mulStep c h SA SC tA tC tR a b).T S'‖
      ≤ ((mulStep c h SA SC tA tC tR a b).err : ℝ) := by
  set A := a.T with hAd
  set C := b.T with hCd
  set lo := min A.lo (C.lo - (A.off + A.len - 1)) with hlo
  set n := (max (A.lo + A.rows.length) (C.lo + C.rows.length - A.off) - lo).toNat with hn
  set X := A.mul C lo n with hXd
  set R0 := X.rnd c tR X.off X.len with hR0
  set fr := R0.autoFrame h with hfr
  set R := R0.crop fr.1 fr.2 with hRd
  set D := Tab.lin 1 X c R.neg with hDd
  set tD := c.log2 + h + 2 with htD
  set W := D.nrmW tD with hWd
  set MA := 2 ^ tA - 1 with hMA
  set MC := 2 ^ tC - 1 with hMC
  set MR := 2 ^ tR - 1 with hMR
  set MX := up (A.len * (MA * MC)) with hMX
  have hT : (mulStep c h SA SC tA tC tR a b).T = R := rfl
  have herr : (mulStep c h SA SC tA tC tR a b).err
      = a.err * ((C.nrmF : ℚ) / SC + b.err) + (A.nrmF : ℚ) / SA * b.err
        + (W.nrmF : ℚ) / (SA * SC) := rfl
  have hokeq : (mulStep c h SA SC tA tC tR a b).ok
      = (a.ok && b.ok && A.mulOK C lo n MA MC && Tab.linOK 1 X c R.neg MX MR
        && D.nrmOK W (up (MX + c * MR)) (2 ^ tD - 1) && A.nrmOK A MA MA && C.nrmOK C MC MC) := rfl
  rw [hokeq] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨-, hmul⟩, hlin⟩, hnD⟩, hnA⟩, hnC⟩ := hok
  have hX := op_mul hmul SA SC
  have hD := op_lin hlin (SA * SC)
  rw [op_neg, ← hS, op_scale R S' c, hS] at hD
  have nb : ∀ {T V : Tab} {Mt Mw : ℕ} (S : ℕ), Tab.nrmOK T V Mt Mw = true →
      ‖op T S‖ ≤ (V.nrmF : ℝ) / S := by
    intro T V Mt Mw S hn
    refine le_trans (norm_op_le T S) ?_
    have h' : (T.nrm : ℝ) ≤ (V.nrmF : ℝ) := by exact_mod_cast Tab.nrm_le_nrmF hn
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
  have hDn := nb (SA * SC) hnD
  have hd : ‖op A SA * op C SC - op R S'‖ ≤ (W.nrmF : ℝ) / ((SA * SC : ℕ) : ℝ) := by
    have e : op A SA * op C SC - op R S' = op D (SA * SC) := by
      rw [hD, hX]
      have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
      rw [smul_neg, smul_smul, mul_inv_cancel₀ hc']
      simp only [Nat.cast_one, one_smul]
      rfl
    rw [e]; exact hDn
  have key := mul_approx_bound P Q (op A SA) (op C SC) (op R S') a.err b.err
    ((A.nrmF : ℝ) / SA) ((C.nrmF : ℝ) / SC) _ hP hQ (nb SA hnA) (nb SC hnC) hd
  rw [hT, herr]
  refine le_trans key (le_of_eq ?_)
  push_cast
  ring

end LatticeFracture.Period

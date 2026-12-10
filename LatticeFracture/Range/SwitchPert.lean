/-
Dependence of the period map on the switch time, to second order (switching bond `-1`,
general period).  The first-order term is `δ (A₁ - A₂)` applied to the state at the switch;
`A₁ - A₂` only sees the strain of bond `-1` minus the threshold, which is tiny there.
Port of `Period/SwitchPert`; the nearby period map is factored without inverse flows.
-/
import LatticeFracture.Range.PointCert
import LatticeFracture.Period.SwitchPert

namespace LatticeFracture.Range

open LatticeFracture.Cert
open LatticeFracture.Period (E genOp shiftOp op one op_one_apply norm_op_one_le op_mul op_lin
  op_neg op_widen op_scale norm_op_le gen_apply_zero gen_apply_u gen_apply_v
  exp_apply_zero exp_add_smul exp_pair_le norm_genOp_le)

/-- Residual bound valid for all switch times within `hb` of the nominal one. -/
def RPCert.resB (c : RPCert) (hb : ℚ) : ℚ :=
  c.res + 3
    * (5 * (hb * Cert.Par.alpha) ^ 2 * (((c.P.E1.T.nrmF : ℚ) / c.P.S + c.P.E1.err) * c.xn)
      + hb * (3 / 4) * (8 / 3 * (c.P.E1.err * c.xn) + |c.sv - 1|))

def RPCert.epsB (c : RPCert) (hb : ℚ) : ℚ := 141 * c.resB hb / (1 - 9 / 10)

def RPCert.okB (c : RPCert) (hb : ℚ) : Bool :=
  c.ok && decide (hb * Cert.Par.alpha ≤ 1 / 2)

theorem shiftTab_nrm : (shiftTab (2 ^ 256)).nrm ≤ 5 := by decide +kernel

theorem norm_shiftOp_le : ‖shiftOp (2 ^ 256)‖ ≤ 1 := by
  refine le_trans (norm_op_le _ 5) ?_
  have h : ((shiftTab (2 ^ 256)).nrm : ℝ) ≤ 5 := by exact_mod_cast shiftTab_nrm
  refine le_trans (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ ((5 : ℕ) : ℝ))) ?_
  norm_num

private theorem hB : 1535 < 2 ^ 256 := by norm_num

/-- The difference of the two generators only sees the strain of bond `-1`. -/
theorem gen_diff_norm (z : E) :
    ‖(genOp (2 ^ 256) (-1) - genOp (2 ^ 256) 0) z‖ ≤ 3 / 4 * |ℓs z - z 0| := by
  have hd := abs_nonneg (ℓs z - z 0)
  have u1 := le_abs_self (ℓs z - z 0)
  have u2 := neg_abs_le (ℓs z - z 0)
  rw [E.norm_le (by positivity)]
  intro p
  simp only [ContinuousLinearMap.sub_apply, E.sub_apply]
  rcases idx_cases p with rfl | ⟨n, c, hc, rfl⟩
  · have a1 : genOp (2 ^ 256) (-1) z 0 = 0 := gen_apply_zero hB (Or.inr (Or.inl rfl)) z
    have a2 : genOp (2 ^ 256) 0 z 0 = 0 := gen_apply_zero hB (Or.inr (Or.inr rfl)) z
    rw [a1, a2, sub_self, abs_zero]; positivity
  rcases hc with rfl | rfl
  · have a1 : genOp (2 ^ 256) (-1) z (idxOf n 0) = _ := gen_apply_u hB (Or.inr (Or.inl rfl)) z n
    have a2 : genOp (2 ^ 256) 0 z (idxOf n 0) = _ := gen_apply_u hB (Or.inr (Or.inr rfl)) z n
    rw [a1, a2, sub_self, abs_zero]; positivity
  · have a1 : genOp (2 ^ 256) (-1) z (idxOf n 1) = _ := gen_apply_v hB (Or.inr (Or.inl rfl)) z n
    have a2 : genOp (2 ^ 256) 0 z (idxOf n 1) = _ := gen_apply_v hB (Or.inr (Or.inr rfl)) z n
    rw [a1, a2]
    unfold ℓs at hd u1 u2 ⊢
    by_cases h2 : n = -1
    · subst h2
      norm_num [cR, cD, cL, cO, idxOf]
      rw [abs_le]; constructor <;> linarith
    by_cases h1 : n = 0
    · subst h1
      norm_num [cR, cD, cL, cO, idxOf]
      rw [abs_le]; constructor <;> linarith
    have e : (cR (-1) n : ℝ) / 300 * z (idxOf (n + 1) 0) + (cD (-1) n : ℝ) / 300 * z (idxOf n 0)
          + (cL (-1) n : ℝ) / 300 * z (idxOf (n - 1) 0) + (cO (-1) n : ℝ) / 300 * z 0
        = (cR 0 n : ℝ) / 300 * z (idxOf (n + 1) 0) + (cD 0 n : ℝ) / 300 * z (idxOf n 0)
          + (cL 0 n : ℝ) / 300 * z (idxOf (n - 1) 0) + (cO 0 n : ℝ) / 300 * z 0 := by
      unfold cR cD cL cO
      split_ifs <;> first | (exfalso; omega) | rfl
    rw [e, sub_self, abs_zero]; positivity

/-- The facts behind a point certificate at its nominal switch time. -/
theorem point_facts (c : RPCert) (hok : c.ok = true) (T τ : ℝ)
    (h1 : |τ - 2 ^ c.P.kA * ((c.P.a1 : ℝ) / c.P.b1)| ≤ c.P.h)
    (h2 : |T - τ - 2 ^ c.P.kB * ((c.P.a2 : ℝ) / c.P.b2)| ≤ c.P.h) :
    xt c 0 = 1 ∧ ‖xt c‖ ≤ (c.xn : ℝ) ∧ ‖Mτ T τ (xt c) - xt c‖ ≤ (c.res : ℝ)
    ∧ ‖Mτ T τ - op c.P.M.T c.P.S‖ ≤ (c.P.M.err : ℝ)
    ∧ ‖NormedSpace.exp (τ • genOp (2 ^ 256) (-1)) - op c.P.E1.T c.P.S‖ ≤ (c.P.E1.err : ℝ)
    ∧ ‖op c.P.E1.T c.P.S‖ ≤ (c.P.E1.T.nrmF : ℝ) / c.P.S
    ∧ ℓs (op c.P.E1.T c.P.S (xt c)) = (c.sv : ℝ) := by
  unfold RPCert.ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hB, hns⟩, hmul⟩, hlin⟩, hw1, hw2, hw3, hw4⟩, hD⟩, hV⟩, hV0⟩, hmulE⟩, hZ⟩, hnE⟩ := hok
  have hS : 0 < c.P.S := by
    unfold RPar.okM at hM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
    exact hM.2.1
  have hSr : (0 : ℝ) < c.P.S := by exact_mod_cast hS
  obtain ⟨sM, sE⟩ := RM_sound c.P hM τ (T - τ) h1 h2
  rw [hB, hns] at sM sE
  have hx0 : xt c 0 = 1 := by
    unfold xt
    rw [op_one_apply hV, hV0]
    push_cast
    exact div_self hSr.ne'
  have hxn : ‖xt c‖ ≤ (c.xn : ℝ) := by
    unfold xt RPCert.xn
    push_cast
    exact norm_op_one_le hV _
  have hX : op c.X (c.P.S * c.P.S) = (op c.P.M.T c.P.S).comp (op c.V c.P.S) := op_mul hmul _ _
  have hDop : op c.D (c.P.S * c.P.S) one = op c.P.M.T c.P.S (xt c) - xt c := by
    have := op_lin hlin (c.P.S * c.P.S)
    rw [op_neg, op_widen c.V _ _ _ hw1 hw2 hw3 hw4, op_scale c.V c.P.S c.P.S, hX] at this
    unfold RPCert.D xt
    rw [this]
    simp only [Nat.cast_one, one_smul, smul_neg, smul_smul, mul_inv_cancel₀ hSr.ne']
    rfl
  have hres0 : ‖op c.P.M.T c.P.S (xt c) - xt c‖ ≤ (c.D.rsMax : ℝ) / (c.P.S * c.P.S) := by
    rw [← hDop]
    have := norm_op_one_le hD (c.P.S * c.P.S)
    push_cast at this
    exact this
  have hres : ‖Mτ T τ (xt c) - xt c‖ ≤ (c.res : ℝ) := by
    have e : Mτ T τ (xt c) - xt c
        = (Mτ T τ - op c.P.M.T c.P.S) (xt c) + (op c.P.M.T c.P.S (xt c) - xt c) := by
      simp only [ContinuousLinearMap.sub_apply]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    have h3 : ‖(Mτ T τ - op c.P.M.T c.P.S) (xt c)‖ ≤ (c.P.M.err : ℝ) * (c.xn : ℝ) :=
      le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul sM hxn (norm_nonneg _) (le_trans (norm_nonneg _) sM))
    have er : (c.res : ℝ)
        = (c.D.rsMax : ℝ) / (c.P.S * c.P.S) + (c.P.M.err : ℝ) * (c.xn : ℝ) := by
      unfold RPCert.res; push_cast; ring
    rw [er]
    linarith [h3, hres0]
  have hZop : op c.Z (c.P.S * c.P.S) one = op c.P.E1.T c.P.S (xt c) := by
    have : op c.Z (c.P.S * c.P.S) = (op c.P.E1.T c.P.S).comp (op c.V c.P.S) := op_mul hmulE _ _
    rw [this]; rfl
  have hsv : ℓs (op c.P.E1.T c.P.S (xt c)) = (c.sv : ℝ) := by
    rw [← hZop]
    unfold ℓs RPCert.sv
    rw [op_one_apply hZ, op_one_apply hZ]
    push_cast
    ring
  have hEn : ‖op c.P.E1.T c.P.S‖ ≤ (c.P.E1.T.nrmF : ℝ) / c.P.S := by
    refine le_trans (norm_op_le _ _) ?_
    have h' : (c.P.E1.T.nrm : ℝ) ≤ (c.P.E1.T.nrmF : ℝ) := by exact_mod_cast Tab.nrm_le_nrmF hnE
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
  exact ⟨hx0, hxn, hres, sM, sE, hEn, hsv⟩

/-- The period map at a nearby switch time, factored through the nominal one. -/
theorem Mτ_factor (T τc δ : ℝ) :
    Mτ T (τc + δ) - Mτ T τc
      = shiftOp (2 ^ 256) * NormedSpace.exp ((T - τc) • genOp (2 ^ 256) 0)
        * (NormedSpace.exp ((-δ) • genOp (2 ^ 256) 0) * NormedSpace.exp (δ • genOp (2 ^ 256) (-1))
          - 1)
        * NormedSpace.exp (τc • genOp (2 ^ 256) (-1)) := by
  unfold Mτ periodOpN
  have e0 : ((-1 : ℤ) + 1) = 0 := by norm_num
  rw [e0]
  set A := genOp (2 ^ 256) (-1)
  set Bo := genOp (2 ^ 256) 0
  clear_value A Bo
  have e1 : NormedSpace.exp ((T - (τc + δ)) • Bo)
      = NormedSpace.exp ((T - τc) • Bo) * NormedSpace.exp ((-δ) • Bo) := by
    have e := exp_add_smul Bo (T - τc) (-δ)
    have e' : T - τc + -δ = T - (τc + δ) := by ring
    rw [e'] at e; exact e
  have e2 : NormedSpace.exp ((τc + δ) • A) = NormedSpace.exp (δ • A) * NormedSpace.exp (τc • A) := by
    have e := exp_add_smul A δ τc
    rw [add_comm δ τc] at e; exact e
  rw [e1, e2]
  generalize NormedSpace.exp ((T - τc) • Bo) = a
  generalize NormedSpace.exp (τc • A) = b
  generalize NormedSpace.exp ((-δ) • Bo) = f
  generalize NormedSpace.exp (δ • A) = g
  generalize shiftOp (2 ^ 256) = s
  noncomm_ring

/-- **Distance to the periodic orbit, uniformly near the nominal switch time.** -/
theorem point_sound_bracket (c : RPCert) (hb : ℚ) (hok : c.okB hb = true) (T τc τ : ℝ)
    (hτ : Contr T τ) (hτc0 : 0 ≤ T - τc) (hτc1 : T - τc ≤ 57 / 250)
    (h1 : |τc - 2 ^ c.P.kA * ((c.P.a1 : ℝ) / c.P.b1)| ≤ c.P.h)
    (h2 : |T - τc - 2 ^ c.P.kB * ((c.P.a2 : ℝ) / c.P.b2)| ≤ c.P.h)
    (hδ : |τ - τc| ≤ (hb : ℝ)) :
    xt c 0 = 1 ∧ ‖xstar T τ - xt c‖ ≤ (c.epsB hb : ℝ) := by
  unfold RPCert.okB at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hok, hr⟩ := hok
  obtain ⟨hx0, hxn, hres, sM, sE, hEn, hsv⟩ := point_facts c hok T τc h1 h2
  refine ⟨hx0, ?_⟩
  set A := genOp (2 ^ 256) (-1) with hA
  set Bo := genOp (2 ^ 256) 0 with hBo
  have nA : ‖A‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inl rfl))
  have nB : ‖Bo‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inr rfl))
  have one_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set δ := τ - τc with hδdef
  have hτe : τ = τc + δ := by rw [hδdef]; ring
  have hb0 : (0 : ℝ) ≤ hb := le_trans (abs_nonneg _) hδ
  have hrr : (hb : ℝ) * (437 / 100) ≤ 1 / 2 := by
    have : ((hb * Cert.Par.alpha : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hr
    unfold Cert.Par.alpha at this; push_cast at this; exact this
  set x := xt c with hx
  set z := NormedSpace.exp (τc • A) x with hz
  -- the state at the switch
  have hz0 : z 0 = 1 := by rw [hz, exp_apply_zero hB (Or.inr (Or.inl rfl)), hx0]
  have hzd : ‖z - op c.P.E1.T c.P.S x‖ ≤ (c.P.E1.err : ℝ) * (c.xn : ℝ) := by
    have e : z - op c.P.E1.T c.P.S x = (NormedSpace.exp (τc • A) - op c.P.E1.T c.P.S) x := by
      simp only [ContinuousLinearMap.sub_apply, hz]
    rw [e]
    exact le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul sE hxn (norm_nonneg _) (le_trans (norm_nonneg _) sE))
  have hxn0 : (0 : ℝ) ≤ c.xn := le_trans (norm_nonneg _) hxn
  have hE0 : (0 : ℝ) ≤ c.P.E1.err := le_trans (norm_nonneg _) sE
  have hzn : ‖z‖ ≤ ((c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ)) * (c.xn : ℝ) := by
    have e : z = op c.P.E1.T c.P.S x + (z - op c.P.E1.T c.P.S x) := by abel
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    have := le_trans (ContinuousLinearMap.le_opNorm (op c.P.E1.T c.P.S) x)
      (mul_le_mul hEn hxn (norm_nonneg _) (le_trans (norm_nonneg _) hEn))
    linarith
  have hls : |ℓs z - z 0| ≤ 8 / 3 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)) + |(c.sv : ℝ) - 1| := by
    rw [hz0]
    have t1 := abs_ℓs_sub_le z (op c.P.E1.T c.P.S x)
    rw [hsv] at t1
    have e : ℓs z - 1 = (ℓs z - (c.sv : ℝ)) + ((c.sv : ℝ) - 1) := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    have := mul_le_mul_of_nonneg_left hzd (by norm_num : (0 : ℝ) ≤ 8 / 3)
    linarith
  -- the perturbation of the period map
  set P := NormedSpace.exp ((-δ) • Bo) * NormedSpace.exp (δ • A) with hP
  have hpair := exp_pair_le one_le A Bo δ (437 / 100) ((hb : ℝ) * (437 / 100)) nA nB
    (mul_le_mul_of_nonneg_right hδ (by norm_num)) hrr
  have hPz : ‖(P - 1) z‖ ≤ 5 * ((hb : ℝ) * (437 / 100)) ^ 2
        * (((c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ)) * (c.xn : ℝ))
      + (hb : ℝ) * (3 / 4) * (8 / 3 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)) + |(c.sv : ℝ) - 1|) := by
    have e : (P - 1) z = (P - 1 - δ • (A - Bo)) z + δ • ((A - Bo) z) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      exact mul_le_mul hpair hzn (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      have g := gen_diff_norm z
      calc |δ| * ‖(A - Bo) z‖ ≤ (hb : ℝ) * (3 / 4 * |ℓs z - z 0|) :=
            mul_le_mul hδ g (norm_nonneg _) hb0
        _ ≤ (hb : ℝ) * (3 / 4 * (8 / 3 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)) + |(c.sv : ℝ) - 1|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hls (by norm_num)) hb0
        _ = _ := by ring
  have hb' : ‖NormedSpace.exp ((T - τc) • Bo)‖ ≤ 3 := by
    have hn : ‖(T - τc) • Bo‖ ≤ (T - τc) * (437 / 100) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτc0]
      exact mul_le_mul_of_nonneg_left nB hτc0
    have := Period.norm_exp_le_of one_le _ hn (by linarith)
    linarith
  have hdiff : ‖(Mτ T τ - Mτ T τc) x‖ ≤ 3
      * (5 * ((hb : ℝ) * (437 / 100)) ^ 2
          * (((c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ)) * (c.xn : ℝ))
        + (hb : ℝ) * (3 / 4) * (8 / 3 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)) + |(c.sv : ℝ) - 1|)) := by
    rw [hτe, Mτ_factor T τc δ]
    have e : (shiftOp (2 ^ 256) * NormedSpace.exp ((T - τc) • Bo) * (P - 1)
        * NormedSpace.exp (τc • A)) x
        = (shiftOp (2 ^ 256) * NormedSpace.exp ((T - τc) • Bo)) ((P - 1) z) := rfl
    rw [e]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    have nn : ‖shiftOp (2 ^ 256) * NormedSpace.exp ((T - τc) • Bo)‖ ≤ 3 := by
      refine le_trans (norm_mul_le _ _) ?_
      have := mul_le_mul norm_shiftOp_le hb' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    exact mul_le_mul nn hPz (norm_nonneg _) (by norm_num)
  have hresτ : ‖Mτ T τ x - x‖ ≤ (c.resB hb : ℝ) := by
    have e : Mτ T τ x - x = (Mτ T τ - Mτ T τc) x + (Mτ T τc x - x) := by
      simp only [ContinuousLinearMap.sub_apply]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    have er : (c.resB hb : ℝ) = (c.res : ℝ)
        + 3
          * (5 * ((hb : ℝ) * (437 / 100)) ^ 2
              * (((c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ)) * (c.xn : ℝ))
            + (hb : ℝ) * (3 / 4)
              * (8 / 3 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)) + |(c.sv : ℝ) - 1|)) := by
      unfold RPCert.resB Cert.Par.alpha; push_cast; ring
    rw [er]
    linarith
  refine le_trans (xstar_apost hτ x hx0) ?_
  have ee : (c.epsB hb : ℝ) = 141 * (c.resB hb : ℝ) / (1 - 9 / 10) := by
    unfold RPCert.epsB; push_cast; ring
  rw [ee]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith

end LatticeFracture.Range

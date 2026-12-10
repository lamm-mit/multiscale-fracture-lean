/-
Dependence of the period map on the switch time, to second order.  The first-order term is
`δ (A₁ - A₂)` applied to the state at the switch; `A₁ - A₂` only sees the strain of bond `-2`
minus the threshold, which is tiny there.  This gives a sharp bound for the distance of one
approximate fixed point to the periodic orbits of all switch times in a small interval.
-/
import LatticeFracture.Period.PointCert

namespace LatticeFracture.Cert

/-- Residual bound valid for all switch times within `hb` of the nominal one. -/
def PCert.resB (c : PCert) (hb : ℚ) : ℚ :=
  c.res + ((c.P.M.T.nrmF : ℚ) / c.P.S + c.P.M.err) * 4
    * (5 * (hb * Par.alpha) ^ 2 * (((c.P.E1.T.nrmF : ℚ) / c.P.S + c.P.E1.err) * c.xn)
      + hb * (9 / 20) * (40 / 9 * (c.P.E1.err * c.xn) + |c.sv - 1|))

def PCert.epsB (c : PCert) (hb : ℚ) : ℚ := 141 * c.resB hb / (1 - 807 / 1000)

def PCert.okB (c : PCert) (hb : ℚ) : Bool :=
  c.ok && c.P.M.T.nrmOK c.P.M.T PCert.MA PCert.MA && decide (hb * Par.alpha ≤ 1 / 2)

end LatticeFracture.Cert

namespace LatticeFracture.Period

open LatticeFracture.Cert

section abstract

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem exp_add_smul (A : 𝔸) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  have hc : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
  have hball : ∀ y : 𝔸, y ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℝ 𝔸).radius := by
    intro y
    rw [NormedSpace.expSeries_radius_eq_top ℝ 𝔸]
    simp
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc (hball _) (hball _), ← add_smul]

theorem norm_exp_le_of (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) {r : ℝ} (hr : ‖x‖ ≤ r) (hr1 : r ≤ 1) :
    ‖NormedSpace.exp x‖ ≤ 1 + 2 * r := by
  have := norm_exp_sub_one_le x hr hr1
  have e : NormedSpace.exp x = 1 + (NormedSpace.exp x - 1) := by abel
  rw [e]
  exact le_trans (norm_add_le _ _) (add_le_add h1 this)

theorem norm_exp_sub_one_sub_le (x : 𝔸) {r : ℝ} (hr : ‖x‖ ≤ r) (hr1 : r ≤ 1) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ r ^ 2 := by
  have := norm_exp_sub_partial_le x (N := 2) (by norm_num) hr (by push_cast; linarith)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add, pow_zero,
    pow_one, Nat.cast_one, inv_one, one_smul, Nat.succ_eq_add_one, mul_one] at this
  have e : NormedSpace.exp x - 1 - x = NormedSpace.exp x - (1 + x) := by abel
  rw [e]
  refine le_trans this (le_of_eq ?_)
  norm_num

/-- Second-order expansion of `exp (-δ B) exp (δ A)`. -/
theorem exp_pair_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (A Bo : 𝔸) (δ α r : ℝ) (hA : ‖A‖ ≤ α) (hB : ‖Bo‖ ≤ α)
    (hr : |δ| * α ≤ r) (hr1 : r ≤ 1 / 2) :
    ‖NormedSpace.exp ((-δ) • Bo) * NormedSpace.exp (δ • A) - 1 - δ • (A - Bo)‖ ≤ 5 * r ^ 2 := by
  have hr0 : 0 ≤ r := le_trans (mul_nonneg (abs_nonneg _) (le_trans (norm_nonneg _) hA)) hr
  set x := δ • A with hx
  set y := (-δ) • Bo with hy
  have nx : ‖x‖ ≤ r := by
    rw [hx, norm_smul, Real.norm_eq_abs]
    exact le_trans (mul_le_mul_of_nonneg_left hA (abs_nonneg _)) hr
  have ny : ‖y‖ ≤ r := by
    rw [hy, norm_smul, Real.norm_eq_abs, abs_neg]
    exact le_trans (mul_le_mul_of_nonneg_left hB (abs_nonneg _)) hr
  have e : NormedSpace.exp y * NormedSpace.exp x - 1 - δ • (A - Bo)
      = (NormedSpace.exp y - 1 - y) * NormedSpace.exp x + y * (NormedSpace.exp x - 1)
        + (NormedSpace.exp x - 1 - x) := by
    have : δ • (A - Bo) = x + y := by rw [hx, hy, smul_sub, neg_smul]; abel
    rw [this]; noncomm_ring
  rw [e]
  have b1 := norm_exp_sub_one_sub_le y ny (by linarith)
  have b2 := norm_exp_sub_one_sub_le x nx (by linarith)
  have b3 := norm_exp_le_of h1 x nx (by linarith)
  have b4 := norm_exp_sub_one_le x nx (by linarith)
  have c1 : ‖(NormedSpace.exp y - 1 - y) * NormedSpace.exp x‖ ≤ r ^ 2 * 2 :=
    le_trans (norm_mul_le _ _) (mul_le_mul b1 (by linarith) (norm_nonneg _) (by positivity))
  have c2 : ‖y * (NormedSpace.exp x - 1)‖ ≤ r * (2 * r) :=
    le_trans (norm_mul_le _ _) (mul_le_mul ny b4 (norm_nonneg _) hr0)
  calc _ ≤ ‖(NormedSpace.exp y - 1 - y) * NormedSpace.exp x‖ + ‖y * (NormedSpace.exp x - 1)‖
        + ‖NormedSpace.exp x - 1 - x‖ := norm_add₃_le
    _ ≤ r ^ 2 * 2 + r * (2 * r) + r ^ 2 := by linarith
    _ = 5 * r ^ 2 := by ring

theorem norm_exp_neg_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (A : 𝔸) (t α : ℝ) (hA : ‖A‖ ≤ α) (ht0 : 0 ≤ t)
    (ht : t * α ≤ 1) : ‖NormedSpace.exp ((-t) • A)‖ ≤ 4 := by
  have e := exp_add_smul A (-t / 2) (-t / 2)
  have e' : -t / 2 + -t / 2 = -t := by ring
  rw [e'] at e
  have n : ‖(-t / 2) • A‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    have := mul_le_mul_of_nonneg_left hA ht0
    nlinarith [norm_nonneg A]
  have b := norm_exp_le_of h1 _ n (by norm_num)
  rw [e]
  refine le_trans (norm_mul_le _ _) ?_
  nlinarith [norm_nonneg (NormedSpace.exp ((-t / 2) • A))]

theorem exp_smul_mul_neg (A : 𝔸) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  have e := exp_add_smul A t (-t)
  rw [← e]; simp

theorem exp_neg_smul_mul (A : 𝔸) (t : ℝ) :
    NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
  have e := exp_add_smul A (-t) t
  rw [← e]; simp

end abstract

theorem genTab_nrm_A : (genTab (2 ^ 256) (-2)).nrm ≤ 1311 := by decide +kernel
theorem genTab_nrm_B : (genTab (2 ^ 256) (-1)).nrm ≤ 1311 := by decide +kernel
theorem genTab_nrm_C : (genTab (2 ^ 256) 0).nrm ≤ 1311 := by decide +kernel

theorem norm_genOp_le {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) : ‖genOp (2 ^ 256) ns‖ ≤ 437 / 100 := by
  refine le_trans (norm_op_le _ 300) ?_
  have h : ((genTab (2 ^ 256) ns).nrm : ℝ) ≤ 1311 := by
    rcases hns with rfl | rfl | rfl
    · exact_mod_cast genTab_nrm_A
    · exact_mod_cast genTab_nrm_B
    · exact_mod_cast genTab_nrm_C
  refine le_trans (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 300)) ?_
  norm_num

private theorem hB : 1535 < 2 ^ 256 := by norm_num

/-- The difference of the two generators only sees the strain of bond `-2`. -/
theorem gen_diff_norm (z : E) :
    ‖(genOp (2 ^ 256) (-2) - genOp (2 ^ 256) (-1)) z‖ ≤ 9 / 20 * |ℓs z - z 0| := by
  have hd := abs_nonneg (ℓs z - z 0)
  have u1 := le_abs_self (ℓs z - z 0)
  have u2 := neg_abs_le (ℓs z - z 0)
  rw [E.norm_le (by positivity)]
  intro p
  simp only [ContinuousLinearMap.sub_apply, E.sub_apply]
  rcases idx_cases p with rfl | ⟨n, c, hc, rfl⟩
  · have a1 : genOp (2 ^ 256) (-2) z 0 = 0 := gen_apply_zero hB (Or.inl rfl) z
    have a2 : genOp (2 ^ 256) (-1) z 0 = 0 := gen_apply_zero hB (Or.inr (Or.inl rfl)) z
    rw [a1, a2, sub_self, abs_zero]; positivity
  rcases hc with rfl | rfl
  · have a1 : genOp (2 ^ 256) (-2) z (idxOf n 0) = _ := gen_apply_u hB (Or.inl rfl) z n
    have a2 : genOp (2 ^ 256) (-1) z (idxOf n 0) = _ := gen_apply_u hB (Or.inr (Or.inl rfl)) z n
    rw [a1, a2, sub_self, abs_zero]; positivity
  · have a1 : genOp (2 ^ 256) (-2) z (idxOf n 1) = _ := gen_apply_v hB (Or.inl rfl) z n
    have a2 : genOp (2 ^ 256) (-1) z (idxOf n 1) = _ := gen_apply_v hB (Or.inr (Or.inl rfl)) z n
    rw [a1, a2]
    unfold ℓs at hd u1 u2 ⊢
    by_cases h2 : n = -2
    · subst h2
      norm_num [cR, cD, cL, cO, idxOf]
      rw [abs_le]; constructor <;> linarith
    by_cases h1 : n = -1
    · subst h1
      norm_num [cR, cD, cL, cO, idxOf]
      rw [abs_le]; constructor <;> linarith
    have e : (cR (-2) n : ℝ) / 300 * z (idxOf (n + 1) 0) + (cD (-2) n : ℝ) / 300 * z (idxOf n 0)
          + (cL (-2) n : ℝ) / 300 * z (idxOf (n - 1) 0) + (cO (-2) n : ℝ) / 300 * z 0
        = (cR (-1) n : ℝ) / 300 * z (idxOf (n + 1) 0) + (cD (-1) n : ℝ) / 300 * z (idxOf n 0)
          + (cL (-1) n : ℝ) / 300 * z (idxOf (n - 1) 0) + (cO (-1) n : ℝ) / 300 * z 0 := by
      unfold cR cD cL cO
      split_ifs <;> first | (exfalso; omega) | rfl
    rw [e, sub_self, abs_zero]; positivity

/-- The facts behind a point certificate at its nominal switch time. -/
theorem point_facts (c : PCert) (hok : c.ok = true) (τ : ℝ)
    (h1 : |τ - 4 * ((c.P.a1 : ℝ) / c.P.b1)| ≤ c.P.h)
    (h2 : |20 / 19 - τ - 16 * ((c.P.a2 : ℝ) / c.P.b2)| ≤ c.P.h) :
    xt c 0 = 1 ∧ ‖xt c‖ ≤ (c.xn : ℝ) ∧ ‖Mτ τ (xt c) - xt c‖ ≤ (c.res : ℝ)
    ∧ ‖Mτ τ - op c.P.M.T c.P.S‖ ≤ (c.P.M.err : ℝ)
    ∧ ‖NormedSpace.exp (τ • genOp (2 ^ 256) (-2)) - op c.P.E1.T c.P.S‖ ≤ (c.P.E1.err : ℝ)
    ∧ ‖op c.P.E1.T c.P.S‖ ≤ (c.P.E1.T.nrmF : ℝ) / c.P.S
    ∧ ℓs (op c.P.E1.T c.P.S (xt c)) = (c.sv : ℝ) := by
  unfold PCert.ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hB⟩, hmul⟩, hlin⟩, hw1, hw2, hw3, hw4⟩, hD⟩, hV⟩, hV0⟩, hmulE⟩, hZ⟩, hnE⟩ := hok
  have hS : 0 < c.P.S := by
    unfold Par.okM at hM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
    exact hM.2.1
  have hSr : (0 : ℝ) < c.P.S := by exact_mod_cast hS
  obtain ⟨sM, sE⟩ := M_sound c.P hM τ (20 / 19 - τ) h1 h2
  rw [hB] at sM sE
  have hx0 : xt c 0 = 1 := by
    unfold xt
    rw [op_one_apply hV, hV0]
    push_cast
    exact div_self hSr.ne'
  have hxn : ‖xt c‖ ≤ (c.xn : ℝ) := by
    unfold xt PCert.xn
    push_cast
    exact norm_op_one_le hV _
  have hX : op c.X (c.P.S * c.P.S) = (op c.P.M.T c.P.S).comp (op c.V c.P.S) := op_mul hmul _ _
  have hDop : op c.D (c.P.S * c.P.S) one = op c.P.M.T c.P.S (xt c) - xt c := by
    have := op_lin hlin (c.P.S * c.P.S)
    rw [op_neg, op_widen c.V _ _ _ hw1 hw2 hw3 hw4, op_scale c.V c.P.S c.P.S, hX] at this
    unfold PCert.D xt
    rw [this]
    simp only [Nat.cast_one, one_smul, smul_neg, smul_smul, mul_inv_cancel₀ hSr.ne']
    rfl
  have hres0 : ‖op c.P.M.T c.P.S (xt c) - xt c‖ ≤ (c.D.rsMax : ℝ) / (c.P.S * c.P.S) := by
    rw [← hDop]
    have := norm_op_one_le hD (c.P.S * c.P.S)
    push_cast at this
    exact this
  have hres : ‖Mτ τ (xt c) - xt c‖ ≤ (c.res : ℝ) := by
    have e : Mτ τ (xt c) - xt c
        = (Mτ τ - op c.P.M.T c.P.S) (xt c) + (op c.P.M.T c.P.S (xt c) - xt c) := by
      simp only [ContinuousLinearMap.sub_apply]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    have h3 : ‖(Mτ τ - op c.P.M.T c.P.S) (xt c)‖ ≤ (c.P.M.err : ℝ) * (c.xn : ℝ) :=
      le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul sM hxn (norm_nonneg _) (le_trans (norm_nonneg _) sM))
    have er : (c.res : ℝ)
        = (c.D.rsMax : ℝ) / (c.P.S * c.P.S) + (c.P.M.err : ℝ) * (c.xn : ℝ) := by
      unfold PCert.res; push_cast; ring
    rw [er]
    linarith [h3, hres0]
  have hZop : op c.Z (c.P.S * c.P.S) one = op c.P.E1.T c.P.S (xt c) := by
    have : op c.Z (c.P.S * c.P.S) = (op c.P.E1.T c.P.S).comp (op c.V c.P.S) := op_mul hmulE _ _
    rw [this]; rfl
  have hsv : ℓs (op c.P.E1.T c.P.S (xt c)) = (c.sv : ℝ) := by
    rw [← hZop]
    unfold ℓs PCert.sv
    rw [op_one_apply hZ, op_one_apply hZ]
    push_cast
    ring
  have hEn : ‖op c.P.E1.T c.P.S‖ ≤ (c.P.E1.T.nrmF : ℝ) / c.P.S := by
    refine le_trans (norm_op_le _ _) ?_
    have h' : (c.P.E1.T.nrm : ℝ) ≤ (c.P.E1.T.nrmF : ℝ) := by exact_mod_cast Tab.nrm_le_nrmF hnE
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
  exact ⟨hx0, hxn, hres, sM, sE, hEn, hsv⟩

/-- The period map at a nearby switch time, factored through the nominal one. -/
theorem Mτ_factor (τc δ : ℝ) :
    Mτ (τc + δ) - Mτ τc
      = Mτ τc * NormedSpace.exp ((-τc) • genOp (2 ^ 256) (-2))
        * (NormedSpace.exp ((-δ) • genOp (2 ^ 256) (-1)) * NormedSpace.exp (δ • genOp (2 ^ 256) (-2))
          - 1)
        * NormedSpace.exp (τc • genOp (2 ^ 256) (-2)) := by
  unfold Mτ periodOp
  set A := genOp (2 ^ 256) (-2)
  set Bo := genOp (2 ^ 256) (-1)
  clear_value A Bo
  have e1 : NormedSpace.exp ((20 / 19 - (τc + δ)) • Bo)
      = NormedSpace.exp ((20 / 19 - τc) • Bo) * NormedSpace.exp ((-δ) • Bo) := by
    have e := exp_add_smul Bo (20 / 19 - τc) (-δ)
    have e' : 20 / 19 - τc + -δ = 20 / 19 - (τc + δ) := by ring
    rw [e'] at e; exact e
  have e2 : NormedSpace.exp ((τc + δ) • A) = NormedSpace.exp (δ • A) * NormedSpace.exp (τc • A) := by
    have e := exp_add_smul A δ τc
    rw [add_comm δ τc] at e; exact e
  have e3 : NormedSpace.exp (τc • A) * NormedSpace.exp ((-τc) • A) = 1 := exp_smul_mul_neg A τc
  have e4 : NormedSpace.exp ((-τc) • A) * NormedSpace.exp (τc • A) = 1 := exp_neg_smul_mul A τc
  rw [e1, e2]
  set a := NormedSpace.exp ((20 / 19 - τc) • Bo)
  set b := NormedSpace.exp (τc • A)
  set b' := NormedSpace.exp ((-τc) • A)
  set f := NormedSpace.exp ((-δ) • Bo)
  set g := NormedSpace.exp (δ • A)
  set s := shiftOp (2 ^ 256)
  have r1 : s * (a * b) * b' * (f * g - 1) * b
      = s * a * (b * b') * (f * g) * b - s * a * (b * (b' * b)) := by noncomm_ring
  rw [r1, e3, e4]
  noncomm_ring

/-- **Distance to the periodic orbit, uniformly near the nominal switch time.** -/
theorem point_sound_bracket (c : PCert) (hb : ℚ) (hok : c.okB hb = true) (τc τ : ℝ)
    (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9) (hτc0 : 0 ≤ τc) (hτc1 : τc ≤ 57 / 250)
    (h1 : |τc - 4 * ((c.P.a1 : ℝ) / c.P.b1)| ≤ c.P.h)
    (h2 : |20 / 19 - τc - 16 * ((c.P.a2 : ℝ) / c.P.b2)| ≤ c.P.h)
    (hδ : |τ - τc| ≤ (hb : ℝ)) :
    xt c 0 = 1 ∧ ‖xstar τ - xt c‖ ≤ (c.epsB hb : ℝ) := by
  unfold PCert.okB at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hok, hnM⟩, hr⟩ := hok
  obtain ⟨hx0, hxn, hres, sM, sE, hEn, hsv⟩ := point_facts c hok τc h1 h2
  refine ⟨hx0, ?_⟩
  set A := genOp (2 ^ 256) (-2) with hA
  set Bo := genOp (2 ^ 256) (-1) with hBo
  have nA : ‖A‖ ≤ 437 / 100 := norm_genOp_le (Or.inl rfl)
  have nB : ‖Bo‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inl rfl))
  have one_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set δ := τ - τc with hδdef
  have hτe : τ = τc + δ := by rw [hδdef]; ring
  have hb0 : (0 : ℝ) ≤ hb := le_trans (abs_nonneg _) hδ
  have hrr : (hb : ℝ) * (437 / 100) ≤ 1 / 2 := by
    have : ((hb * Par.alpha : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hr
    unfold Par.alpha at this; push_cast at this; exact this
  set x := xt c with hx
  set z := NormedSpace.exp (τc • A) x with hz
  -- the state at the switch
  have hz0 : z 0 = 1 := by rw [hz, exp_apply_zero hB (Or.inl rfl), hx0]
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
  have hls : |ℓs z - z 0| ≤ 40 / 9 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)) + |(c.sv : ℝ) - 1| := by
    rw [hz0]
    have t1 := abs_ℓs_sub_le z (op c.P.E1.T c.P.S x)
    rw [hsv] at t1
    have e : ℓs z - 1 = (ℓs z - (c.sv : ℝ)) + ((c.sv : ℝ) - 1) := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    have := mul_le_mul_of_nonneg_left hzd (by norm_num : (0 : ℝ) ≤ 40 / 9)
    linarith
  -- the perturbation of the period map
  set P := NormedSpace.exp ((-δ) • Bo) * NormedSpace.exp (δ • A) with hP
  have hpair := exp_pair_le one_le A Bo δ (437 / 100) ((hb : ℝ) * (437 / 100)) nA nB
    (mul_le_mul_of_nonneg_right hδ (by norm_num)) hrr
  have hPz : ‖(P - 1) z‖ ≤ 5 * ((hb : ℝ) * (437 / 100)) ^ 2
        * (((c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ)) * (c.xn : ℝ))
      + (hb : ℝ) * (9 / 20) * (40 / 9 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)) + |(c.sv : ℝ) - 1|) := by
    have e : (P - 1) z = (P - 1 - δ • (A - Bo)) z + δ • ((A - Bo) z) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      exact mul_le_mul hpair hzn (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      have g := gen_diff_norm z
      calc |δ| * ‖(A - Bo) z‖ ≤ (hb : ℝ) * (9 / 20 * |ℓs z - z 0|) :=
            mul_le_mul hδ g (norm_nonneg _) hb0
        _ ≤ (hb : ℝ) * (9 / 20 * (40 / 9 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)) + |(c.sv : ℝ) - 1|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hls (by norm_num)) hb0
        _ = _ := by ring
  have hb' : ‖NormedSpace.exp ((-τc) • A)‖ ≤ 4 :=
    norm_exp_neg_le one_le A τc (437 / 100) nA hτc0 (by linarith)
  have hMn : ‖Mτ τc‖ ≤ (c.P.M.T.nrmF : ℝ) / c.P.S + (c.P.M.err : ℝ) := by
    have e : Mτ τc = op c.P.M.T c.P.S + (Mτ τc - op c.P.M.T c.P.S) := by abel
    rw [e]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ sM)
    refine le_trans (norm_op_le _ _) ?_
    have h' : (c.P.M.T.nrm : ℝ) ≤ (c.P.M.T.nrmF : ℝ) := by exact_mod_cast Tab.nrm_le_nrmF hnM
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
  have hdiff : ‖(Mτ τ - Mτ τc) x‖ ≤ ((c.P.M.T.nrmF : ℝ) / c.P.S + (c.P.M.err : ℝ)) * 4
      * (5 * ((hb : ℝ) * (437 / 100)) ^ 2
          * (((c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ)) * (c.xn : ℝ))
        + (hb : ℝ) * (9 / 20) * (40 / 9 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)) + |(c.sv : ℝ) - 1|)) := by
    rw [hτe, Mτ_factor τc δ]
    have e : (Mτ τc * NormedSpace.exp ((-τc) • A) * (P - 1) * NormedSpace.exp (τc • A)) x
        = (Mτ τc * NormedSpace.exp ((-τc) • A)) ((P - 1) z) := rfl
    rw [e]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    have nn : ‖Mτ τc * NormedSpace.exp ((-τc) • A)‖
        ≤ ((c.P.M.T.nrmF : ℝ) / c.P.S + (c.P.M.err : ℝ)) * 4 :=
      le_trans (norm_mul_le _ _) (mul_le_mul hMn hb' (norm_nonneg _)
        (le_trans (norm_nonneg _) hMn))
    exact mul_le_mul nn hPz (norm_nonneg _) (le_trans (norm_nonneg _) nn)
  have hresτ : ‖Mτ τ x - x‖ ≤ (c.resB hb : ℝ) := by
    have e : Mτ τ x - x = (Mτ τ - Mτ τc) x + (Mτ τc x - x) := by
      simp only [ContinuousLinearMap.sub_apply]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    have er : (c.resB hb : ℝ) = (c.res : ℝ)
        + ((c.P.M.T.nrmF : ℝ) / c.P.S + (c.P.M.err : ℝ)) * 4
          * (5 * ((hb : ℝ) * (437 / 100)) ^ 2
              * (((c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ)) * (c.xn : ℝ))
            + (hb : ℝ) * (9 / 20)
              * (40 / 9 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)) + |(c.sv : ℝ) - 1|)) := by
      unfold PCert.resB Par.alpha; push_cast; ring
    rw [er]
    linarith
  refine le_trans (xstar_apost hτ x hx0) ?_
  have ee : (c.epsB hb : ℝ) = 141 * (c.resB hb : ℝ) / (1 - 807 / 1000) := by
    unfold PCert.epsB; push_cast; ring
  rw [ee]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith

end LatticeFracture.Period

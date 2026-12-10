/-
Perturbation lemmas for intervals of crack speeds: the period map at nearby periods and
switch times, the contraction property near a certified point, and the distance to the
periodic orbit near an approximate fixed point (abstract form of `point_sound_bracket`).
-/
import LatticeFracture.Range.SwitchPert
import LatticeFracture.Range.Cub

namespace LatticeFracture.Range

open LatticeFracture.Cert Finset
open LatticeFracture.Period (E genOp shiftOp projOp proj_apply exp_add_smul exp_pair_le
  norm_genOp_le norm_exp_le_of norm_exp_sub_one_le exp_apply_zero apost_bound
  isUnit_one_sub_of_pow)

private theorem hB : 1535 < 2 ^ 256 := by norm_num

theorem norm_projOp_le : ‖projOp (2 ^ 256)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [one_mul, Period.E.norm_le (norm_nonneg _)]
  intro p
  rw [proj_apply (by norm_num : 1 < 2 ^ 256)]
  split_ifs
  · simpa using norm_nonneg x
  · exact Period.E.abs_apply_le_norm x p

theorem abs_ℓs_le (z : E) : |ℓs z| ≤ 8 / 3 * ‖z‖ := by
  have h1 := Period.E.abs_apply_le_norm z 1
  have h2 := Period.E.abs_apply_le_norm z (-2)
  unfold ℓs
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The strain functional of the switching bond as a continuous linear map. -/
noncomputable def ℓsL : E →L[ℝ] ℝ := Period.E.eval 1 - (5 / 3 : ℝ) • Period.E.eval (-2)

theorem ℓsL_apply (z : E) : ℓsL z = ℓs z := rfl

theorem norm_ℓsL_le : ‖ℓsL‖ ≤ 8 / 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  rw [ℓsL_apply, Real.norm_eq_abs]
  exact abs_ℓs_le z

theorem norm_gen_diff_le : ‖genOp (2 ^ 256) (-1) - genOp (2 ^ 256) 0‖ ≤ 11 / 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  refine le_trans (gen_diff_norm z) ?_
  have h1 := abs_ℓs_le z
  have h2 := Period.E.abs_apply_le_norm z 0
  have := abs_sub (ℓs z) (z 0)
  linarith

/-- Flow of phase B over a time `t` with `t α ≤ 3/5`, followed by the shift. -/
theorem norm_shift_exp_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t * (437 / 100) ≤ 3 / 5) :
    ‖shiftOp (2 ^ 256) * NormedSpace.exp (t • genOp (2 ^ 256) 0)‖ ≤ 11 / 5 := by
  have nB : ‖genOp (2 ^ 256) 0‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inr rfl))
  have hn : ‖t • genOp (2 ^ 256) 0‖ ≤ t * (437 / 100) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left nB h0
  have h2 := norm_exp_le_of ContinuousLinearMap.norm_id_le _ hn (by linarith)
  refine le_trans (norm_mul_le _ _) ?_
  have := mul_le_mul norm_shiftOp_le h2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  linarith

/-- The period map at a nearby period and switch time, factored through the nominal one. -/
theorem Mτ_factor2 (Tc τc T τ : ℝ) :
    Mτ T τ - Mτ Tc τc
      = shiftOp (2 ^ 256) * NormedSpace.exp ((Tc - τc) • genOp (2 ^ 256) 0)
        * (NormedSpace.exp ((T - Tc) • genOp (2 ^ 256) 0)
            * (NormedSpace.exp ((-(τ - τc)) • genOp (2 ^ 256) 0)
              * NormedSpace.exp ((τ - τc) • genOp (2 ^ 256) (-1))) - 1)
        * NormedSpace.exp (τc • genOp (2 ^ 256) (-1)) := by
  unfold Mτ periodOpN
  have e0 : ((-1 : ℤ) + 1) = 0 := by norm_num
  rw [e0]
  set A := genOp (2 ^ 256) (-1)
  set Bo := genOp (2 ^ 256) 0
  clear_value A Bo
  have e1 : NormedSpace.exp ((T - τ) • Bo)
      = NormedSpace.exp ((Tc - τc) • Bo) * (NormedSpace.exp ((T - Tc) • Bo)
        * NormedSpace.exp ((-(τ - τc)) • Bo)) := by
    have h1 := exp_add_smul Bo (T - Tc) (-(τ - τc))
    have h2 := exp_add_smul Bo (Tc - τc) (T - Tc + -(τ - τc))
    have e' : Tc - τc + (T - Tc + -(τ - τc)) = T - τ := by ring
    rw [e', h1] at h2
    exact h2
  have e2 : NormedSpace.exp (τ • A)
      = NormedSpace.exp ((τ - τc) • A) * NormedSpace.exp (τc • A) := by
    have h1 := exp_add_smul A (τ - τc) τc
    have e' : τ - τc + τc = τ := by ring
    rw [e'] at h1
    exact h1
  rw [e1, e2]
  generalize NormedSpace.exp ((Tc - τc) • Bo) = a
  generalize NormedSpace.exp (τc • A) = b
  generalize NormedSpace.exp ((-(τ - τc)) • Bo) = f
  generalize NormedSpace.exp ((τ - τc) • A) = g
  generalize NormedSpace.exp ((T - Tc) • Bo) = k
  generalize shiftOp (2 ^ 256) = s
  noncomm_ring

/-- **The period map depends Lipschitz continuously on the period and the switch time**, with
a small constant along directions in which both phase durations change oppositely. -/
theorem Mτ_near (Tc τc T τ N1 N2 ds dq : ℝ)
    (n1 : ‖NormedSpace.exp (τc • genOp (2 ^ 256) (-1))‖ ≤ N1)
    (n2 : ‖shiftOp (2 ^ 256) * NormedSpace.exp ((Tc - τc) • genOp (2 ^ 256) 0)‖ ≤ N2)
    (hs : |T - Tc| ≤ ds) (hq : |τ - τc| ≤ dq) (hs1 : ds * (437 / 100) ≤ 1 / 2)
    (hq1 : dq * (437 / 100) ≤ 1 / 2) :
    ‖Mτ T τ - Mτ Tc τc‖
      ≤ N2 * ((1 + 2 * (ds * (437 / 100))) * (5 * (dq * (437 / 100)) ^ 2 + dq * (11 / 4))
          + 2 * (ds * (437 / 100))) * N1 := by
  rw [Mτ_factor2]
  set A := genOp (2 ^ 256) (-1) with hA
  set Bo := genOp (2 ^ 256) 0 with hBo
  have nA : ‖A‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inl rfl))
  have nB : ‖Bo‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inr rfl))
  have one_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hds : 0 ≤ ds := le_trans (abs_nonneg _) hs
  have hdq : 0 ≤ dq := le_trans (abs_nonneg _) hq
  have hN1 : 0 ≤ N1 := le_trans (norm_nonneg _) n1
  have hN2 : 0 ≤ N2 := le_trans (norm_nonneg _) n2
  set W := NormedSpace.exp ((-(τ - τc)) • Bo) * NormedSpace.exp ((τ - τc) • A) with hW
  set K := NormedSpace.exp ((T - Tc) • Bo) with hK
  have hpair := exp_pair_le one_le A Bo (τ - τc) (437 / 100) (dq * (437 / 100)) nA nB
    (mul_le_mul_of_nonneg_right hq (by norm_num)) hq1
  have hW1 : ‖W - 1‖ ≤ 5 * (dq * (437 / 100)) ^ 2 + dq * (11 / 4) := by
    have e : W - 1 = (W - 1 - (τ - τc) • (A - Bo)) + (τ - τc) • (A - Bo) := by abel
    rw [e]
    refine le_trans (norm_add_le _ _) (add_le_add hpair ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hq norm_gen_diff_le (norm_nonneg _) hdq
  have hx : ‖(T - Tc) • Bo‖ ≤ ds * (437 / 100) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hs nB (norm_nonneg _) hds
  have hK1 := norm_exp_sub_one_le ((T - Tc) • Bo) hx (by linarith)
  have hK2 := norm_exp_le_of one_le ((T - Tc) • Bo) hx (by linarith)
  have hmid : ‖K * W - 1‖ ≤ (1 + 2 * (ds * (437 / 100)))
      * (5 * (dq * (437 / 100)) ^ 2 + dq * (11 / 4)) + 2 * (ds * (437 / 100)) := by
    have e : K * W - 1 = K * (W - 1) + (K - 1) := by noncomm_ring
    rw [e]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ hK1)
    exact le_trans (norm_mul_le _ _) (mul_le_mul hK2 hW1 (norm_nonneg _) (by positivity))
  refine le_trans (norm_mul_le _ _) ?_
  refine mul_le_mul ?_ n1 (norm_nonneg _) (by positivity)
  refine le_trans (norm_mul_le _ _) ?_
  exact mul_le_mul n2 hmid (norm_nonneg _) hN2

/-- Contraction of `n` periods at a nominal point gives a bounded inverse there. -/
theorem apost_of_pow (L : E →L[ℝ] E) (n : ℕ) (ρ κ : ℝ) (hρ : ‖L ^ n‖ ≤ ρ) (hρ1 : ρ < 1)
    (hκ : ‖∑ i ∈ range n, L ^ i‖ ≤ κ) :
    IsUnit (1 - L) ∧ ∀ y : E, ‖y‖ ≤ κ / (1 - ρ) * ‖y - L y‖ := by
  refine ⟨isUnit_one_sub_of_pow L n (lt_of_le_of_lt hρ hρ1), fun y => ?_⟩
  have h := apost_bound L n ρ κ hρ hρ1 hκ y (y - L y) rfl
  refine le_trans h (le_of_eq ?_)
  ring

/-- **Contraction near a certified point.** -/
theorem contr_near (Tc τc T τ C₀ d : ℝ) (hu : IsUnit (1 - Lτ Tc τc))
    (ha : ∀ y : E, ‖y‖ ≤ C₀ * ‖y - Lτ Tc τc y‖) (hd : ‖Mτ T τ - Mτ Tc τc‖ ≤ d) (hC0 : 0 ≤ C₀)
    (h1 : C₀ * d < 1) (hC : C₀ ≤ 1410 * (1 - C₀ * d)) : Contr T τ := by
  refine Contr.of_near (Lτ Tc τc) C₀ d hu ha ?_ hC0 h1 hC
  have e : Lτ T τ - Lτ Tc τc = (Mτ T τ - Mτ Tc τc) * projOp (2 ^ 256) := by
    rw [Lτ_eq, Lτ_eq]
    generalize projOp (2 ^ 256) = p
    generalize Mτ T τ = a
    generalize Mτ Tc τc = b
    noncomm_ring
  rw [e]
  refine le_trans (norm_mul_le _ _) ?_
  have := mul_le_mul hd norm_projOp_le (norm_nonneg _) (le_trans (norm_nonneg _) hd)
  linarith

/-- **Distance to the periodic orbit near an approximate fixed point**, uniformly for switch
times within `hb` of the nominal one: the first-order change of the period map only sees the
strain of the switching bond minus the threshold. -/
theorem xstar_near (T τc τ hb res zn sd : ℝ) (x : E) (hx0 : x 0 = 1)
    (hτ : Contr T τ) (hτc0 : 0 ≤ T - τc) (hτc1 : T - τc ≤ 57 / 250)
    (hδ : |τ - τc| ≤ hb) (hr : hb * (437 / 100) ≤ 1 / 2)
    (hres : ‖Mτ T τc x - x‖ ≤ res)
    (hzn : ‖NormedSpace.exp (τc • genOp (2 ^ 256) (-1)) x‖ ≤ zn)
    (hsd : |ℓs (NormedSpace.exp (τc • genOp (2 ^ 256) (-1)) x) - 1| ≤ sd) :
    ‖xstar T τ - x‖
      ≤ 1410 * (res + 3 * (5 * (hb * (437 / 100)) ^ 2 * zn + hb * (3 / 4) * sd)) := by
  set A := genOp (2 ^ 256) (-1) with hA
  set Bo := genOp (2 ^ 256) 0 with hBo
  have nA : ‖A‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inl rfl))
  have nB : ‖Bo‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inr rfl))
  have one_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set δ := τ - τc with hδdef
  have hτe : τ = τc + δ := by rw [hδdef]; ring
  have hb0 : (0 : ℝ) ≤ hb := le_trans (abs_nonneg _) hδ
  set z := NormedSpace.exp (τc • A) x with hz
  have hz0 : z 0 = 1 := by rw [hz, exp_apply_zero hB (Or.inr (Or.inl rfl)), hx0]
  set P := NormedSpace.exp ((-δ) • Bo) * NormedSpace.exp (δ • A) with hP
  have hpair := exp_pair_le one_le A Bo δ (437 / 100) (hb * (437 / 100)) nA nB
    (mul_le_mul_of_nonneg_right hδ (by norm_num)) hr
  have hPz : ‖(P - 1) z‖ ≤ 5 * (hb * (437 / 100)) ^ 2 * zn + hb * (3 / 4) * sd := by
    have e : (P - 1) z = (P - 1 - δ • (A - Bo)) z + δ • ((A - Bo) z) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      exact mul_le_mul hpair hzn (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      have g := gen_diff_norm z
      rw [hz0] at g
      calc |δ| * ‖(A - Bo) z‖ ≤ hb * (3 / 4 * |ℓs z - 1|) :=
            mul_le_mul hδ g (norm_nonneg _) hb0
        _ ≤ hb * (3 / 4 * sd) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsd (by norm_num)) hb0
        _ = _ := by ring
  have hb' : ‖NormedSpace.exp ((T - τc) • Bo)‖ ≤ 3 := by
    have hn : ‖(T - τc) • Bo‖ ≤ (T - τc) * (437 / 100) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτc0]
      exact mul_le_mul_of_nonneg_left nB hτc0
    have := norm_exp_le_of one_le _ hn (by linarith)
    linarith
  have hdiff : ‖(Mτ T τ - Mτ T τc) x‖
      ≤ 3 * (5 * (hb * (437 / 100)) ^ 2 * zn + hb * (3 / 4) * sd) := by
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
  have hresτ : ‖Mτ T τ x - x‖
      ≤ res + 3 * (5 * (hb * (437 / 100)) ^ 2 * zn + hb * (3 / 4) * sd) := by
    have e : Mτ T τ x - x = (Mτ T τ - Mτ T τc) x + (Mτ T τc x - x) := by
      simp only [ContinuousLinearMap.sub_apply]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    linarith
  refine le_trans (xstar_apost hτ x hx0) ?_
  have : (141 : ℝ) * ‖Mτ T τ x - x‖ / (1 - 9 / 10) = 1410 * ‖Mτ T τ x - x‖ := by ring
  rw [this]
  linarith

end LatticeFracture.Range

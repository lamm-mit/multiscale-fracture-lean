/-
# Piece 9760: a-priori strain bound for every crossing position

For every solution of the affine problem with crossing position `ηs ≤ -2` that has the
decomposition of the constructed solutions, every bond behind the tip has strain at most
`221/5 · d` in absolute value.  The bound does not depend on the wave phase of the crossing
position; it is the uniform bound needed for the continuity of the crossing strain in `ηs`.
-/
import LatticeFracture.Analytic.Assemble
import LatticeFracture.Analytic.C9760Below
import LatticeFracture.Analytic.V9760
import LatticeFracture.Analytic.HarmAhead
import LatticeFracture.Analytic.RestWave
import LatticeFracture.Analytic.Apriori9760

namespace LatticeFracture.P9760

open Complex MeasureTheory Set Filter Topology

set_option maxHeartbeats 3200000 in
/-- **A-priori bound of the bond strains behind the tip**, uniform in the crossing position. -/
theorem strain_apriori {k b' ξ₁ ζ₁ β σ ηs d ε γ M c ω ν : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ} {Lm : ℂ → ℂ}
    (P : PieceB k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β (3806401 / 4000000 : ℝ) (3814209 / 4000000 : ℝ))
    (W : WHData k (b' * k) (1 / 10 * k) ξ₁ ζ₁ σ (0.08 + mobB β) (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) Lm) (hσβ : σ ≤ β)
    (h : AffSol k (1 / 4 * k) (1 / 10 * k) (b' * k) ηs d ε E U U1) (hd : 0 < d)
    (hω0 : 0 < ω) (hω : ω ^ 2 * (b' * k) = k) (hν : 0 < ν) (hνb : ν ^ 2 * (b' * k) = 2 * k)
    (hS : StepForce ηs γ M (affG1 k (1 / 4 * k) U) (affG1 k (1 / 4 * k) U1) (affG2 k (1 / 4 * k) d U) (affG2' k (1 / 4 * k) U1))
    (hdec : ∀ η, ηs + 1 ≤ η → U η = c * (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) η).re
        + (invT (fun ξ => sfF ηs (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U) ξ / hC k (b' * k) ξ)
            (-(σ / 2 / 4)) η).re
        + (cTip k (b' * k) ξ₁ ζ₁ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) Lm (sfF ηs (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U))
            * UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) η).re
        + (I / cN (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) * ∫ s in Ioi (0 : ℝ),
            tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U) ζ
              * RMq (qU k (b' * k) ξ₁) Lm ζ) (-3)) s
              * U1cF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) (η - s)).re)
    (hη : ηs ≤ -2) :
    ∀ s, s ≤ 0 → |U (s + 1) - U s| ≤ (47 / 1 : ℝ) * d := by
  have hk := P.S.kd.hk
  have hb0 := P.S.kd.hb
  have hkb := P.S.kd.hbk
  have hkp := P.S.kd.hkp
  have hb1 := P.hb1
  have hb2 := P.hb2
  have hb1' : (3806401 / 4000000 : ℝ) ≤ b' := le_of_mul_le_mul_right hb1 hk
  have hb2' : b' ≤ (3814209 / 4000000 : ℝ) := le_of_mul_le_mul_right hb2 hk
  have hω2 : (b' * k) * ω ^ 2 = k := by linarith
  have hν2 : (b' * k) * ν ^ 2 = 2 * k := by linarith
  have ho := omega P hω0 hω2
  have hn := nu P hν hν2
  have bt := beta P
  have x := xi P
  have r := rho P
  have hωπ : ω ≤ Real.pi := by linarith [ho.2.1, Real.pi_gt_three]
  have hνπ : ν ≤ Real.pi / 2 := by linarith [hn.2.1, Real.pi_gt_d2]
  have hξπ : ξ₁ ≤ Real.pi := by linarith [x.2, Real.pi_gt_three]
  obtain ⟨hN, -, -, -, -, eal, -, -⟩ := coefBelow P hk hω0 hω2 (k₁ := (1 / 4 * k)) (by ring) ηs
  have h0 : 0 ≤ (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) 0).re :=
    (abs_nonneg _).trans (W.re_UcF_ahead_le P.S.hβ (fun x => (P.S.Up_re' x).1)
      (fun x => (P.S.Up_re' x).2) le_rfl)
  have he35 := exp_neg_seven_half_le
  have hT : Real.exp (7 / 2 * (ηs + 1)) ≤ (302 / 10000 : ℝ) :=
    (Real.exp_le_exp.mpr (show 7 / 2 * (ηs + 1) ≤ -(7 / 2) by linarith)).trans (by norm_num at he35 ⊢; linarith)
  have hM : Real.exp (7 / 2 * (ηs + 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨heB, hc0, hc1, hc2⟩ := conv P W h0 (k₁ := (1 / 4 * k)) (by ring) hT
  have ht := tip P W h0
  have hp : 0 < ((1 / 10 * k) / (k - (b' * k))) := div_pos hkp (by linarith)
  have hal0 := alphaM_nonneg hk hω0 hωπ hω hN
  have hmatch := sysN_matched hN.ne'
  have hR0 := P.S.harmR_nonneg
  have hh : harmR k (1 / 10 * k) β / ((1 / 10 * k) / (k - (b' * k))) ≤ ((1 - (3806401 / 4000000 : ℝ)) * ((9229 / 10000 : ℝ) / (3 + (9229 / 10000 : ℝ))) / (1 - 0.158) / 2.592) := harmR_div_le hk hkp hkb P.S.hβ hb1 bt.2.le
  have hhr : harmR k (1 / 10 * k) β ≤ (261 / 50000 : ℝ) * ((1 / 10 * k) / (k - (b' * k))) := by
    rw [div_le_iff₀ hp] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
  have hcr : ∀ s, s ≤ 0 →
      (-(78299 / 100000) : ℝ) * ((1 / 10 * k) / (k - (b' * k))) ≤ -((UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) (s + 1)).re - (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) s).re)
      ∧ -((UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) (s + 1)).re - (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) s).re) ≤ (267241 / 100000 : ℝ) * ((1 / 10 * k) / (k - (b' * k))) := fun s hs => by
    have key := P.S.harm_bond_crude W hξπ hs ht.2 hhr
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith [r.2]) hp.le) key.1,
      key.2.trans (mul_le_mul_of_nonneg_right (by linarith [r.2]) hp.le)⟩
  obtain ⟨e1, he1d⟩ : ∃ e1 : ℝ, e1 = -((UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) (ηs + 2)).re - (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) (ηs + 1)).re) / ((1 / 10 * k) / (k - (b' * k))) := ⟨_, rfl⟩
  have he1e : e1 * ((1 / 10 * k) / (k - (b' * k))) = -((UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) (ηs + 2)).re - (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) (ηs + 1)).re) := by
    rw [he1d]; exact div_mul_cancel₀ _ hp.ne'
  have he1a : |e1| ≤ (267241 / 100000 : ℝ) := by
    have key := hcr (ηs + 1) (by linarith)
    rw [show ηs + 1 + 1 = ηs + 2 by ring, ← he1e] at key
    exact abs_le.mpr ⟨by nlinarith [key.1], by nlinarith [key.2]⟩
  obtain ⟨H0p, hH0d⟩ : ∃ H0p : ℝ, H0p = (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) 0).re / ((1 / 10 * k) / (k - (b' * k))) := ⟨_, rfl⟩
  have hH0e : H0p * ((1 / 10 * k) / (k - (b' * k))) = (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) 0).re := by rw [hH0d]; exact div_mul_cancel₀ _ hp.ne'
  have S0 := P.S.boundSys_harm W hσβ h hk (by positivity) (by linarith) (by linarith) hkb hkp hω0 hωπ hω
    hν hνπ hνb hn.2.2.2.2.2.2 (by norm_num) hη (by norm_num) hal0 hmatch hN hS hdec
    (ψ := waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) rfl
    (fun s h1 h2 => hcr s (by linarith)) he1e hH0e
  have S1 := S0.normalize' (mC' := 2 * b' + 2 + 1 / 20) hk hd (by ring)
  have hH1 : (42343 / 100000 : ℝ) ≤ H0p := by rw [hH0d, le_div_iff₀ hp]; exact ht.1
  have ecF1 : cFree1 k (1 / 4 * k) = 3 / 4 / (7 / 2) * 0.1718 := by unfold cFree1; field_simp; ring
  have ecF2 : cFree2 k (1 / 4 * k) = 3 / 4 * (Real.exp (-(7 / 2)) / (7 / 2)) * 0.1718 := by
    unfold cFree2; field_simp; ring
  obtain ⟨hgL, hgU, hhL, hhU, hra, hR, -⟩ := Apriori9760 S1 (hb1 := by linarith) (hb2 := by linarith)
    (he1a := he1a) (hrq0 := le_rfl) (hrq2 := by norm_num)
    (hw12 := by linarith) (hcc1 := by norm_num) (hcc2 := by norm_num)
    (hmF0 := (Real.exp_pos _).le) (hmF2 := hM.trans (by norm_num))
    (hmC0 := by linarith) (hmC2 := by linarith)
    (hH1 := le_trans (by norm_num) hH1)
    (htF2 := hT.trans (by norm_num))
    (hcF1 := by rw [ecF1]; norm_num) (hcF2 := by rw [ecF2]; linarith)
    (hcC10 := hc0) (hcC12 := hc1.trans (by norm_num)) (hcC2 := hc2.trans (by norm_num))
  intro s hs
  rcases le_total s ηs with c1 | c1
  · have a1 := hgL s c1
    have a2 := hgU s c1
    rw [abs_le]
    constructor <;> nlinarith
  rcases le_total s (ηs + 1) with c2 | c2
  · have a1 := hhL s c1 c2
    have a2 := hhU s c1 c2
    rw [abs_le]
    constructor <;> nlinarith
  · obtain ⟨hF, hR2⟩ := hR
    have a1 := hR2 s c2
    have a2 := hR2 (s + 1) (by linarith)
    have w1 : restW ηs ((86043 / 50000 : ℝ) * d) ((2697 / 25000 : ℝ) * d) s ≤ (2 / 1 : ℝ) * d := by
      unfold restW
      have : Real.exp (-(7 / 2) * (s - ηs - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    have w2 : restW ηs ((86043 / 50000 : ℝ) * d) ((2697 / 25000 : ℝ) * d) (s + 1) ≤ (2 / 1 : ℝ) * d := by
      unfold restW
      have : Real.exp (-(7 / 2) * (s + 1 - ηs - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    have key := hcr s hs
    beta_reduce at a1 a2
    generalize (c + (cTip k (b' * k) ξ₁ ζ₁ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) Lm
          (sfF ηs (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U))).re) = cT at hra a1 a2
    generalize (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) (s + 1)).re = Ha at key a2
    generalize (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) s).re = Hb at key a1
    generalize ((1 / 10 * k) / (k - (b' * k))) = p at hp key hra
    have hra' : |cT * p| ≤ (342271 / 50000 : ℝ) * d := by
      have e : -cT * p / d = -(cT * p / d) := by ring
      rw [e, abs_neg, abs_div, abs_of_pos hd, div_le_iff₀ hd] at hra
      exact hra
    have hΔ : |(Ha - Hb) / p| ≤ (267241 / 100000 : ℝ) := by
      rw [abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
      constructor <;> linarith [key.1, key.2]
    have hprod : |cT * (Ha - Hb)| ≤ (342271 / 50000 : ℝ) * d * (267241 / 100000 : ℝ) := by
      have e : cT * (Ha - Hb) = (cT * p) * ((Ha - Hb) / p) := by field_simp
      rw [e, abs_mul]
      exact mul_le_mul hra' hΔ (abs_nonneg _) (by positivity)
    have e : U (s + 1) - U s = (U (s + 1) - cT * Ha) - (U s - cT * Hb) + cT * (Ha - Hb) := by ring
    rw [e]
    have b1 := abs_le.mp (a1.trans w1)
    have b2 := abs_le.mp (a2.trans w2)
    have b3 := abs_le.mp hprod
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, hd]

end LatticeFracture.P9760

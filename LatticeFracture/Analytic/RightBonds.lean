/-
# The bonds right of the window stay below the breaking stretch

`SupKData.right_bonds`: for a solution that is, right of the window, a multiple of the harmonic
crack up to the rest `restW`, every bond whose left end is at least two spacings right of the
crossing position is stretched less than `d`, in three zones: bonds behind the tip (wave form, phase at
most a quarter turn plus `cn`), bonds straddling the tip (bound `Es` supplied by the piece), bonds
ahead of the tip (the profile ahead of the tip is at most its tip value in modulus).
-/
import LatticeFracture.Analytic.HarmWindow
import LatticeFracture.Analytic.SysFields
import LatticeFracture.WienerHopf.AheadBound
import LatticeFracture.WienerHopf.SupAhead

namespace LatticeFracture

open Real

variable {k b kp ξ₁ ζ₁ β : ℝ}

set_option maxHeartbeats 1600000 in
/-- **Bonds right of the window are below `d`.** -/
theorem SupKData.right_bonds (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ π) {U : ℝ → ℝ}
    {ηs d cT F dc Rm rU Fn dn ψ cn ρu hr Es tu : ℝ} (hd : 0 < d)
    (hrest : restP U (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) cT ηs F dc)
    (hdc : 0 ≤ dc)
    (hRm : Rm = -cT * (kp / (k - b))) (hRm0 : 0 ≤ Rm) (hr2 : Rm ≤ rU * d)
    (hF : F ≤ Fn * d) (hdn : dc ≤ dn * d)
    (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    (hχ0 : 0 ≤ waveChi k b kp ξ₁ ζ₁ β) (hφ : ψ - 2 * ξ₁ ≤ π / 2 + cn) (hcn0 : 0 ≤ cn)
    (hρu : waveRho k b kp ξ₁ ζ₁ β ≤ ρu)
    (hhr : harmR k kp β ≤ hr * (kp / (k - b)))
    (hEs : ∀ s, -1 ≤ s → s ≤ 0 →
      -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
        - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re) ≤ Es * (kp / (k - b))) (hEs0 : 0 ≤ Es)
    (htu : (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re ≤ tu * (kp / (k - b))) (htu0 : 0 ≤ tu)
    (hn1 : rU * (1 + ρu * cn + 2 * hr) + 2 * (Fn + dn) ≤ 1)
    (hn2 : rU * Es + 2 * (Fn + dn) ≤ 1)
    (hn3 : rU * (2 * tu) + 2 * (Fn + dn) ≤ 1) :
    ∀ s, ηs + 2 ≤ s → U (s + 1) - U s ≤ d := by
  have hξ := S.kd.hξ
  have hp : 0 < kp / (k - b) := div_pos S.kd.hkp (by linarith [S.kd.hbk])
  obtain ⟨hF0, hre⟩ := hrest
  obtain ⟨p, hpd⟩ : ∃ p : ℝ, p = kp / (k - b) := ⟨_, rfl⟩
  rw [← hpd] at hp hRm hhr hEs htu
  have hcT : 0 ≤ -cT := by
    have : 0 ≤ -cT * p := by rw [← hRm]; exact hRm0
    exact nonneg_of_mul_nonneg_left this hp
  have hρ0 := S.waveRho_nonneg hπ
  have hR0 := S.harmR_nonneg
  have hrw : ∀ t, ηs + 1 ≤ t → restW ηs F dc t ≤ F + dc := by
    intro t ht
    unfold restW
    have : exp (-(7 / 2) * (t - ηs - 1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this hF0]
  -- a bond whose harmonic strain is at most `En` drifts
  have gen : ∀ s En : ℝ, ηs + 1 ≤ s → 0 ≤ En →
      -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
        - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re) ≤ En * p →
      rU * En + 2 * (Fn + dn) ≤ 1 → U (s + 1) - U s ≤ d := by
    intro s En hs hEn hstr hnum
    have r1 := abs_le.mp (hre s hs)
    have r2 := abs_le.mp (hre (s + 1) (by linarith))
    have w1 := hrw s hs
    have w2 := hrw (s + 1) (by linarith)
    have s1 := mul_le_mul_of_nonneg_left hstr hcT
    have s2 : -cT * (En * p) = Rm * En := by rw [hRm]; ring
    have s3 : Rm * En ≤ rU * d * En := mul_le_mul_of_nonneg_right hr2 hEn
    have s4 := mul_le_mul_of_nonneg_right hnum hd.le
    beta_reduce at r1 r2
    linarith
  intro s hs
  have hs' : ηs + 1 ≤ s := by linarith
  rcases le_total (s + 1) 0 with c | c
  · -- behind the tip
    have key := (abs_le.mp (S.harm_bond W c)).2
    rw [← hpd] at key
    obtain ⟨φ, hφd⟩ : ∃ φ : ℝ, φ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s + 1 / 2) := ⟨_, rfl⟩
    rw [← hφd] at key
    have hφ1 : φ ≤ π / 2 + cn := by
      have : ξ₁ * (ηs + 2 + 1 / 2) ≤ ξ₁ * (s + 1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hξ.le
      rw [hφd]; rw [hψ] at hφ; linarith
    have hφ0 : 0 ≤ φ := by
      have : ξ₁ * (s + 1 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hξ.le (by linarith)
      rw [hφd]; linarith
    have hcφ : -cn ≤ cos φ := by
      rcases le_total φ (π / 2) with c' | c'
      · exact le_trans (by linarith)
          (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) c')
      · have e : cos φ = -sin (φ - π / 2) := by
          rw [sin_sub, sin_pi_div_two, cos_pi_div_two]; ring
        have := sin_le (show 0 ≤ φ - π / 2 by linarith)
        rw [e]; linarith
    have x1 : exp (3 * (s + 1)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have x2 : exp (3 * s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hRb : harmR k kp β * (exp (3 * (s + 1)) + exp (3 * s)) ≤ 2 * hr * p := by
      have := mul_le_mul_of_nonneg_left (show exp (3 * (s + 1)) + exp (3 * s) ≤ 2 by linarith) hR0
      linarith
    have q1 : waveRho k b kp ξ₁ ζ₁ β * (-cn) ≤ waveRho k b kp ξ₁ ζ₁ β * cos φ :=
      mul_le_mul_of_nonneg_left hcφ hρ0
    have q2 : waveRho k b kp ξ₁ ζ₁ β * cn ≤ ρu * cn := mul_le_mul_of_nonneg_right hρu hcn0
    have q3 : p * (1 - waveRho k b kp ξ₁ ζ₁ β * cos φ) ≤ p * (1 + ρu * cn) :=
      mul_le_mul_of_nonneg_left (by linarith) hp.le
    refine gen s (1 + ρu * cn + 2 * hr) hs' ?_ (by linarith) hn1
    have : 0 ≤ ρu * cn := mul_nonneg (hρ0.trans hρu) hcn0
    have : 0 ≤ hr := by
      have : 0 ≤ hr * p := hR0.trans hhr
      exact nonneg_of_mul_nonneg_left this hp
    linarith
  · rcases le_total s 0 with c0 | c0
    · exact gen s Es hs' hEs0 (hEs s (by linarith) c0) hn2
    · have a1 := (abs_le.mp (W.re_UcF_ahead_le S.hβ (fun x => (S.Up_re' x).1)
        (fun x => (S.Up_re' x).2) c0)).2
      have a2 := (abs_le.mp (W.re_UcF_ahead_le S.hβ (fun x => (S.Up_re' x).1)
        (fun x => (S.Up_re' x).2) (show 0 ≤ s + 1 by linarith))).1
      exact gen s (2 * tu) hs' (by linarith) (by linarith) hn3

end LatticeFracture

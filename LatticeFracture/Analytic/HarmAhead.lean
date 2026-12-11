/-
# The harmonic strain of a bond that reaches ahead of the tip

For the trial position below the crack the bonds right of the window reach ahead of the tip.
The left end of such a bond is given by the wake form anchored at the tip value
(`SupKData.harm_wake_anchored`), the right end lies between the exponential lower bound
ahead of the tip (`SupKData.ahead_exp`) and the tip value (`WHData.re_UcF_ahead_le`).
`SupKData.harm_bond_ahead` is the resulting two-sided bound of the strain, relative to the
drift, for the left end in a short interval `[-uh, -ul]`, with all numbers as hypotheses.
-/
import LatticeFracture.Analytic.HarmWindow
import LatticeFracture.Analytic.TrialEnd
import LatticeFracture.WienerHopf.AheadExp
import LatticeFracture.WienerHopf.AheadBound
import LatticeFracture.WienerHopf.SupAhead

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- Exponential of a negative number from below: `(1 − y/n)^n ≤ e^{−y}` for `y ≤ n`. -/
theorem exp_ge_of_neg {y l : ℝ} (n : ℕ) (hn : 0 < n) (hy : y ≤ n)
    (hl : l ≤ (1 - y / n) ^ n) : l ≤ Real.exp (-y) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ 1 - y / n := by
    have : y / n ≤ 1 := (div_le_one hn').mpr hy
    linarith
  have h1 : 1 - y / n ≤ Real.exp (-(y / n)) := by
    have := Real.add_one_le_exp (-(y / n))
    linarith
  have e : Real.exp (-y) = Real.exp (-(y / n)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [e]
  exact hl.trans (pow_le_pow_left₀ h0 h1 n)

/-- Product of three enclosed nonnegative factors, the last one inverted. -/
theorem prod_quot_encl {c s D cm cM sm sM dm dM : ℝ} (hc1 : cm ≤ c) (hc2 : c ≤ cM)
    (hs1 : sm ≤ s) (hs2 : s ≤ sM) (hd1 : dm ≤ D) (hd2 : D ≤ dM) (hcm : 0 ≤ cm) (hsm : 0 ≤ sm)
    (hdm : 0 < dm) : cm * sm / dM ≤ c * s / D ∧ c * s / D ≤ cM * sM / dm := by
  have hD : 0 < D := lt_of_lt_of_le hdm hd1
  have hdM : 0 < dM := lt_of_lt_of_le hD hd2
  have a1 : cm * sm ≤ c * s := mul_le_mul hc1 hs1 hsm (hcm.trans hc1)
  have a2 : c * s ≤ cM * sM := mul_le_mul hc2 hs2 (hsm.trans hs1) (hcm.trans (hc1.trans hc2))
  constructor
  · rw [div_le_div_iff₀ hdM hD]
    have : cm * sm * D ≤ c * s * D := mul_le_mul_of_nonneg_right a1 hD.le
    have h2 : c * s * D ≤ c * s * dM :=
      mul_le_mul_of_nonneg_left hd2 (mul_nonneg (hcm.trans hc1) (hsm.trans hs1))
    linarith
  · rw [div_le_div_iff₀ hD hdm]
    have : c * s * dm ≤ c * s * D :=
      mul_le_mul_of_nonneg_left hd1 (mul_nonneg (hcm.trans hc1) (hsm.trans hs1))
    have h2 : c * s * D ≤ cM * sM * D := mul_le_mul_of_nonneg_right a2 hD.le
    linarith

set_option maxHeartbeats 800000 in
/-- **A bond whose right end is ahead of the tip.** -/
theorem SupKData.harm_bond_ahead (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ Real.pi)
    {s ul uh xl xu χl χu ρl ρu βl βu cm cM sm sM dm dM el e0 pu hl tu hr gl gu : ℝ}
    (hs1 : -uh ≤ s) (hs2 : s ≤ -ul) (hul : 0 ≤ ul) (huh : uh ≤ 1)
    (hx1 : xl ≤ ξ₁) (hx2 : ξ₁ ≤ xu) (hxl : 0 ≤ xl) (hxu : xu ≤ 3)
    (hχ1 : χl ≤ waveChi k b kp ξ₁ ζ₁ β) (hχ2 : waveChi k b kp ξ₁ ζ₁ β ≤ χu) (hχl : 0 ≤ χl)
    (hρ1 : ρl ≤ waveRho k b kp ξ₁ ζ₁ β) (hρ2 : waveRho k b kp ξ₁ ζ₁ β ≤ ρu) (hρl : 0 ≤ ρl)
    (hβ1 : βl ≤ β) (hβ2 : β ≤ βu) (hβl : 0 ≤ βl)
    (hB : χu + xu * uh / 2 ≤ 157 / 100)
    (hcm : cm ≤ cosL (χu + xu * uh / 2)) (hcm0 : 0 ≤ cm) (hcM : cosU (χl + xl * ul / 2) ≤ cM)
    (hsm : sm ≤ sinL (xl * ul / 2)) (hsm0 : 0 ≤ sm) (hsM : sinU (xu * uh / 2) ≤ sM)
    (hdm : dm ≤ sinL (xl / 2)) (hdm0 : 0 < dm) (hdM : sinU (xu / 2) ≤ dM)
    (hel : el ≤ Real.exp (-(βu * (1 - ul)))) (hel0 : 0 ≤ el)
    (he0 : e0 ≤ Real.exp (-0.079)) (he00 : 0 ≤ e0)
    (hpu : kp / (k - b) ≤ pu)
    (hbr : 0 ≤ βl * el - (0.3108 + 0.0853 * βu))
    (hhl : hl * pu ≤ e0 * (βl * el - (0.3108 + 0.0853 * βu))) (hhl0 : 0 ≤ hl)
    (htu : (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re ≤ tu * (kp / (k - b)))
    (hhr : harmR k kp β ≤ hr * (kp / (k - b)))
    (hgl : gl ≤ ul - ρu * (cM * sM / dm)) (hgu : uh - ρl * (cm * sm / dM) ≤ gu) :
    (gl - 2 * hr) * (kp / (k - b))
        ≤ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
    ∧ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
        ≤ (tu - hl + gu + 2 * hr) * (kp / (k - b)) := by
  have hξ := S.kd.hξ
  have hp : 0 < kp / (k - b) := div_pos S.kd.hkp (by linarith [S.kd.hbk])
  have hβ := S.hβ
  have hR := S.harmR_nonneg
  have hs0 : s ≤ 0 := by linarith
  have hη : 0 ≤ s + 1 := by linarith
  -- the left end
  have key := abs_le.mp (S.harm_wake_anchored W hπ hs0)
  have hexp : Real.exp (3 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hrest : harmR k kp β * (1 + Real.exp (3 * s)) ≤ 2 * hr * (kp / (k - b)) := by
    have : harmR k kp β * (1 + Real.exp (3 * s)) ≤ harmR k kp β * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hR
    linarith
  -- the trigonometric factor
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = -s := ⟨_, rfl⟩
  have hu1 : ul ≤ u := by rw [hu]; linarith
  have hu2 : u ≤ uh := by rw [hu]; linarith
  have hu0 : 0 ≤ u := hul.trans hu1
  have hxu0 : 0 ≤ xu := hxl.trans (hx1.trans hx2)
  have m1 : xl * ul ≤ ξ₁ * u := mul_le_mul hx1 hu1 hul hξ.le
  have m2 : ξ₁ * u ≤ xu * uh := mul_le_mul hx2 hu2 hu0 hxu0
  have m0 : 0 ≤ xl * ul := mul_nonneg hxl hul
  obtain ⟨c1, c2, -, -⟩ := trig_encl (x := waveChi k b kp ξ₁ ζ₁ β + ξ₁ * u / 2)
    (A := χl + xl * ul / 2) (B := χu + xu * uh / 2) (by linarith) (by linarith) (by linarith) hB
  obtain ⟨-, -, s1, s2⟩ := trig_encl (x := ξ₁ * u / 2) (A := xl * ul / 2) (B := xu * uh / 2)
    (by linarith) (by linarith) (by linarith) (by linarith [hχl.trans (hχ1.trans hχ2)])
  obtain ⟨-, -, d1, d2⟩ := trig_encl (x := ξ₁ / 2) (A := xl / 2) (B := xu / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨q1, q2⟩ := prod_quot_encl (hcm.trans c1) (c2.trans hcM) (hsm.trans s1) (s2.trans hsM)
    (hdm.trans d1) (d2.trans hdM) hcm0 hsm0 hdm0
  have hD : 0 < Real.sin (ξ₁ / 2) := lt_of_lt_of_le hdm0 (hdm.trans d1)
  have hρ0 : 0 ≤ waveRho k b kp ξ₁ ζ₁ β := hρl.trans hρ1
  have hq0 : 0 ≤ cm * sm / dM :=
    div_nonneg (mul_nonneg hcm0 hsm0) (hdm0.le.trans ((hdm.trans d1).trans (d2.trans hdM)))
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Real.cos (waveChi k b kp ξ₁ ζ₁ β + ξ₁ * u / 2)
      * Real.sin (ξ₁ * u / 2) / Real.sin (ξ₁ / 2) := ⟨_, rfl⟩
  rw [← hQ] at q1 q2
  have hQ0 : 0 ≤ Q := hq0.trans q1
  have r1 : ρl * (cm * sm / dM) ≤ waveRho k b kp ξ₁ ζ₁ β * Q := mul_le_mul hρ1 q1 hq0 hρ0
  have r2 : waveRho k b kp ξ₁ ζ₁ β * Q ≤ ρu * (cM * sM / dm) :=
    mul_le_mul hρ2 q2 hQ0 (hρ0.trans hρ2)
  have etrig : kp / (k - b) * waveRho k b kp ξ₁ ζ₁ β / (2 * Real.sin (ξ₁ / 2))
      * (Real.sin (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * s) - Real.sin (waveChi k b kp ξ₁ ζ₁ β))
      = kp / (k - b) * (waveRho k b kp ξ₁ ζ₁ β * Q) := by
    rw [Real.sin_sub_sin, hQ]
    have e1 : (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * s - waveChi k b kp ξ₁ ζ₁ β) / 2 = ξ₁ * u / 2 := by
      rw [hu]; ring
    have e2 : (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * s + waveChi k b kp ξ₁ ζ₁ β) / 2
        = waveChi k b kp ξ₁ ζ₁ β + ξ₁ * u / 2 := by rw [hu]; ring
    rw [e1, e2]
    have := hD.ne'
    field_simp
  rw [etrig] at key
  have es : -(kp / (k - b) * s) = kp / (k - b) * u := by rw [hu]; ring
  -- the right end
  have hup := (abs_le.mp (W.re_UcF_ahead_le hβ (fun x => (S.Up_re' x).1)
    (fun x => (S.Up_re' x).2) hη)).2
  have hlow := (abs_le.mp (S.ahead_exp W hη)).1
  have hP := (abs_le.mp S.ahead_P).1
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re := ⟨_, rfl⟩
  rw [← hE] at hlow
  have hE1 : e0 ≤ E := by
    rw [hE]; exact he0.trans (Real.exp_le_exp.mpr (by linarith))
  have hx : el ≤ Real.exp (-β * (s + 1)) := by
    refine hel.trans (Real.exp_le_exp.mpr ?_)
    have a1 : β * (s + 1) ≤ βu * (s + 1) := mul_le_mul_of_nonneg_right hβ2 hη
    have a2 : βu * (s + 1) ≤ βu * (1 - ul) :=
      mul_le_mul_of_nonneg_left (by linarith) (hβl.trans (hβ1.trans hβ2))
    linarith
  have hbe : βl * el ≤ β * Real.exp (-β * (s + 1)) := mul_le_mul hβ1 hx hel0 hβ.le
  have hbr2 : βl * el - (0.3108 + 0.0853 * βu)
      ≤ β * Real.exp (-β * (s + 1)) - (0.3108 + 0.0853 * β) := by linarith
  have hlow2 : hl * (kp / (k - b)) ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re := by
    have a1 : hl * (kp / (k - b)) ≤ hl * pu := mul_le_mul_of_nonneg_left hpu hhl0
    have a2 : e0 * (βl * el - (0.3108 + 0.0853 * βu))
        ≤ E * (β * Real.exp (-β * (s + 1)) - (0.3108 + 0.0853 * β)) :=
      mul_le_mul hE1 hbr2 hbr (he00.trans hE1)
    have a3 : E * (β * Real.exp (-β * (s + 1)) - (0.3108 + 0.0853 * β))
        = β * E * Real.exp (-β * (s + 1)) - E * (0.3108 + 0.0853 * β) := by ring
    linarith
  have g1 := mul_le_mul_of_nonneg_left r1 hp.le
  have g2 := mul_le_mul_of_nonneg_left r2 hp.le
  have gu1 := mul_le_mul_of_nonneg_right hu1 hp.le
  have gu2 := mul_le_mul_of_nonneg_right hu2 hp.le
  have gg1 := mul_le_mul_of_nonneg_right hgl hp.le
  have gg2 := mul_le_mul_of_nonneg_right hgu hp.le
  have k1 := key.1
  have k2 := key.2
  have ht := htu
  constructor
  · linarith
  · linarith

/-- **A bond behind the tip, right of the window, by its phase.** -/
theorem SupKData.harm_bond_phase (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ Real.pi)
    {ηs ψ s T xl xu cL cU rr : ℝ} (hx1 : xl ≤ ξ₁) (hx2 : ξ₁ ≤ xu)
    (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    (h1 : ηs + 1 ≤ s) (h2 : s ≤ ηs + T) (hs : s + 1 ≤ 0)
    (hcos : ∀ θ, ψ - xu * T ≤ θ → θ ≤ ψ - xl → cL ≤ Real.cos θ ∧ Real.cos θ ≤ cU)
    (hrr : harmR k kp β * 2 ≤ rr * (kp / (k - b))) :
    (1 - waveRho k b kp ξ₁ ζ₁ β * cU - rr) * (kp / (k - b))
        ≤ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
    ∧ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
        ≤ (1 - waveRho k b kp ξ₁ ζ₁ β * cL + rr) * (kp / (k - b)) := by
  have hξ := S.kd.hξ
  have hp : 0 < kp / (k - b) := div_pos S.kd.hkp (by linarith [S.kd.hbk])
  have hρ := S.waveRho_nonneg hπ
  have hR := S.harmR_nonneg
  have key := abs_le.mp (S.harm_bond W hs)
  have x1 : Real.exp (3 * (s + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have x2 : Real.exp (3 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hRb : harmR k kp β * (Real.exp (3 * (s + 1)) + Real.exp (3 * s))
      ≤ rr * (kp / (k - b)) :=
    (mul_le_mul_of_nonneg_left (by linarith) hR).trans hrr
  have hd0 : 0 ≤ s - ηs := by linarith
  have m1 : xl ≤ ξ₁ * (s - ηs) := by nlinarith
  have m2 : ξ₁ * (s - ηs) ≤ xu * T := mul_le_mul hx2 (by linarith) hd0 (hξ.le.trans hx2)
  obtain ⟨c1, c2⟩ := hcos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s + 1 / 2))
    (by rw [hψ]; linarith) (by rw [hψ]; linarith)
  have hpρ : 0 ≤ kp / (k - b) * waveRho k b kp ξ₁ ζ₁ β := mul_nonneg hp.le hρ
  have a1 := mul_le_mul_of_nonneg_left c1 hpρ
  have a2 := mul_le_mul_of_nonneg_left c2 hpρ
  constructor
  · linarith [key.1]
  · linarith [key.2]

/-- **Crude bound of the strain of any bond with left end behind the tip.** -/
theorem SupKData.harm_bond_crude (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ Real.pi)
    {s tu hr : ℝ} (hs : s ≤ 0)
    (htu : (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re ≤ tu * (kp / (k - b)))
    (hhr : harmR k kp β ≤ hr * (kp / (k - b))) :
    (-waveRho k b kp ξ₁ ζ₁ β - 2 * hr) * (kp / (k - b))
        ≤ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
    ∧ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
        ≤ (2 * tu + 1 + waveRho k b kp ξ₁ ζ₁ β + 2 * hr) * (kp / (k - b)) := by
  have hξ := S.kd.hξ
  have hp : 0 < kp / (k - b) := div_pos S.kd.hkp (by linarith [S.kd.hbk])
  have hρ := S.waveRho_nonneg hπ
  have hR := S.harmR_nonneg
  have hH0 : 0 ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re :=
    (abs_nonneg _).trans (W.re_UcF_ahead_le S.hβ (fun x => (S.Up_re' x).1)
      (fun x => (S.Up_re' x).2) le_rfl)
  have htu0 : 0 ≤ tu * (kp / (k - b)) := hH0.trans htu
  have hpρ : 0 ≤ kp / (k - b) * waveRho k b kp ξ₁ ζ₁ β := mul_nonneg hp.le hρ
  have x2 : Real.exp (3 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rcases le_total (s + 1) 0 with c | c
  · have key := abs_le.mp (S.harm_bond W c)
    have x1 : Real.exp (3 * (s + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hRb : harmR k kp β * (Real.exp (3 * (s + 1)) + Real.exp (3 * s))
        ≤ 2 * hr * (kp / (k - b)) := by
      have := mul_le_mul_of_nonneg_left (by linarith : Real.exp (3 * (s + 1)) + Real.exp (3 * s)
        ≤ 2) hR
      linarith
    have c1 := Real.neg_one_le_cos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s + 1 / 2))
    have c2 := Real.cos_le_one (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s + 1 / 2))
    have a1 := mul_le_mul_of_nonneg_left c1 hpρ
    have a2 := mul_le_mul_of_nonneg_left c2 hpρ
    have k1 := key.1
    have k2 := key.2
    constructor
    · linarith
    · linarith
  · have key := abs_le.mp (S.harm_wake_anchored W hπ hs)
    have hrest : harmR k kp β * (1 + Real.exp (3 * s)) ≤ 2 * hr * (kp / (k - b)) := by
      have := mul_le_mul_of_nonneg_left (by linarith : 1 + Real.exp (3 * s) ≤ 2) hR
      linarith
    have hup := abs_le.mp (W.re_UcF_ahead_le S.hβ (fun x => (S.Up_re' x).1)
      (fun x => (S.Up_re' x).2) c)
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = -s := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; linarith
    have hu1 : u ≤ 1 := by rw [hu]; linarith
    have hD : 0 < Real.sin (ξ₁ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hsn0 : 0 ≤ Real.sin (ξ₁ * u / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, mul_nonneg hξ.le hu0])
    have hsn1 : Real.sin (ξ₁ * u / 2) ≤ Real.sin (ξ₁ / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos, mul_nonneg hξ.le hu0])
        (by linarith) (by nlinarith)
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Real.cos (waveChi k b kp ξ₁ ζ₁ β + ξ₁ * u / 2)
        * Real.sin (ξ₁ * u / 2) / Real.sin (ξ₁ / 2) := ⟨_, rfl⟩
    have hQabs : |Q| ≤ 1 := by
      rw [hQ, abs_div, abs_mul, abs_of_pos hD, abs_of_nonneg hsn0, div_le_one hD]
      have := Real.abs_cos_le_one (waveChi k b kp ξ₁ ζ₁ β + ξ₁ * u / 2)
      nlinarith [abs_nonneg (Real.cos (waveChi k b kp ξ₁ ζ₁ β + ξ₁ * u / 2))]
    obtain ⟨q1, q2⟩ := abs_le.mp hQabs
    have etrig : kp / (k - b) * waveRho k b kp ξ₁ ζ₁ β / (2 * Real.sin (ξ₁ / 2))
        * (Real.sin (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * s) - Real.sin (waveChi k b kp ξ₁ ζ₁ β))
        = kp / (k - b) * waveRho k b kp ξ₁ ζ₁ β * Q := by
      rw [Real.sin_sub_sin, hQ]
      have e1 : (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * s - waveChi k b kp ξ₁ ζ₁ β) / 2 = ξ₁ * u / 2 := by
        rw [hu]; ring
      have e2 : (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * s + waveChi k b kp ξ₁ ζ₁ β) / 2
          = waveChi k b kp ξ₁ ζ₁ β + ξ₁ * u / 2 := by rw [hu]; ring
      rw [e1, e2]
      have := hD.ne'
      field_simp
    rw [etrig] at key
    have es : kp / (k - b) * s = -(kp / (k - b) * u) := by rw [hu]; ring
    rw [es] at key
    have a1 := mul_le_mul_of_nonneg_left q1 hpρ
    have a2 := mul_le_mul_of_nonneg_left q2 hpρ
    have g1 := mul_nonneg hp.le hu0
    have g2 := mul_le_mul_of_nonneg_left hu1 hp.le
    have k1 := key.1
    have k2 := key.2
    have h1 := hup.1
    have h2 := hup.2
    constructor
    · linarith
    · linarith

end LatticeFracture

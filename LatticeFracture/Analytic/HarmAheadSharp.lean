/-
# A bond reaching ahead of the tip, sharp version

`SupKData.harm_bond_ahead_sharp`: the two-sided bound of the strain of a bond whose left end is
behind the tip and whose right end is ahead of it, with the sharp profile ahead of the tip
(`SupKData.ahead_exp_sharp`) and the exact tip value (`SupKData.tip_exact`).  The drop of the
profile from the tip to the right end is `β g (1 - e^{-β(s+1)})` up to `g · err`, so that no
sign condition on the lower bound of the profile is needed.
-/
import LatticeFracture.Analytic.HarmAhead
import LatticeFracture.Analytic.DevCell

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- Range of the crossing position from the range of its wave phase and a box of the wave
phase constant. -/
theorem eta_range_box {χ ξ ηs ψ xl xu χl χu ψ1 ψ2 elo ehi : ℝ}
    (hψ : ψ = χ - ξ * (ηs + 1 / 2)) (hχ1 : χl ≤ χ) (hχ2 : χ ≤ χu)
    (hx1 : xl < ξ) (hx2 : ξ < xu) (hxl : 0 < xl) (h1 : ψ1 ≤ ψ) (h2 : ψ ≤ ψ2)
    (h3 : χu - ψ1 ≤ 0) (hlo : xl * (elo + 1 / 2) ≤ χl - ψ2)
    (hhi : χu - ψ1 ≤ xu * (ehi + 1 / 2)) : elo ≤ ηs ∧ ηs ≤ ehi := by
  have hξ : 0 < ξ := by linarith
  have hN1 : χl - ψ2 ≤ ξ * (ηs + 1 / 2) := by linarith
  have hN2 : ξ * (ηs + 1 / 2) ≤ χu - ψ1 := by linarith
  have hneg : ηs + 1 / 2 ≤ 0 := by
    by_contra h
    push_neg at h
    nlinarith [mul_pos hξ h]
  constructor
  · have : xl * (elo + 1 / 2) ≤ xl * (ηs + 1 / 2) := by nlinarith
    have := le_of_mul_le_mul_left this hxl
    linarith
  · have hxu : 0 < xu := by linarith
    have : xu * (ηs + 1 / 2) ≤ xu * (ehi + 1 / 2) := by nlinarith
    have := le_of_mul_le_mul_left this hxu
    linarith

set_option maxHeartbeats 800000 in
/-- **A bond whose right end is ahead of the tip**, with the sharp profile ahead of the tip and
the exact tip value: the drop `H(0) - H(s+1)` lies between `dl` and `du` drifts. -/
theorem SupKData.harm_bond_ahead_sharp (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ Real.pi)
    {s ul uh xl xu χl χu ρl ρu βl βu cm cM sm sM dm dM el elU pl pu dl du hr gl gu : ℝ}
    (hs1 : -uh ≤ s) (hs2 : s ≤ -ul) (hul : 0 ≤ ul) (huh : uh ≤ 1)
    (hx1 : xl ≤ ξ₁) (hx2 : ξ₁ ≤ xu) (hxl : 0 ≤ xl) (hxu : xu ≤ 3)
    (hχ1 : χl ≤ waveChi k b kp ξ₁ ζ₁ β) (hχ2 : waveChi k b kp ξ₁ ζ₁ β ≤ χu) (hχl : 0 ≤ χl)
    (hρ1 : ρl ≤ waveRho k b kp ξ₁ ζ₁ β) (hρ2 : waveRho k b kp ξ₁ ζ₁ β ≤ ρu) (hρl : 0 ≤ ρl)
    (hβ1 : βl ≤ β) (hβ2 : β ≤ βu) (hβl : 0 ≤ βl)
    (hB : χu + xu * uh / 2 ≤ 157 / 100)
    (hcm : cm ≤ cosL (χu + xu * uh / 2)) (hcm0 : 0 ≤ cm) (hcM : cosU (χl + xl * ul / 2) ≤ cM)
    (hsm : sm ≤ sinL (xl * ul / 2)) (hsm0 : 0 ≤ sm) (hsM : sinU (xu * uh / 2) ≤ sM)
    (hdm : dm ≤ sinL (xl / 2)) (hdm0 : 0 < dm) (hdM : sinU (xu / 2) ≤ dM)
    (hel : el ≤ Real.exp (-(βu * (1 - ul))))
    (helU : Real.exp (-(βl * (1 - uh))) ≤ elU) (helU1 : elU ≤ 1)
    (hpl : pl ≤ kp / (k - b)) (hpl0 : 0 < pl) (hpu : kp / (k - b) ≤ pu)
    (hdu : 1.0239 * (βu * (1 - el) + (0.1003 + 0.02385 * βu)) ≤ du * pl)
    (hdl0 : 0 ≤ dl)
    (hdl : dl = 0 ∨ dl * pu ≤ 0.9767 * βl * (1 - elU) - 1.0239 * (0.1003 + 0.02385 * βu))
    (hhr : harmR k kp β ≤ hr * (kp / (k - b)))
    (hgl : gl ≤ ul - ρu * (cM * sM / dm)) (hgu : uh - ρl * (cm * sm / dM) ≤ gu) :
    (gl + dl - 2 * hr) * (kp / (k - b))
        ≤ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
    ∧ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
        ≤ (du + gu + 2 * hr) * (kp / (k - b)) := by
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
  have hb := abs_le.mp (S.ahead_exp_sharp W hη)
  obtain ⟨f1, f2⟩ := kernel_factor_range S.ahead_P_sharp
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re := ⟨_, rfl⟩
  rw [← hE] at hb f1 f2
  have hT := S.tip_exact W
  rw [← hE] at hT
  have hE0 : 0 ≤ E := by linarith
  have hβu0 : 0 ≤ βu := hβl.trans (hβ1.trans hβ2)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (-β * (s + 1)) := ⟨_, rfl⟩
  rw [← hX] at hb
  have hx : el ≤ X := by
    rw [hX]
    refine hel.trans (Real.exp_le_exp.mpr ?_)
    have a1 : β * (s + 1) ≤ βu * (s + 1) := mul_le_mul_of_nonneg_right hβ2 hη
    have a2 : βu * (s + 1) ≤ βu * (1 - ul) := mul_le_mul_of_nonneg_left (by linarith) hβu0
    linarith
  have hxU : X ≤ elU := by
    rw [hX]
    refine le_trans (Real.exp_le_exp.mpr ?_) helU
    have a1 : βl * (1 - uh) ≤ β * (s + 1) := mul_le_mul hβ1 (by linarith) (by linarith) hβ.le
    linarith
  have hX1 : X ≤ 1 := hxU.trans helU1
  have t1 : β * E * (1 - X) ≤ 1.0239 * βu * (1 - el) := by
    have a := mul_le_mul f2 hβ2 hβ.le (by norm_num)
    have c := mul_le_mul a (show 1 - X ≤ 1 - el by linarith) (by linarith)
      (mul_nonneg (by norm_num) hβu0)
    linarith [show E * β * (1 - X) = β * E * (1 - X) by ring]
  have t3 : E * (0.1003 + 0.02385 * β) ≤ 1.0239 * (0.1003 + 0.02385 * βu) :=
    mul_le_mul f2 (by linarith) (by positivity) (by norm_num)
  have e3 : β * E * (1 - X) = β * E - β * E * X := by ring
  have hdu0 : 0 ≤ du := by
    have h1 : 0 ≤ 1.0239 * (βu * (1 - el) + (0.1003 + 0.02385 * βu)) := by
      have : 0 ≤ βu * (1 - el) := mul_nonneg hβu0 (by linarith)
      linarith
    exact nonneg_of_mul_nonneg_left (h1.trans hdu) hpl0
  have hDu : (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re
      - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re ≤ du * (kp / (k - b)) := by
    have a1 : du * pl ≤ du * (kp / (k - b)) := mul_le_mul_of_nonneg_left hpl hdu0
    have a2 := hb.1
    linarith
  have hDl : dl * (kp / (k - b)) ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re
      - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re := by
    rcases hdl with h | h
    · rw [h, zero_mul]; linarith
    · have a1 : dl * (kp / (k - b)) ≤ dl * pu := mul_le_mul_of_nonneg_left hpu hdl0
      have t1' : 0.9767 * βl * (1 - elU) ≤ β * E * (1 - X) := by
        have a := mul_le_mul f1 hβ1 hβl hE0
        have c := mul_le_mul a (show 1 - elU ≤ 1 - X by linarith) (by linarith)
          (mul_nonneg hE0 hβ.le)
        linarith [show E * β * (1 - X) = β * E * (1 - X) by ring]
      have a2 := hb.2
      linarith
  have g1 := mul_le_mul_of_nonneg_left r1 hp.le
  have g2 := mul_le_mul_of_nonneg_left r2 hp.le
  have gu1 := mul_le_mul_of_nonneg_right hu1 hp.le
  have gu2 := mul_le_mul_of_nonneg_right hu2 hp.le
  have gg1 := mul_le_mul_of_nonneg_right hgl hp.le
  have gg2 := mul_le_mul_of_nonneg_right hgu hp.le
  have k1 := key.1
  have k2 := key.2
  constructor
  · linarith
  · linarith

end LatticeFracture

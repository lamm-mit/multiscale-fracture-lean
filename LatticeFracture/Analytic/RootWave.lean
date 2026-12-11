/-
# The slope condition at a root from the wave form of the harmonic crack

`SupKData.wave_bond`: right of the window and behind the tip the strain of a bond is the tip
multiple times the wave form of the harmonic crack, up to the rest.
`SupKData.root_slope`: at a root the slope condition of `AffSol.pattern_of_root`, from the range of
the tip multiple, the rest bound, the wake bound and explicit trigonometric numbers; the bonds
whose right end is ahead of the tip enter through an upper bound of the harmonic bond strain.
-/
import LatticeFracture.Fracture.RootPoint
import LatticeFracture.Analytic.HarmWindow
import LatticeFracture.Analytic.SysFields
import LatticeFracture.Analytic.Rho975
import LatticeFracture.Analytic.HarmAhead
import LatticeFracture.Analytic.PhaseTools

namespace LatticeFracture

open Real

variable {k k₁ b kp ξ₁ ζ₁ β ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- **A bond right of the window and behind the tip in wave form.** -/
theorem SupKData.wave_bond (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {cT F dc s : ℝ}
    (hr : restP U (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) cT ηs F dc)
    (h1 : ηs + 1 ≤ s) (h2 : s + 1 ≤ 0) :
    |U (s + 1) - U s - -cT * (kp / (k - b)) * (1 - waveRho k b kp ξ₁ ζ₁ β
        * cos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s + 1 / 2)))|
      ≤ F * (1 + exp (-(7 / 2))) + 2 * dc
        + |cT| * (harmR k kp β * (exp (3 * (s + 1)) + exp (3 * s))) := by
  obtain ⟨hF, hr2⟩ := hr
  have a0 := (hr2 s h1).trans (restW_le (y := 0) hF (by linarith))
  have a1 := (hr2 (s + 1) (by linarith)).trans (restW_le (y := 1) hF (by linarith))
  beta_reduce at a0 a1
  rw [mul_zero, exp_zero, mul_one] at a0
  rw [mul_one] at a1
  have hb := S.harm_bond W h2
  have hc : |cT * (-((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
        - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
        - kp / (k - b) * (1 - waveRho k b kp ξ₁ ζ₁ β
            * cos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s + 1 / 2))))|
      ≤ |cT| * (harmR k kp β * (exp (3 * (s + 1)) + exp (3 * s))) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  rw [abs_le] at a0 a1 hc ⊢
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, hc.1, hc.2]

set_option maxHeartbeats 1600000 in
/-- **The slope condition at a root, wave form.** -/
theorem SupKData.root_slope (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ π)
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -3) (hk : 0 < k) (hk₁ : 0 ≤ k₁)
    {ν cc : ℝ} (hν : 0 < ν) (hνπ : ν ≤ π / 2) (hνb : ν ^ 2 * b = 2 * k)
    (hc : 2 * sin (ν / 2) ≤ (1 + cc) * sin ν)
    (hφ : U (ηs + 1) - U ηs = d)
    {cT F dc g ρ χ ψ p Rm rL rU hr wu δ e1U m R xs σs c2n dw da : ℝ}
    (hρ : ρ = waveRho k b kp ξ₁ ζ₁ β) (hχ : χ = waveChi k b kp ξ₁ ζ₁ β)
    (hψ : ψ = χ - ξ₁ * (ηs + 1 / 2)) (hp : p = kp / (k - b)) (hRm : Rm = -cT * p)
    (hrest : restP U (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) cT ηs F dc)
    (hg : wkU U ηs d g)
    (hr1 : rL ≤ Rm) (hr2 : Rm ≤ rU) (hrL : 0 ≤ rL)
    (hhr : harmR k kp β ≤ hr * p) (hwu : exp (3 * (ηs + 3)) * (1 + exp (-3)) ≤ wu)
    (hdc : 0 ≤ dc)
    (hδ : F * (1 + exp (-(7 / 2))) + 2 * dc + rU * (hr * wu) ≤ δ)
    (hph1 : 0 ≤ ψ - 2 * ξ₁) (hph2 : ψ - ξ₁ ≤ π)
    (he1 : 1 - ρ * cos (ψ - ξ₁) ≤ e1U) (he1U : 0 ≤ e1U)
    (hm : rU * e1U ≤ d - m) (hm0 : 0 ≤ m)
    (hR : k * (rU * e1U + δ - d) + k₁ * g ≤ R) (hR0 : 0 ≤ R)
    (hxs0 : 0 ≤ xs) (hxs1 : xs ≤ 1) (hσ : sin (ν * xs) ≤ σs * sin ν) (hσ1 : σs ≤ 1)
    (hc2n : c2n ≤ 2 * ρ * sin (ξ₁ * xs / 2) * sin (ψ - ξ₁ - ξ₁ * xs / 2)) (hc2n0 : 0 ≤ c2n)
    (hdw : ∀ θ, χ + ξ₁ ≤ θ → θ ≤ ψ - 3 / 2 * ξ₁ → dw ≤ 2 * ρ * sin (ξ₁ / 2) * sin θ)
    (hdw0 : 0 ≤ dw) (hda0 : 0 ≤ da)
    (hah : ∀ s, -1 ≤ s → s ≤ ηs + 3 →
      -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
        + da * p ≤ p * (1 - ρ * cos (χ - ξ₁ * (s - 1 + 1 / 2))))
    (hc1 : R * cc ≤ 2 * k * ((1 - σs) * m - (1 + σs) * δ))
    (hc2 : R * cc ≤ 2 * k * (rL * c2n - 2 * δ))
    (hcw : 2 * δ + 2 * (rU * hr) ≤ rL * dw) (hca : 2 * δ ≤ rL * da) :
    ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0 := by
  have hb0 := S.kd.hb
  have hξ := S.kd.hξ
  have hp0 : 0 < p := by rw [hp]; exact div_pos S.kd.hkp (by linarith [S.kd.hbk])
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact S.waveRho_nonneg hπ
  have hRm0 : 0 ≤ Rm := hrL.trans hr1
  have hrU0 : 0 ≤ rU := hRm0.trans hr2
  have hH0 := S.harmR_nonneg
  have hhr0 : 0 ≤ hr := nonneg_of_mul_nonneg_left (hH0.trans hhr) hp0
  have hF0 := hrest.1
  have hwu0 : 0 ≤ wu := le_trans (by positivity) hwu
  have hcT : |cT| * p = Rm := by
    have : cT ≤ 0 := by
      by_contra hh
      push_neg at hh
      nlinarith [mul_pos hh hp0]
    rw [abs_of_nonpos this, hRm]
  have hcH : |cT| * harmR k kp β ≤ rU * hr := by
    have a1 : |cT| * harmR k kp β ≤ |cT| * (hr * p) := mul_le_mul_of_nonneg_left hhr (abs_nonneg _)
    have a2 : |cT| * (hr * p) = Rm * hr := by rw [← hcT]; ring
    have a3 : Rm * hr ≤ rU * hr := mul_le_mul_of_nonneg_right hr2 hhr0
    linarith
  have he35 : 0 ≤ exp (-(7 / 2)) := (exp_pos _).le
  have hδ0 : 0 ≤ δ := by
    have := mul_nonneg hF0 (show 0 ≤ 1 + exp (-(7 / 2)) by linarith)
    have := mul_nonneg hrU0 (mul_nonneg hhr0 hwu0)
    linarith
  -- the profile
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → ℝ, G = fun s => Rm * (1 - ρ * cos (χ - ξ₁ * (s + 1 / 2))) := ⟨_, rfl⟩
  have hGs : ∀ s, G s = Rm * (1 - ρ * cos (χ - ξ₁ * (s + 1 / 2))) := fun s => by rw [hGd]
  -- wave bonds with a weight
  have wb : ∀ s w, ηs + 1 ≤ s → s + 1 ≤ 0 → exp (3 * (s + 1)) + exp (3 * s) ≤ w →
      |U (s + 1) - U s - G s| ≤ F * (1 + exp (-(7 / 2))) + 2 * dc + rU * hr * w := by
    intro s w h1 h2 hw
    have key := S.wave_bond W hrest h1 h2
    rw [hGs, hRm, hp, hρ, hχ]
    refine key.trans ?_
    have a1 : |cT| * (harmR k kp β * (exp (3 * (s + 1)) + exp (3 * s)))
        ≤ |cT| * (harmR k kp β * w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hH0) (abs_nonneg _)
    have hw0 : 0 ≤ w := le_trans (by positivity) hw
    have a2 : |cT| * harmR k kp β * w ≤ rU * hr * w := mul_le_mul_of_nonneg_right hcH hw0
    linarith
  have wb1 : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → |U (s + 1) - U s - G s| ≤ δ := by
    intro s h1 h2
    refine (wb s wu h1 (by linarith) ?_).trans (by linarith)
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (show 3 * (s + 1) ≤ 3 * (ηs + 3) by linarith))
      (show 0 ≤ 1 + exp (-3) by positivity)) hwu)
    rw [show 3 * s = 3 * (s + 1) + -3 by ring, exp_add]
    ring
  have wb2 : ∀ s, ηs + 1 ≤ s → s + 1 ≤ 0 → |U (s + 1) - U s - G s| ≤ δ + 2 * (rU * hr) := by
    intro s h1 h2
    refine (wb s 2 h1 h2 ?_).trans ?_
    · have := exp_le_one_iff.mpr (show 3 * (s + 1) ≤ 0 by linarith)
      have := exp_le_one_iff.mpr (show 3 * s ≤ 0 by linarith)
      linarith
    · have := mul_nonneg hrU0 (mul_nonneg hhr0 hwu0)
      linarith
  -- monotone profile right of the window
  have ph : ∀ y : ℝ, χ - ξ₁ * (ηs + 1 + y + 1 / 2) = ψ - ξ₁ * (1 + y) := fun y => by rw [hψ]; ring
  have mono : ∀ y z : ℝ, 0 ≤ y → y ≤ z → z ≤ 1 →
      cos (ψ - ξ₁ * (1 + y)) ≤ cos (ψ - ξ₁ * (1 + z)) := by
    intro y z hy hyz hz
    refine cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left hz hξ.le]
    · nlinarith [mul_nonneg hξ.le hy]
    · nlinarith [mul_le_mul_of_nonneg_left hyz hξ.le]
  have hGmono : ∀ y z : ℝ, 0 ≤ y → y ≤ z → z ≤ 1 → G (ηs + 1 + z) ≤ G (ηs + 1 + y) := by
    intro y z hy hyz hz
    rw [hGs, hGs, ph, ph]
    exact mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left (mono y z hy hyz hz) hρ0]) hRm0
  have e0 : ηs + 1 = ηs + 1 + 0 := by ring
  have hG10 : G (ηs + 1) = Rm * (1 - ρ * cos (ψ - ξ₁)) := by
    rw [hGs, show χ - ξ₁ * (ηs + 1 + 1 / 2) = ψ - ξ₁ by rw [hψ]; ring]
  have hG1 : ∀ y, 0 ≤ y → y ≤ xs → G (ηs + 1 + y) ≤ G (ηs + 1) := by
    intro y hy hyx
    have := hGmono 0 y le_rfl hy (hyx.trans hxs1)
    rwa [← e0] at this
  have hG2 : ∀ y, xs ≤ y → y ≤ 1 → G (ηs + 1 + y) ≤ G (ηs + 1) - rL * c2n := by
    intro y hy hy1
    have a1 := hGmono xs y hxs0 hy hy1
    have a2 : G (ηs + 1) - G (ηs + 1 + xs)
        = Rm * (2 * ρ * sin (ξ₁ * xs / 2) * sin (ψ - ξ₁ - ξ₁ * xs / 2)) := by
      rw [hG10, hGs, ph]
      have cs := cos_sub_cos (ψ - ξ₁ * (1 + xs)) (ψ - ξ₁)
      rw [show (ψ - ξ₁ * (1 + xs) + (ψ - ξ₁)) / 2 = ψ - ξ₁ - ξ₁ * xs / 2 by ring,
        show (ψ - ξ₁ * (1 + xs) - (ψ - ξ₁)) / 2 = -(ξ₁ * xs / 2) by ring, sin_neg] at cs
      linear_combination Rm * ρ * cs
    have a3 : rL * c2n ≤ Rm * (2 * ρ * sin (ξ₁ * xs / 2) * sin (ψ - ξ₁ - ξ₁ * xs / 2)) :=
      mul_le_mul hr1 hc2n hc2n0 hRm0
    linarith
  have hG1U : G (ηs + 1) ≤ rU * e1U := by
    rw [hG10]
    have a1 := mul_le_mul_of_nonneg_left he1 hRm0
    have a2 := mul_le_mul_of_nonneg_right hr2 he1U
    linarith
  have hR' : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → k * (G s + δ - d) + k₁ * g ≤ R := by
    intro s h1 h2
    have a1 := hGmono 0 (s - ηs - 1) le_rfl (by linarith) (by linarith)
    rw [← e0, show ηs + 1 + (s - ηs - 1) = s by ring] at a1
    have a2 : k * (G s + δ - d) ≤ k * (rU * e1U + δ - d) :=
      mul_le_mul_of_nonneg_left (by linarith) hk.le
    linarith
  have hWW : ∀ t, ηs + 1 ≤ t → t ≤ ηs + 2 → U (t + 1 + 1) - U (t + 1) ≤ U (t + 1) - U t := by
    intro t ht1 ht2
    have A := abs_le.mp (wb1 t ht1 ht2)
    rcases le_total (t + 1) (-1) with c | c
    · have Bd := abs_le.mp (wb2 (t + 1) (by linarith) (by linarith))
      have m1 := mul_le_mul_of_nonneg_left c hξ.le
      have m2 := mul_le_mul_of_nonneg_left (show ηs + 2 ≤ t + 1 by linarith only [ht1]) hξ.le
      have hθ := hdw (χ - ξ₁ * (t + 1)) (by linarith only [m1]) (by rw [hψ]; linarith only [m2])
      have cs := cos_sub_cos (χ - ξ₁ * (t + 1 + 1 / 2)) (χ - ξ₁ * (t + 1 / 2))
      rw [show (χ - ξ₁ * (t + 1 + 1 / 2) + (χ - ξ₁ * (t + 1 / 2))) / 2 = χ - ξ₁ * (t + 1) by ring,
        show (χ - ξ₁ * (t + 1 + 1 / 2) - (χ - ξ₁ * (t + 1 / 2))) / 2 = -(ξ₁ / 2) by ring,
        sin_neg] at cs
      have a2 : G t - G (t + 1) = Rm * (2 * ρ * sin (ξ₁ / 2) * sin (χ - ξ₁ * (t + 1))) := by
        rw [hGs, hGs]
        linear_combination Rm * ρ * cs
      have a3 : rL * dw ≤ Rm * (2 * ρ * sin (ξ₁ / 2) * sin (χ - ξ₁ * (t + 1))) :=
        mul_le_mul hr1 hθ hdw0 hRm0
      linarith only [A.1, Bd.2, a2, a3, hcw]
    · have ha := hah (t + 1) c (by linarith)
      rw [show t + 1 - 1 + 1 / 2 = t + 1 / 2 by ring] at ha
      obtain ⟨-, hr2'⟩ := hrest
      have b0 := (hr2' (t + 1) (by linarith)).trans (restW_le (y := 0) hF0 (by linarith))
      have b1 := (hr2' (t + 1 + 1) (by linarith)).trans (restW_le (y := 1) hF0 (by linarith))
      beta_reduce at b0 b1
      rw [mul_zero, exp_zero, mul_one] at b0
      rw [mul_one] at b1
      rw [abs_le] at b0 b1
      have hcT0 : 0 ≤ -cT := by
        by_contra hh
        push_neg at hh
        nlinarith [mul_pos_of_neg_of_neg hh (neg_neg_of_pos hp0)]
      have a1 := mul_le_mul_of_nonneg_left ha hcT0
      have a2 : -cT * (p * (1 - ρ * cos (χ - ξ₁ * (t + 1 / 2)))) = G t := by rw [hGs, hRm]; ring
      have a3 : rL * da ≤ Rm * da := mul_le_mul_of_nonneg_right hr1 hda0
      have a4 : -cT * (da * p) = Rm * da := by rw [hRm]; ring
      have hrw := mul_nonneg hrU0 (mul_nonneg hhr0 hwu0)
      have a5 : -cT * (-((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (t + 1 + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (t + 1)).re) + da * p)
          = cT * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (t + 1 + 1)).re
            - cT * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (t + 1)).re + -cT * (da * p) := by ring
      linarith only [A.1, b0.1, b1.2, a1, a2, a3, a4, a5, hca, hδ, hrw]
  have hm' : G (ηs + 1) ≤ d - m := hG1U.trans hm
  exact h.slope_of_cells hηs hb0 hk hk₁ hν hνπ hνb hc hφ wb1 hWW (fun s hs => hg s hs) hR' hR0
    hm' hm0 hδ0 hxs0 hxs1 hσ hσ1 hG1 hG2 hc1 hc2

set_option maxHeartbeats 800000 in
/-- **A bond whose right end is ahead of the tip against the wave form of the bond one spacing
behind**, on a cell `-uh ≤ s ≤ -ul` (numbers as in `SupKData.harm_bond_ahead`). -/
theorem SupKData.ahead_cell (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ π)
    {s ul uh xl xu χl χu ρl ρu βl βu cm cM sm sM dm dM el e0 pu hl tu hr gl gu Aq Bq cU pm da : ℝ}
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
    (hgl : gl ≤ ul - ρu * (cM * sM / dm)) (hgu : uh - ρl * (cm * sm / dM) ≤ gu)
    (hA0 : 0 ≤ Aq) (hAq : Aq + (χu + xu * (uh + 1 / 2)) ≤ 3141592 / 1000000)
    (hBq : 3141593 / 1000000 ≤ Bq + (χl + xl * (ul + 1 / 2))) (hB3 : Bq ≤ 314 / 100)
    (hsA : 0 ≤ sinL (Aq / 2)) (hcU : -1 + 2 * sinU (Bq / 2) ^ 2 ≤ cU)
    (hpm1 : ρl * cU ≤ pm) (hpm2 : ρu * cU ≤ pm)
    (hda : tu - hl + gu + 2 * hr + da ≤ 1 - pm) :
    -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
        + da * (kp / (k - b))
      ≤ kp / (k - b) * (1 - waveRho k b kp ξ₁ ζ₁ β
          * cos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s - 1 + 1 / 2))) := by
  have hp : 0 < kp / (k - b) := div_pos S.kd.hkp (by linarith [S.kd.hbk])
  have hξ := S.kd.hξ
  have hρ0 := S.waveRho_nonneg hπ
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  obtain ⟨-, a2⟩ := S.harm_bond_ahead W hπ hs1 hs2 hul huh hx1 hx2 hxl hxu hχ1 hχ2 hχl hρ1 hρ2 hρl
    hβ1 hβ2 hβl hB hcm hcm0 hcM hsm hsm0 hsM hdm hdm0 hdM hel hel0 he0 he00 hpu hbr hhl hhl0 htu hhr
    hgl hgu
  have m1 : xl * (ul + 1 / 2) ≤ ξ₁ * (-s + 1 / 2) :=
    mul_le_mul hx1 (by linarith) (by linarith) hξ.le
  have m2 : ξ₁ * (-s + 1 / 2) ≤ xu * (uh + 1 / 2) :=
    mul_le_mul hx2 (by linarith) (by linarith) (by linarith)
  obtain ⟨-, cu⟩ := cos_pi_sub_wide (θ := waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s - 1 + 1 / 2)) (A := Aq)
    (B := Bq) hA0 (by linarith) (by linarith) hB3 hsA
  have cu' := cu.trans hcU
  have m3 := mul_le_mul_of_nonneg_left cu' hρ0
  have m4 : waveRho k b kp ξ₁ ζ₁ β * cU ≤ pm := by
    rcases le_total 0 cU with c | c
    · exact (mul_le_mul_of_nonneg_right hρ2 c).trans hpm2
    · exact (mul_le_mul_of_nonpos_right hρ1 c).trans hpm1
  have m5 := mul_le_mul_of_nonneg_left (show tu - hl + gu + 2 * hr + da
    ≤ 1 - waveRho k b kp ξ₁ ζ₁ β * cos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s - 1 + 1 / 2)) by linarith)
    hp.le
  linarith

end LatticeFracture

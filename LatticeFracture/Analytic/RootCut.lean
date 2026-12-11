/-
# The slope condition at a root from the free-body cut

`SupKData.root_cut`: at a root (crossing strain `d`) whose bonds right of the window may reach
ahead of the tip, the slope condition on the spacing right of the window follows from the cut
reduced to its two ends (`SupKData.cut_ends`), with all inputs as explicit numbers:
the range of the tip multiple, the strain of the first bond right of the window, the bound of the
bonds right of the window, the two bounds of the profile ahead of the tip against its continued
wave form, and two trigonometric numbers.  The window bound used by the cut is the smaller of
`d` and the strain of the first bond right of the window (`AffSol.window_strain_ge` without
forcing correction, since the bonds right of the window are below `d`).
-/
import LatticeFracture.Analytic.CutEnds
import LatticeFracture.Fracture.WindowDirichlet
import LatticeFracture.Analytic.HarmWindow

namespace LatticeFracture

open Real

variable {k k₁ b kp ξ₁ ζ₁ β ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

set_option maxHeartbeats 6400000 in
/-- **Slope condition at a root by the free-body cut.** -/
theorem SupKData.root_cut (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ π)
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -(23 / 10)) (hk : 0 < k) (hk₁ : 0 ≤ k₁)
    (hd : 0 < d)
    {ν : ℝ} (hν : 0 < ν) (hνπ : ν ≤ π / 2) (hνb : ν ^ 2 * b = 2 * k)
    (hφ : U (ηs + 1) - U ηs = d)
    {cT F dc g Rm ψ εL εU tu hr rL rU rr e1U emx Fn dn gn qk κn ρl ρu xu dm sθ cn s2 m2 m3 m4 x0 x1 : ℝ}
    (hrest : restP U (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) cT ηs F dc)
    (hdc : 0 ≤ dc) (hg : wkU U ηs d g)
    (hRm : Rm = -cT * (kp / (k - b))) (hr1 : rL * d ≤ Rm) (hr2 : Rm ≤ rU * d) (hrL : 0 ≤ rL)
    (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    (hph1 : π / 6 ≤ ψ - 2 * ξ₁) (hph2 : ψ - ξ₁ ≤ 5 * π / 6)
    (hP1 : ∀ x, 0 ≤ x → x ≤ 17 / 10 → -εL * (kp / (k - b))
      ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re - cutWv k b kp ξ₁ ζ₁ β σ x)
    (hP2 : ∀ x, 0 ≤ x → x ≤ 7 / 10 →
      (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re - cutWv k b kp ξ₁ ζ₁ β σ x ≤ εU * (kp / (k - b)))
    (htu : (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re ≤ tu * (kp / (k - b))) (htu0 : 0 ≤ tu)
    (hhr : harmR k kp β ≤ hr * (kp / (k - b))) (hεL : 0 ≤ εL) (hεU : 0 ≤ εU)
    (hqk : kp / k ≤ qk)
    (hκ : εL ≤ 2 * εU + kp / k * tu) (hκn : 2 * εU + qk * tu - εL ≤ κn)
    (hrr : harmR k kp β * (exp (3 * (ηs + 2)) + exp (3 * (ηs + 1))) ≤ rr * (kp / (k - b)))
    (he1U : 1 - waveRho k b kp ξ₁ ζ₁ β * cos (ψ - ξ₁) - rr ≤ e1U) (he1U0 : 0 ≤ e1U)
    (hemx : ∀ t, ηs + 1 ≤ t → t ≤ ηs + 2 →
      -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (t + 1)).re
        - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) ≤ emx * (kp / (k - b))) (hemx0 : 0 ≤ emx)
    (hF : F ≤ Fn * d) (hdn : dc ≤ dn * d) (hgn : g ≤ gn * d)
    (hRn : k * (rU * emx + 2 * (Fn + dn) - 1) + k₁ * gn ≤ 0)
    (hwd : rU * e1U ≤ 1)
    (hρl : ρl ≤ waveRho k b kp ξ₁ ζ₁ β) (hρl0 : 0 ≤ ρl)
    (hρu : waveRho k b kp ξ₁ ζ₁ β ≤ ρu) (hxu : ξ₁ ≤ xu)
    (hdm : dm ≤ sin (ξ₁ / 2)) (hdm0 : 0 ≤ dm)
    (hθ : ψ - 3 / 2 * ξ₁ ≤ π / 2 + cn) (hcn0 : 0 ≤ cn) (hsθ : sθ ≤ sin (ψ - 3 / 2 * ξ₁)) (hsθ0 : 0 ≤ sθ)
    (hs2 : s2 ≤ sin (ψ - 2 * ξ₁)) (hs20 : 0 ≤ s2)
    (hm2 : ηs + 2 ≤ m2) (hm20 : 0 ≤ m2) (hm3 : ηs + 3 ≤ m3) (hm30 : 0 ≤ m3)
    (hm4 : ηs + 4 ≤ m4) (hm40 : 0 ≤ m4)
    (hX0 : -(ρl * sθ * dm) + ρu * cn * (xu ^ 2 / 8) + rr + (εL * m3 + κn * m2 + 8 * hr) ≤ -x0) (hx0 : 0 ≤ x0)
    (hC0 : (17 / 16 * Fn + 2 * dn) + (7 / 8 * Fn + 4 * dn) + qk * (2 / 7 * Fn + dn) ≤ rL * x0)
    (hX1 : -(ρl / xu * (4 * dm ^ 2 * s2)) + (εL * m4 + κn * m3 + 8 * hr) ≤ -x1) (hx1 : 0 ≤ x1)
    (hC1 : (7 / 8 * Fn + 4 * dn) + qk * (2 / 7 * Fn + dn) ≤ rL * x1) :
    ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0 := by
  have hb0 := S.kd.hb
  have hξ := S.kd.hξ
  have hp : 0 < kp / (k - b) := div_pos S.kd.hkp (by linarith [S.kd.hbk])
  have hkpk : 0 ≤ kp / k := (div_pos S.kd.hkp hk).le
  obtain ⟨hF0, hre⟩ := hrest
  have hRm0 : 0 ≤ Rm := (mul_nonneg hrL hd.le).trans hr1
  obtain ⟨p, hpd⟩ : ∃ p : ℝ, p = kp / (k - b) := ⟨_, rfl⟩
  rw [← hpd] at hp hRm hemx
  have hcT : 0 ≤ -cT := by
    have : 0 ≤ -cT * p := by rw [← hRm]; exact hRm0
    exact nonneg_of_mul_nonneg_left this hp
  have hFn0 : 0 ≤ Fn * d := hF0.trans hF
  have hdn0 : 0 ≤ dn * d := hdc.trans hdn
  -- the rest at the points right of the window
  have hrw : ∀ t, ηs + 1 ≤ t → restW ηs F dc t ≤ F + dc := by
    intro t ht
    unfold restW
    have : exp (-(7 / 2) * (t - ηs - 1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this hF0]
  have hrw2 : restW ηs F dc (ηs + 2) ≤ F / 16 + dc := by
    unfold restW
    have e : -(7 / 2 : ℝ) * (ηs + 2 - ηs - 1) = -(7 / 2) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left exp_neg_seven_half_le16 hF0
    linarith
  -- bonds right of the window are below `d` with room for the wake
  have hR : ∀ t, ηs + 1 ≤ t → t ≤ ηs + 2 → k * (U (t + 1) - U t - d) + k₁ * g ≤ 0 := by
    intro t h1 h2
    have r1 := abs_le.mp (hre t h1)
    have r2 := abs_le.mp (hre (t + 1) (by linarith))
    have w1 := hrw t h1
    have w2 := hrw (t + 1) (by linarith)
    have s1 := mul_le_mul_of_nonneg_left (hemx t h1 h2) hcT
    have s2 : -cT * (emx * p) = Rm * emx := by rw [hRm]; ring
    have s3 : Rm * emx ≤ rU * d * emx := mul_le_mul_of_nonneg_right hr2 hemx0
    have hbond : U (t + 1) - U t - d ≤ (rU * emx + 2 * (Fn + dn) - 1) * d := by
      beta_reduce at r1 r2
      linarith
    have g1 := mul_le_mul_of_nonneg_left hbond hk.le
    have g2 := mul_le_mul_of_nonneg_left hgn hk₁
    have g3 := mul_le_mul_of_nonneg_right hRn hd.le
    linarith
  -- the first bond right of the window
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = waveRho k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact S.waveRho_nonneg hπ
  obtain ⟨e1, he1d⟩ : ∃ e1 : ℝ, e1 = -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (ηs + 2)).re
      - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (ηs + 1)).re) / p := ⟨_, rfl⟩
  have he1p : e1 * p = -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (ηs + 2)).re
      - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (ηs + 1)).re) := by
    rw [he1d]; field_simp
  have hE1 := (abs_le.mp (S.harm_e1 W (ηs := ηs) (ψ := ψ) (rr := rr) (e1 := e1) (by linarith) hψ
    hrr (by rw [← hpd]; exact he1p))).1
  rw [← hρ] at hE1 he1U hρl hρu
  -- the window bound
  obtain ⟨wL, hwL⟩ : ∃ wL : ℝ, wL = Rm * (1 - ρ * cos (ψ - ξ₁) - rr) - (17 / 16 * F + 2 * dc) :=
    ⟨_, rfl⟩
  have hw1 : wL ≤ d := by
    rw [hwL]
    have a1' := mul_le_mul_of_nonneg_left he1U hRm0
    have a2' := mul_le_mul_of_nonneg_right hr2 he1U0
    have a3' := mul_le_mul_of_nonneg_right hwd hd.le
    linarith
  have hw2 : wL ≤ U (ηs + 2) - U (ηs + 1) := by
    rw [hwL]
    have r1 := abs_le.mp (hre (ηs + 1) le_rfl)
    have r2 := abs_le.mp (hre (ηs + 2) (by linarith))
    have w1 := hrw (ηs + 1) le_rfl
    have s1 : Rm * (1 - ρ * cos (ψ - ξ₁) - rr) ≤ Rm * e1 := mul_le_mul_of_nonneg_left (by linarith) hRm0
    have s2' : Rm * e1 = -cT * (e1 * p) := by rw [hRm]; ring
    rw [he1p] at s2'
    beta_reduce at r1 r2
    linarith
  have hc : 2 * sin (ν / 2) ≤ (1 + 1) * sin ν := by
    have e : sin ν = 2 * sin (ν / 2) * cos (ν / 2) := by
      rw [← sin_two_mul]; congr 1; ring
    have c1 : (1 / 2 : ℝ) ≤ cos (ν / 2) := by
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
    have s0 : 0 ≤ sin (ν / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left c1 s0]
  have hw : ∀ t, ηs ≤ t → t ≤ ηs + 1 → wL ≤ U (t + 1) - U t := by
    intro t h1 h2
    have e2 : ηs + 1 + 1 = ηs + 2 := by ring
    have hhi : ∀ y, ηs < y → y < ηs + 1 →
        k * (U (y + 2) - U (y + 1) - d) + k₁ * (U y - U (y - 1) - d) ≤ 2 * k * 0 := by
      intro y hy1 hy2
      have a := hR (y + 1) (by linarith) (by linarith)
      have c := hg (y - 1) (by linarith)
      rw [show y - 1 + 1 = y by ring] at c
      rw [show y + 1 + 1 = y + 2 by ring] at a
      have := mul_le_mul_of_nonneg_left c hk₁
      linarith
    have m1 : wL - d ≤ U (ηs + 1) - U ηs - d := by linarith
    have m2' : wL - d ≤ U (ηs + 2) - U (ηs + 1) - d := by linarith
    have m3' : wL - d - 0 ≤ (U (ηs + 1) - U ηs - d - 0) + 1 * (U (ηs + 2) - U (ηs + 1) - d - 0) := by
      linarith
    have m4' : wL - d - 0 ≤ 1 * (U (ηs + 1) - U ηs - d - 0) + (U (ηs + 2) - U (ηs + 1) - d - 0) := by
      linarith
    have key := h.window_strain_ge (by linarith) hb0 hk hν hνπ hνb hc (ρ := 0) (m := wL - d)
      h1 h2 hhi m1 m2' m3' m4'
    linarith
  -- the two ends
  have hκ0 : 0 ≤ 2 * εU + kp / k * tu - εL := by linarith
  have hκle : 2 * εU + kp / k * tu - εL ≤ κn := by
    have := mul_le_mul_of_nonneg_right hqk htu0
    linarith
  have hκn0 : 0 ≤ κn := hκ0.trans hκle
  have mx2 : max (ηs + 2) 0 ≤ m2 := max_le hm2 hm20
  have mx3 : max (ηs + 3) 0 ≤ m3 := max_le hm3 hm30
  have mx4 : max (ηs + 4) 0 ≤ m4 := max_le hm4 hm40
  have n2 : 0 ≤ max (ηs + 2) 0 := le_max_right _ _
  have n3 : 0 ≤ max (ηs + 3) 0 := le_max_right _ _
  have n4 : 0 ≤ max (ηs + 4) 0 := le_max_right _ _
  have q3 : εL * max (ηs + 3) 0 ≤ εL * m3 := mul_le_mul_of_nonneg_left mx3 hεL
  have q4 : εL * max (ηs + 4) 0 ≤ εL * m4 := mul_le_mul_of_nonneg_left mx4 hεL
  have q2 : (2 * εU + kp / k * tu - εL) * max (ηs + 2) 0 ≤ κn * m2 := mul_le_mul hκle mx2 n2 hκn0
  have q3' : (2 * εU + kp / k * tu - εL) * max (ηs + 3) 0 ≤ κn * m3 :=
    mul_le_mul hκle mx3 n3 hκn0
  have hkF : kp / k * (2 / 7 * F + dc) ≤ qk * (2 / 7 * Fn + dn) * d := by
    have a : 2 / 7 * F + dc ≤ (2 / 7 * Fn + dn) * d := by linarith
    have c := mul_le_mul hqk a (by linarith) (hkpk.trans hqk)
    linarith
  rw [← hpd] at htu hhr hP1 hP2
  refine S.cut_ends W hπ h (by linarith) (cT := cT) (F := F) (dc := dc) (wL := wL) (Rm := Rm)
    (εL := εL) (εU := εU) (tu := tu) (hr := hr) ⟨hF0, hre⟩ hdc hw (by rw [hRm, hpd]) hRm0 hψ
    hph1 hph2 (by rw [← hpd]; exact hP1) (by rw [← hpd]; exact hP2) (by rw [← hpd]; exact htu)
    (by rw [← hpd]; exact hhr) hεL hεU hκ ?_ ?_
  · -- the end next to the window
    rw [← hρ, hwL]
    obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = ψ - 3 / 2 * ξ₁ := ⟨_, rfl⟩
    rw [← hθd] at hθ hsθ
    have hx2 : 0 < ξ₁ / 2 := by linarith
    have hx2' : ξ₁ / 2 < π / 2 := by linarith [pi_pos]
    have hcθ : -cn ≤ cos θ := by
      rcases le_total θ (π / 2) with c | c
      · exact le_trans (by linarith)
          (cos_nonneg_of_neg_pi_div_two_le_of_le (by rw [hθd]; linarith [pi_pos]) c)
      · have e : cos θ = -sin (θ - π / 2) := by
          rw [sin_sub, sin_pi_div_two, cos_pi_div_two]; ring
        have := sin_le (show 0 ≤ θ - π / 2 by linarith)
        rw [e]; linarith
    have hsh : 0 ≤ sin (ξ₁ / 2) := hdm0.trans hdm
    have hch : 0 < cos (ξ₁ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, hx2'⟩
    have htan : ξ₁ / 2 * cos (ξ₁ / 2) ≤ sin (ξ₁ / 2) := by
      have := (lt_tan hx2 hx2').le
      rw [tan_eq_sin_div_cos, le_div_iff₀ hch] at this
      exact this
    have i1 : sin (ψ - ξ₁) - sin (ψ - 2 * ξ₁) = 2 * sin (ξ₁ / 2) * cos θ := by
      rw [sin_sub_sin, show (ψ - ξ₁ - (ψ - 2 * ξ₁)) / 2 = ξ₁ / 2 by ring,
        show (ψ - ξ₁ + (ψ - 2 * ξ₁)) / 2 = θ by rw [hθd]; ring]
    have i2 : cos (ψ - ξ₁) = cos θ * cos (ξ₁ / 2) - sin θ * sin (ξ₁ / 2) := by
      rw [show ψ - ξ₁ = θ + ξ₁ / 2 by rw [hθd]; ring, cos_add]
    have i3 : ρ / ξ₁ * (sin (ψ - ξ₁) - sin (ψ - 2 * ξ₁)) - ρ * cos (ψ - ξ₁)
        = ρ * (cos θ * ((sin (ξ₁ / 2) - ξ₁ / 2 * cos (ξ₁ / 2)) / (ξ₁ / 2))
          + sin θ * sin (ξ₁ / 2)) := by
      rw [i1, i2]
      have hne : ξ₁ ≠ 0 := hξ.ne'
      field_simp
      ring
    obtain ⟨Kp, hKp⟩ : ∃ Kp : ℝ, Kp = (sin (ξ₁ / 2) - ξ₁ / 2 * cos (ξ₁ / 2)) / (ξ₁ / 2) := ⟨_, rfl⟩
    rw [← hKp] at i3
    have hKp0 : 0 ≤ Kp := by rw [hKp]; exact div_nonneg (by linarith) hx2.le
    have hKp1 : Kp ≤ xu ^ 2 / 8 := by
      have a1' := sin_le hx2.le
      have a2' := one_sub_sq_div_two_le_cos (x := ξ₁ / 2)
      have a3' : Kp ≤ (ξ₁ / 2) ^ 2 / 2 := by
        rw [hKp, div_le_iff₀ hx2]
        nlinarith [mul_le_mul_of_nonneg_left a2' hx2.le]
      have a4' : ξ₁ ^ 2 ≤ xu ^ 2 := pow_le_pow_left₀ hξ.le hxu 2
      linarith
    have hρu0 : 0 ≤ ρu := hρ0.trans hρu
    have i4 : -(ρu * cn * (xu ^ 2 / 8)) ≤ ρ * (cos θ * Kp) := by
      have a1' : -cn * Kp ≤ cos θ * Kp := mul_le_mul_of_nonneg_right hcθ hKp0
      have a2' : cn * Kp ≤ cn * (xu ^ 2 / 8) := mul_le_mul_of_nonneg_left hKp1 hcn0
      have a3' : ρ * (-cn * Kp) ≤ ρ * (cos θ * Kp) := mul_le_mul_of_nonneg_left a1' hρ0
      have a4' : ρ * (cn * Kp) ≤ ρu * (cn * (xu ^ 2 / 8)) :=
        mul_le_mul hρu a2' (mul_nonneg hcn0 hKp0) hρu0
      linarith
    have i5 : sθ * dm ≤ sin θ * sin (ξ₁ / 2) := mul_le_mul hsθ hdm hdm0 (hsθ0.trans hsθ)
    have i6 : ρl * (sθ * dm) - ρu * cn * (xu ^ 2 / 8) ≤ ρ * (cos θ * Kp + sin θ * sin (ξ₁ / 2)) := by
      have a1' : ρl * (sθ * dm) ≤ ρ * (sin θ * sin (ξ₁ / 2)) :=
        mul_le_mul hρl i5 (mul_nonneg hsθ0 hdm0) hρ0
      linarith
    have b0 := mul_le_mul_of_nonneg_left (i6.trans_eq i3.symm) hRm0
    have b1 : Rm * (εL * max (ηs + 3) 0 + (2 * εU + kp / k * tu - εL) * max (ηs + 2) 0 + 8 * hr)
        ≤ Rm * (εL * m3 + κn * m2 + 8 * hr) := mul_le_mul_of_nonneg_left (by linarith) hRm0
    have b2 := mul_le_mul_of_nonneg_left hX0 hRm0
    have b3 : rL * d * x0 ≤ Rm * x0 := mul_le_mul_of_nonneg_right hr1 hx0
    have b4 := mul_le_mul_of_nonneg_right hC0 hd.le
    have e : Rm * (ρ / ξ₁) * (sin (ψ - ξ₁) - sin (ψ - 2 * ξ₁))
        = Rm * (ρ / ξ₁ * (sin (ψ - ξ₁) - sin (ψ - 2 * ξ₁))) := by ring
    rw [e]
    linarith
  · rw [← hρ]
    have hsh : 0 ≤ sin (ξ₁ / 2) := hdm0.trans hdm
    have hs2' : 0 ≤ sin (ψ - 2 * ξ₁) := hs20.trans hs2
    have j1 : 2 * sin (ψ - 2 * ξ₁) - sin (ψ - 3 * ξ₁) - sin (ψ - ξ₁)
        = 4 * sin (ξ₁ / 2) ^ 2 * sin (ψ - 2 * ξ₁) := by
      have gen : ∀ a x : ℝ, 2 * sin a - sin (a - x) - sin (a + x) = 4 * sin (x / 2) ^ 2 * sin a := by
        intro a x
        have c2 := cos_two_mul (x / 2)
        have h2 := sin_sq_add_cos_sq (x / 2)
        rw [show 2 * (x / 2) = x by ring] at c2
        rw [sin_sub, sin_add]
        have e3' : cos x = 1 - 2 * sin (x / 2) ^ 2 := by linarith
        rw [e3']; ring
      have := gen (ψ - 2 * ξ₁) ξ₁
      rw [show ψ - 2 * ξ₁ - ξ₁ = ψ - 3 * ξ₁ by ring, show ψ - 2 * ξ₁ + ξ₁ = ψ - ξ₁ by ring] at this
      exact this
    have j2 : dm ^ 2 ≤ sin (ξ₁ / 2) ^ 2 := pow_le_pow_left₀ hdm0 hdm 2
    have j3 : 4 * dm ^ 2 * s2 ≤ 4 * sin (ξ₁ / 2) ^ 2 * sin (ψ - 2 * ξ₁) :=
      mul_le_mul (by linarith) hs2 hs20 (by positivity)
    have j4 : ρl / xu ≤ ρ / ξ₁ := div_le_div₀ hρ0 hρl hξ hxu
    have j5 : ρl / xu * (4 * dm ^ 2 * s2) ≤ ρ / ξ₁ * (4 * sin (ξ₁ / 2) ^ 2 * sin (ψ - 2 * ξ₁)) :=
      mul_le_mul j4 j3 (by positivity) (div_nonneg hρ0 hξ.le)
    rw [← j1] at j5
    have b0 := mul_le_mul_of_nonneg_left j5 hRm0
    have b1 : Rm * (εL * max (ηs + 4) 0 + (2 * εU + kp / k * tu - εL) * max (ηs + 3) 0 + 8 * hr)
        ≤ Rm * (εL * m4 + κn * m3 + 8 * hr) := mul_le_mul_of_nonneg_left (by linarith) hRm0
    have b2 := mul_le_mul_of_nonneg_left hX1 hRm0
    have b3 : rL * d * x1 ≤ Rm * x1 := mul_le_mul_of_nonneg_right hr1 hx1
    have b4 := mul_le_mul_of_nonneg_right hC1 hd.le
    have e : Rm * (ρ / ξ₁) * (2 * sin (ψ - 2 * ξ₁) - sin (ψ - 3 * ξ₁) - sin (ψ - ξ₁))
        = Rm * (ρ / ξ₁ * (2 * sin (ψ - 2 * ξ₁) - sin (ψ - 3 * ξ₁) - sin (ψ - ξ₁))) := by ring
    rw [e]
    linarith

end LatticeFracture

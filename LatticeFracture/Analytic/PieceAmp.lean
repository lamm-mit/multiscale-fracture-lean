/-
# Wave amplitude, tip value and the half-angle constant for a speed piece with rational ends

General forms of the enclosures of `Analytic/Rho975` and of the half-angle constant of
`Analytic/Freq975`: the numbers of a piece enter only through rational side conditions.
-/
import LatticeFracture.Analytic.PieceGen
import LatticeFracture.Analytic.Rho975

namespace LatticeFracture

open Set Real

variable {k b kp ξ₁ ζ₁ β bl bu : ℝ}

/-- The constant of the window comparison: `2 sin(ν/2) ≤ (1 + cc) sin ν`. -/
theorem half_angle_cc {ν B cc : ℝ} (hν : 0 < ν) (hB : ν ≤ 2 * B) (hB1 : B ≤ 157 / 100)
    (hcc : 1 ≤ (1 + cc) * cosL B) (hcc0 : 0 ≤ 1 + cc) :
    2 * sin (ν / 2) ≤ (1 + cc) * sin ν := by
  obtain ⟨u1, -, -, -⟩ := trig_between (x := ν / 2) (lo := 0) (hi := B) le_rfl
    (by linarith) (by linarith) hB1
  have hB0 : 0 ≤ B := by linarith
  have c3 := cosL_le_cos hB0
  have hs0 : 0 ≤ sin (ν / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  have hdouble : sin ν = 2 * sin (ν / 2) * cos (ν / 2) := by
    have := sin_two_mul (ν / 2)
    rwa [show 2 * (ν / 2) = ν by ring] at this
  rw [hdouble]
  have hc : 1 ≤ (1 + cc) * cos (ν / 2) :=
    hcc.trans (mul_le_mul_of_nonneg_left (c3.trans u1) hcc0)
  nlinarith

/-- Enclosure of the quotient `N/D` of the amplitude formula on a range of `y = x²`. -/
theorem wave_quot_encl {x yl yu qL qU : ℝ} (hx : 0 ≤ x) (h1 : yl ≤ x ^ 2) (h2 : x ^ 2 ≤ yu)
    (hyl : 0 < yl) (hyu : yu ≤ 1) (hqL : 0 ≤ qL) (hqU : 0 ≤ qU)
    (hq1 : ∀ y : ℝ, yl ≤ y → y ≤ yu →
      qL * (1 / 12 - y / 180 + y ^ 2 / 5040) ≤ 1 / 12 - y / 360)
    (hq2 : ∀ y : ℝ, yl ≤ y → y ≤ yu →
      1 / 12 - y / 360 + y ^ 2 / 20160
        ≤ qU * (1 / 12 - y / 180 + y ^ 2 / 6720 - y ^ 3 / 362880)) :
    0 < 2 * (1 - cos x) - x * sin x ∧
    qL * (2 * (1 - cos x) - x * sin x) ≤ x ^ 2 - 2 * (1 - cos x) ∧
    x ^ 2 - 2 * (1 - cos x) ≤ qU * (2 * (1 - cos x) - x * sin x) := by
  have c1 := cos_le_octic hx
  have c2 := cos_ge_sextic hx
  have s1 := mul_le_mul_of_nonneg_left (sin_le_nonic hx) hx
  have s2 := mul_le_mul_of_nonneg_left (sin_ge_septic hx) hx
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ 2 := ⟨_, rfl⟩
  have hy1 : yl ≤ y := by rw [hy]; exact h1
  have hy2 : y ≤ yu := by rw [hy]; exact h2
  have hyp0 : 0 < y := by linarith
  have hy1' : y ≤ 1 := by linarith
  have dL : y ^ 2 * (1 / 12 - y / 180 + y ^ 2 / 6720 - y ^ 3 / 362880)
      ≤ 2 * (1 - cos x) - x * sin x := by
    rw [hy]; nlinarith
  have dU : 2 * (1 - cos x) - x * sin x ≤ y ^ 2 * (1 / 12 - y / 180 + y ^ 2 / 5040) := by
    rw [hy]; nlinarith
  have nU : x ^ 2 - 2 * (1 - cos x) ≤ y ^ 2 * (1 / 12 - y / 360 + y ^ 2 / 20160) := by
    rw [hy]; nlinarith
  have nL : y ^ 2 * (1 / 12 - y / 360) ≤ x ^ 2 - 2 * (1 - cos x) := by
    rw [hy]; nlinarith
  have hyp : 0 < y ^ 2 := by positivity
  have q1 := hq1 y hy1 hy2
  have q2 := hq2 y hy1 hy2
  refine ⟨?_, ?_, ?_⟩
  · refine lt_of_lt_of_le (mul_pos hyp ?_) dL
    have h3 : y ^ 3 ≤ 1 := pow_le_one₀ hyp0.le hy1'
    nlinarith [sq_nonneg y]
  · refine le_trans (mul_le_mul_of_nonneg_left dU hqL) (le_trans ?_ nL)
    calc qL * (y ^ 2 * (1 / 12 - y / 180 + y ^ 2 / 5040))
        = y ^ 2 * (qL * (1 / 12 - y / 180 + y ^ 2 / 5040)) := by ring
      _ ≤ y ^ 2 * (1 / 12 - y / 360) := mul_le_mul_of_nonneg_left q1 hyp.le
  · refine le_trans nU (le_trans ?_ (mul_le_mul_of_nonneg_left dL hqU))
    calc y ^ 2 * (1 / 12 - y / 360 + y ^ 2 / 20160)
        ≤ y ^ 2 * (qU * (1 / 12 - y / 180 + y ^ 2 / 6720 - y ^ 3 / 362880)) :=
          mul_le_mul_of_nonneg_left q2 hyp.le
      _ = _ := by ring

/-- **The relative wave amplitude on a piece.** -/
theorem PieceB.rho_encl (P : PieceB k b kp ξ₁ ζ₁ β bl bu) {xl xu zl zu qL qU rL rU ρl ρu : ℝ}
    (x1 : xl ≤ ξ₁) (x2 : ξ₁ ≤ xu) (z1 : zl ≤ ζ₁) (z2 : ζ₁ ≤ zu)
    (hxl : 0 < xl) (hxu : xu ≤ 1) (hzl : 0 < zl) (hbl : 0 ≤ bl)
    (hqL : 0 ≤ qL) (hqU : 0 ≤ qU)
    (hq1 : ∀ y : ℝ, xl ^ 2 ≤ y → y ≤ xu ^ 2 →
      qL * (1 / 12 - y / 180 + y ^ 2 / 5040) ≤ 1 / 12 - y / 360)
    (hq2 : ∀ y : ℝ, xl ^ 2 ≤ y → y ≤ xu ^ 2 →
      1 / 12 - y / 360 + y ^ 2 / 20160
        ≤ qU * (1 / 12 - y / 180 + y ^ 2 / 6720 - y ^ 3 / 362880))
    (hrL0 : 0 ≤ rL) (hrL : xu ^ 2 ≤ (1 - rL) * zl ^ 2) (hrL1 : rL ≤ 1)
    (hrU : (1 - rU) * zu ^ 2 ≤ xl ^ 2) (hrU1 : rU ≤ 1)
    (hρl0 : 0 ≤ ρl) (hρl : ρl ^ 2 ≤ bl * qL * rL)
    (hρu0 : 0 ≤ ρu) (hρu : bu * qU * rU ≤ ρu ^ 2) :
    ρl ≤ waveRho k b kp ξ₁ ζ₁ β ∧ waveRho k b kp ξ₁ ζ₁ β ≤ ρu := by
  have hk := P.S.kd.hk
  have hb := P.S.kd.hb
  have hξ0 : 0 ≤ ξ₁ := by linarith
  have hρ0 := P.S.waveRho_nonneg (by linarith [Real.pi_gt_three])
  have sx1 : xl ^ 2 ≤ ξ₁ ^ 2 := pow_le_pow_left₀ hxl.le x1 2
  have sx2 : ξ₁ ^ 2 ≤ xu ^ 2 := pow_le_pow_left₀ hξ0 x2 2
  have sz1 : zl ^ 2 ≤ ζ₁ ^ 2 := pow_le_pow_left₀ hzl.le z1 2
  have sz2 : ζ₁ ^ 2 ≤ zu ^ 2 := pow_le_pow_left₀ (by linarith) z2 2
  have hxu2 : xu ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hxu
  obtain ⟨hD, hQ1, hQ2⟩ := wave_quot_encl hξ0 sx1 sx2 (by positivity) hxu2 hqL hqU hq1 hq2
  have E := P.S.waveRho_sq_xi
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = waveRho k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = 2 * (1 - cos ξ₁) - ξ₁ * sin ξ₁ := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = ξ₁ ^ 2 - 2 * (1 - cos ξ₁) := ⟨_, rfl⟩
  rw [← hρ] at E hρ0 ⊢
  rw [← hDd] at E hD hQ1 hQ2
  rw [← hNd] at E hQ1 hQ2
  have hζ2 : 0 < ζ₁ ^ 2 := by have := P.S.kd.hζ; positivity
  have hT : 0 < k * D * ζ₁ ^ 2 := by positivity
  have hN0 : 0 ≤ N := le_trans (mul_nonneg hqL hD.le) hQ1
  have rU' : ζ₁ ^ 2 - ξ₁ ^ 2 ≤ rU * ζ₁ ^ 2 := by
    have : (1 - rU) * ζ₁ ^ 2 ≤ (1 - rU) * zu ^ 2 :=
      mul_le_mul_of_nonneg_left sz2 (by linarith)
    nlinarith
  have rL' : rL * ζ₁ ^ 2 ≤ ζ₁ ^ 2 - ξ₁ ^ 2 := by
    have : (1 - rL) * zl ^ 2 ≤ (1 - rL) * ζ₁ ^ 2 :=
      mul_le_mul_of_nonneg_left sz1 (by linarith)
    nlinarith
  have hr0 : 0 ≤ ζ₁ ^ 2 - ξ₁ ^ 2 := le_trans (by positivity) rL'
  have hbu0 : 0 ≤ bu * k := hb.le.trans P.hb2
  have hup : ρ ^ 2 * (k * D * ζ₁ ^ 2) ≤ ρu ^ 2 * (k * D * ζ₁ ^ 2) := by
    rw [E]
    calc b * N * (ζ₁ ^ 2 - ξ₁ ^ 2)
        ≤ (bu * k) * (qU * D) * (rU * ζ₁ ^ 2) :=
          mul_le_mul (mul_le_mul P.hb2 hQ2 hN0 hbu0) rU' hr0
            (mul_nonneg hbu0 (mul_nonneg hqU hD.le))
      _ = (bu * qU * rU) * (k * D * ζ₁ ^ 2) := by ring
      _ ≤ ρu ^ 2 * (k * D * ζ₁ ^ 2) := mul_le_mul_of_nonneg_right hρu hT.le
  have hlo : ρl ^ 2 * (k * D * ζ₁ ^ 2) ≤ ρ ^ 2 * (k * D * ζ₁ ^ 2) := by
    rw [E]
    calc ρl ^ 2 * (k * D * ζ₁ ^ 2) ≤ (bl * qL * rL) * (k * D * ζ₁ ^ 2) :=
          mul_le_mul_of_nonneg_right hρl hT.le
      _ = (bl * k) * (qL * D) * (rL * ζ₁ ^ 2) := by ring
      _ ≤ b * N * (ζ₁ ^ 2 - ξ₁ ^ 2) :=
          mul_le_mul (mul_le_mul P.hb1 hQ1 (mul_nonneg hqL hD.le) hb.le) rL'
            (mul_nonneg hrL0 hζ2.le) (mul_nonneg hb.le hN0)
  have h1 := le_of_mul_le_mul_right hup hT
  have h2 := le_of_mul_le_mul_right hlo hT
  exact ⟨(sq_le_sq₀ hρl0 hρ0).mp h2, (sq_le_sq₀ hρ0 hρu0).mp h1⟩

/-- **The tip value of the harmonic crack relative to the drift** on a piece. -/
theorem PieceB.tip_encl (P : PieceB k b kp ξ₁ ζ₁ β bl bu) {σ B : ℝ} {Lp Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) (h0 : 0 ≤ (UcF k b kp σ Lp 0).re)
    {xl xu zl zu nl nu tl tu : ℝ}
    (x1 : xl ≤ ξ₁) (x2 : ξ₁ ≤ xu) (z1 : zl ≤ ζ₁) (z2 : ζ₁ ≤ zu)
    (hxl : 0 < xl) (hxu : xu ≤ 1) (hzl : 0 < zl)
    (hnl : nl ≤ xl ^ 4 * (1 / 12 - xu ^ 2 / 360))
    (hnu : xu ^ 4 * (1 / 12 - xl ^ 2 / 360 + xu ^ 4 / 20160) ≤ nu)
    (htl0 : 0 ≤ tl) (htl : tl ^ 2 * zu ^ 2 ≤ 10 * nl)
    (htu0 : 0 ≤ tu) (htu : 10 * nu ≤ tu ^ 2 * zl ^ 2) :
    tl * (kp / (k - b)) ≤ (UcF k b kp σ Lp 0).re ∧
    (UcF k b kp σ Lp 0).re ≤ tu * (kp / (k - b)) := by
  have hk := P.S.kd.hk
  have hkp := P.S.kd.hkp
  have hkb : 0 < k - b := by linarith [P.S.kd.hbk]
  have hN := P.S.hN
  have hr := P.S.kd.free_root
  have T := W.tip_value_sq
  have hx : 0 ≤ ξ₁ := by linarith
  have c1 := cos_le_octic hx
  have c2 := cos_ge_sextic hx
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (UcF k b kp σ Lp 0).re := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = kp / (k - b) := ⟨_, rfl⟩
  rw [← hh] at T h0 ⊢
  rw [← hp] at T ⊢
  have hp0 : 0 < p := by rw [hp]; positivity
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ξ₁ ^ 2 := ⟨_, rfl⟩
  have hy1 : xl ^ 2 ≤ y := by rw [hy]; exact pow_le_pow_left₀ hxl.le x1 2
  have hy2 : y ≤ xu ^ 2 := by rw [hy]; exact pow_le_pow_left₀ hx x2 2
  have hxu2 : xu ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hxu
  have hy0 : 0 ≤ y := le_trans (sq_nonneg xl) hy1
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = ξ₁ ^ 2 - 2 * (1 - cos ξ₁) := ⟨_, rfl⟩
  have nU : N ≤ y ^ 2 * (1 / 12 - y / 360 + y ^ 2 / 20160) := by
    rw [hNd, hy]; nlinarith
  have nL : y ^ 2 * (1 / 12 - y / 360) ≤ N := by
    rw [hNd, hy]; nlinarith
  have a1 : (xl ^ 2) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (sq_nonneg xl) hy1 2
  have a2 : y ^ 2 ≤ (xu ^ 2) ^ 2 := pow_le_pow_left₀ hy0 hy2 2
  have nU' : N ≤ nu := by
    refine le_trans nU (le_trans ?_ hnu)
    have a2' : y ^ 2 ≤ xu ^ 4 := by
      have e : (xu ^ 2) ^ 2 = xu ^ 4 := by ring
      rw [← e]; exact a2
    have b2 : 1 / 12 - y / 360 + y ^ 2 / 20160 ≤ 1 / 12 - xl ^ 2 / 360 + xu ^ 4 / 20160 := by
      linarith
    have b3 : 0 ≤ 1 / 12 - y / 360 + y ^ 2 / 20160 := by linarith [sq_nonneg y]
    calc y ^ 2 * (1 / 12 - y / 360 + y ^ 2 / 20160)
        ≤ (xu ^ 2) ^ 2 * (1 / 12 - xl ^ 2 / 360 + xu ^ 4 / 20160) :=
          mul_le_mul a2 b2 b3 (by positivity)
      _ = _ := by ring
  have nL' : nl ≤ N := by
    refine le_trans hnl (le_trans ?_ nL)
    have b2 : 1 / 12 - xu ^ 2 / 360 ≤ 1 / 12 - y / 360 := by linarith
    have b3 : 0 ≤ 1 / 12 - xu ^ 2 / 360 := by linarith
    calc xl ^ 4 * (1 / 12 - xu ^ 2 / 360) = (xl ^ 2) ^ 2 * (1 / 12 - xu ^ 2 / 360) := by ring
      _ ≤ y ^ 2 * (1 / 12 - y / 360) := mul_le_mul a1 b2 b3 (sq_nonneg y)
  have hkN : (k - b) * ξ₁ ^ 2 = k * N := by rw [hNd]; linarith
  have E : h ^ 2 * ζ₁ ^ 2 = 10 * N * p ^ 2 := by
    have hkp' : kp ≠ 0 := hkp.ne'
    have e1 : kp * (h ^ 2 * ζ₁ ^ 2) = kp * (10 * N * p ^ 2) := by
      linear_combination T + p ^ 2 * hkN - N * p ^ 2 * hN
    exact mul_left_cancel₀ hkp' e1
  have hz1 : zl ^ 2 ≤ ζ₁ ^ 2 := pow_le_pow_left₀ hzl.le z1 2
  have hz2 : ζ₁ ^ 2 ≤ zu ^ 2 := pow_le_pow_left₀ (by linarith) z2 2
  have hp2 : 0 < p ^ 2 := by positivity
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hzu2 : 0 < zu ^ 2 := lt_of_lt_of_le (by positivity) (hz1.trans hz2)
  have hzl2 : 0 < zl ^ 2 := by positivity
  have sqL : (tl * p) ^ 2 ≤ h ^ 2 := by
    have : (tl * p) ^ 2 * zu ^ 2 ≤ h ^ 2 * zu ^ 2 := by
      calc (tl * p) ^ 2 * zu ^ 2 = tl ^ 2 * zu ^ 2 * p ^ 2 := by ring
        _ ≤ 10 * nl * p ^ 2 := mul_le_mul_of_nonneg_right htl hp2.le
        _ ≤ 10 * N * p ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hp2.le
        _ = h ^ 2 * ζ₁ ^ 2 := E.symm
        _ ≤ h ^ 2 * zu ^ 2 := mul_le_mul_of_nonneg_left hz2 hh2
    exact le_of_mul_le_mul_right this hzu2
  have sqU : h ^ 2 ≤ (tu * p) ^ 2 := by
    have : h ^ 2 * zl ^ 2 ≤ (tu * p) ^ 2 * zl ^ 2 := by
      calc h ^ 2 * zl ^ 2 ≤ h ^ 2 * ζ₁ ^ 2 := mul_le_mul_of_nonneg_left hz1 hh2
        _ = 10 * N * p ^ 2 := E
        _ ≤ 10 * nu * p ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hp2.le
        _ ≤ tu ^ 2 * zl ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_right htu hp2.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hzl2
  have hL : 0 ≤ tl * p := by positivity
  have hU : 0 ≤ tu * p := by positivity
  exact ⟨(sq_le_sq₀ hL h0).mp sqL, (sq_le_sq₀ h0 hU).mp sqU⟩

end LatticeFracture

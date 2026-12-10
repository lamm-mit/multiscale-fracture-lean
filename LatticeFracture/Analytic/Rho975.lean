/-
# The relative wave amplitude on the speed interval `0.974 ≤ w/c ≤ 0.976`

With the dispersion relation `b ξ₁² = 2k(1 - cos ξ₁)` the exact amplitude formula becomes
`ρ² k D(ξ₁) ζ₁² = b N(ξ₁) (ζ₁² - ξ₁²)`, `N(x) = x² - 2(1 - cos x)`,
`D(x) = 2(1 - cos x) - x sin x`: no small difference of parameters is left, and the quotient
`N/D` is enclosed by Taylor polynomials.  Result: `0.7415 ≤ ρ ≤ 0.7718`.
-/
import LatticeFracture.Analytic.Piece975
import LatticeFracture.Analytic.WaveForm
import LatticeFracture.WienerHopf.AheadBound

namespace LatticeFracture

open Set Real

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- The amplitude formula with the speed eliminated from the small factors. -/
theorem SupKData.waveRho_sq_xi (S : SupKData k b kp ξ₁ ζ₁ β) :
    waveRho k b kp ξ₁ ζ₁ β ^ 2 * (k * (2 * (1 - cos ξ₁) - ξ₁ * sin ξ₁) * ζ₁ ^ 2)
      = b * (ξ₁ ^ 2 - 2 * (1 - cos ξ₁)) * (ζ₁ ^ 2 - ξ₁ ^ 2) := by
  have E := S.waveRho_sq
  have hr := S.kd.free_root
  have hk : (2 * k) ≠ 0 := by have := S.kd.hk; positivity
  refine mul_left_cancel₀ hk ?_
  linear_combination ξ₁ * E
    + (2 * waveRho k b kp ξ₁ ζ₁ β ^ 2 * k * ζ₁ ^ 2 + 2 * b * (ζ₁ ^ 2 - ξ₁ ^ 2)) * hr

theorem SupKData.waveRho_nonneg (S : SupKData k b kp ξ₁ ζ₁ β) (hπ : ξ₁ ≤ π) :
    0 ≤ waveRho k b kp ξ₁ ζ₁ β := by
  have kd := S.kd
  have hD : 0 < 2 * b * ξ₁ - 2 * k * Real.sin ξ₁ := by linarith [kd.free_deriv]
  have hkb : 0 < k - b := by linarith [kd.hbk]
  have hs : 0 ≤ Real.sin (ξ₁ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [kd.hξ]) (by linarith [kd.hξ])
  have hkp := kd.hkp
  unfold waveRho
  positivity

/-- Enclosure of the quotient `N/D` on `0.7616 ≤ x ≤ 0.7932`. -/
theorem wave_quot_bounds {x : ℝ} (h1 : 7616 / 10000 ≤ x) (h2 : x ≤ 7932 / 10000) :
    0 < 2 * (1 - cos x) - x * sin x ∧
    1019 / 1000 * (2 * (1 - cos x) - x * sin x) ≤ x ^ 2 - 2 * (1 - cos x) ∧
    x ^ 2 - 2 * (1 - cos x) ≤ 1022 / 1000 * (2 * (1 - cos x) - x * sin x) := by
  have hx : 0 ≤ x := by linarith
  have c1 := cos_le_octic hx
  have c2 := cos_ge_sextic hx
  have s1 := mul_le_mul_of_nonneg_left (sin_le_nonic hx) hx
  have s2 := mul_le_mul_of_nonneg_left (sin_ge_septic hx) hx
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ 2 := ⟨_, rfl⟩
  have hy1 : 58 / 100 ≤ y := by rw [hy]; nlinarith
  have hy2 : y ≤ 63 / 100 := by rw [hy]; nlinarith
  have hy0 : 0 ≤ y ^ 2 := sq_nonneg y
  -- lower bound of D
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
  refine ⟨?_, ?_, ?_⟩
  · refine lt_of_lt_of_le (mul_pos hyp ?_) dL
    nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hy2), sq_nonneg y]
  · refine le_trans (mul_le_mul_of_nonneg_left dU (by norm_num)) (le_trans ?_ nL)
    have : 1019 / 1000 * (1 / 12 - y / 180 + y ^ 2 / 5040) ≤ 1 / 12 - y / 360 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hy2)]
    nlinarith
  · refine le_trans nU (le_trans ?_ (mul_le_mul_of_nonneg_left dL (by norm_num)))
    have : 1 / 12 - y / 360 + y ^ 2 / 20160
        ≤ 1022 / 1000 * (1 / 12 - y / 180 + y ^ 2 / 6720 - y ^ 3 / 362880) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hy2),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hy2)) (by linarith : 0 ≤ y)]
    nlinarith

/-- **The relative wave amplitude on the interval.** -/
theorem Piece975.rho_bounds (P : Piece975 k b kp ξ₁ ζ₁ β) :
    7415 / 10000 ≤ waveRho k b kp ξ₁ ζ₁ β ∧ waveRho k b kp ξ₁ ζ₁ β ≤ 7718 / 10000 := by
  have hk := P.S.kd.hk
  have hb := P.S.kd.hb
  have x1 := P.xi_gt
  have x2 := P.xi_lt
  have z1 := P.zeta_gt
  have z2 := P.zeta_lt
  have hρ0 := P.S.waveRho_nonneg (by linarith [Real.pi_gt_three])
  obtain ⟨hD, hQ1, hQ2⟩ := wave_quot_bounds x1.le x2.le
  have E := P.S.waveRho_sq_xi
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = waveRho k b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = 2 * (1 - cos ξ₁) - ξ₁ * sin ξ₁ := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = ξ₁ ^ 2 - 2 * (1 - cos ξ₁) := ⟨_, rfl⟩
  rw [← hρ] at E hρ0 ⊢
  rw [← hDd] at E hD hQ1 hQ2
  rw [← hNd] at E hQ1 hQ2
  have hζ2 : 0 < ζ₁ ^ 2 := by have := P.S.kd.hζ; positivity
  have hT : 0 < k * D * ζ₁ ^ 2 := by positivity
  have hN0 : 0 ≤ N := by nlinarith
  have rU : ζ₁ ^ 2 - ξ₁ ^ 2 ≤ 6118 / 10000 * ζ₁ ^ 2 := by nlinarith
  have rL : 5688 / 10000 * ζ₁ ^ 2 ≤ ζ₁ ^ 2 - ξ₁ ^ 2 := by nlinarith
  have hr0 : 0 ≤ ζ₁ ^ 2 - ξ₁ ^ 2 := le_trans (by positivity) rL
  have hup : ρ ^ 2 * (k * D * ζ₁ ^ 2)
      ≤ (952576 / 1000000 * (1022 / 1000) * (6118 / 10000)) * (k * D * ζ₁ ^ 2) := by
    rw [E]
    calc b * N * (ζ₁ ^ 2 - ξ₁ ^ 2)
        ≤ (952576 / 1000000 * k) * (1022 / 1000 * D) * (6118 / 10000 * ζ₁ ^ 2) :=
          mul_le_mul (mul_le_mul P.hb2 hQ2 hN0 (by positivity)) rU hr0 (by positivity)
      _ = _ := by ring
  have hlo : (948676 / 1000000 * (1019 / 1000) * (5688 / 10000)) * (k * D * ζ₁ ^ 2)
      ≤ ρ ^ 2 * (k * D * ζ₁ ^ 2) := by
    rw [E]
    calc (948676 / 1000000 * (1019 / 1000) * (5688 / 10000)) * (k * D * ζ₁ ^ 2)
        = (948676 / 1000000 * k) * (1019 / 1000 * D) * (5688 / 10000 * ζ₁ ^ 2) := by ring
      _ ≤ b * N * (ζ₁ ^ 2 - ξ₁ ^ 2) :=
          mul_le_mul (mul_le_mul P.hb1 hQ1 (by positivity) hb.le) rL (by positivity)
            (mul_nonneg hb.le hN0)
  have h1 := le_of_mul_le_mul_right hup hT
  have h2 := le_of_mul_le_mul_right hlo hT
  constructor <;> nlinarith

/-- **The tip value of the harmonic crack relative to the drift** on the interval. -/
theorem Piece975.tip_bounds (P : Piece975 k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lp Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) (h0 : 0 ≤ (UcF k b kp σ Lp 0).re) :
    4286 / 10000 * (kp / (k - b)) ≤ (UcF k b kp σ Lp 0).re ∧
    (UcF k b kp σ Lp 0).re ≤ 4715 / 10000 * (kp / (k - b)) := by
  have hk := P.S.kd.hk
  have hkp := P.S.kd.hkp
  have hkb : 0 < k - b := by linarith [P.S.kd.hbk]
  have x1 := P.xi_gt
  have x2 := P.xi_lt
  have z1 := P.zeta_gt
  have z2 := P.zeta_lt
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
  have hy1 : 58 / 100 ≤ y := by rw [hy]; nlinarith
  have hy2 : y ≤ 62918 / 100000 := by rw [hy]; nlinarith
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = ξ₁ ^ 2 - 2 * (1 - cos ξ₁) := ⟨_, rfl⟩
  have nU : N ≤ y ^ 2 * (1 / 12 - y / 360 + y ^ 2 / 20160) := by
    rw [hNd, hy]; nlinarith
  have nL : y ^ 2 * (1 / 12 - y / 360) ≤ N := by
    rw [hNd, hy]; nlinarith
  have nU' : N ≤ 3236 / 100000 := by
    refine le_trans nU ?_
    have a1 : y ^ 2 ≤ 39587 / 100000 := by nlinarith
    have a2 : 1 / 12 - y / 360 + y ^ 2 / 20160 ≤ 81742 / 1000000 := by nlinarith
    have a3 : 0 ≤ 1 / 12 - y / 360 + y ^ 2 / 20160 := by nlinarith
    calc y ^ 2 * (1 / 12 - y / 360 + y ^ 2 / 20160)
        ≤ 39587 / 100000 * (81742 / 1000000) := mul_le_mul a1 a2 a3 (by norm_num)
      _ ≤ 3236 / 100000 := by norm_num
  have nL' : 27444 / 1000000 ≤ N := by
    refine le_trans ?_ nL
    have a1 : 3364 / 10000 ≤ y ^ 2 := by nlinarith
    have a2 : 81583 / 1000000 ≤ 1 / 12 - y / 360 := by linarith
    calc (27444 / 1000000 : ℝ) ≤ 3364 / 10000 * (81583 / 1000000) := by norm_num
      _ ≤ y ^ 2 * (1 / 12 - y / 360) := mul_le_mul a1 a2 (by norm_num) (sq_nonneg y)
  -- h² ζ₁² = 10 N p²
  have hkN : (k - b) * ξ₁ ^ 2 = k * N := by rw [hNd]; linarith
  have E : h ^ 2 * ζ₁ ^ 2 = 10 * N * p ^ 2 := by
    have hkp' : kp ≠ 0 := hkp.ne'
    have e1 : kp * (h ^ 2 * ζ₁ ^ 2) = kp * (10 * N * p ^ 2) := by
      linear_combination T + p ^ 2 * hkN - N * p ^ 2 * hN
    exact mul_left_cancel₀ hkp' e1
  have hz1 : (12082 / 10000 : ℝ) ^ 2 ≤ ζ₁ ^ 2 := by nlinarith
  have hz2 : ζ₁ ^ 2 ≤ (12222 / 10000 : ℝ) ^ 2 := by nlinarith
  have hp2 : 0 < p ^ 2 := by positivity
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have sqL : (4286 / 10000 * p) ^ 2 ≤ h ^ 2 := by
    have c0 : (4286 / 10000 : ℝ) ^ 2 * (12222 / 10000) ^ 2 ≤ 10 * (27444 / 1000000) := by norm_num
    have c1 : (10 * (27444 / 1000000) : ℝ) ≤ 10 * N := by linarith
    have : (4286 / 10000 * p) ^ 2 * (12222 / 10000 : ℝ) ^ 2 ≤ h ^ 2 * (12222 / 10000) ^ 2 := by
      calc (4286 / 10000 * p) ^ 2 * (12222 / 10000 : ℝ) ^ 2
          = (4286 / 10000 : ℝ) ^ 2 * (12222 / 10000) ^ 2 * p ^ 2 := by ring
        _ ≤ 10 * (27444 / 1000000) * p ^ 2 := mul_le_mul_of_nonneg_right c0 hp2.le
        _ ≤ 10 * N * p ^ 2 := mul_le_mul_of_nonneg_right c1 hp2.le
        _ = h ^ 2 * ζ₁ ^ 2 := E.symm
        _ ≤ h ^ 2 * (12222 / 10000) ^ 2 := mul_le_mul_of_nonneg_left hz2 hh2
    exact le_of_mul_le_mul_right this (by norm_num)
  have sqU : h ^ 2 ≤ (4715 / 10000 * p) ^ 2 := by
    have c0 : (10 * (3236 / 100000) : ℝ) ≤ (4715 / 10000) ^ 2 * (12082 / 10000) ^ 2 := by norm_num
    have c1 : 10 * N ≤ (10 * (3236 / 100000) : ℝ) := by linarith
    have : h ^ 2 * (12082 / 10000 : ℝ) ^ 2 ≤ (4715 / 10000 * p) ^ 2 * (12082 / 10000) ^ 2 := by
      calc h ^ 2 * (12082 / 10000 : ℝ) ^ 2 ≤ h ^ 2 * ζ₁ ^ 2 := mul_le_mul_of_nonneg_left hz1 hh2
        _ = 10 * N * p ^ 2 := E
        _ ≤ 10 * (3236 / 100000) * p ^ 2 := mul_le_mul_of_nonneg_right c1 hp2.le
        _ ≤ (4715 / 10000) ^ 2 * (12082 / 10000) ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_right c0 hp2.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right this (by norm_num)
  have hL : 0 ≤ 4286 / 10000 * p := by positivity
  have hU : 0 ≤ 4715 / 10000 * p := by positivity
  exact ⟨(sq_le_sq₀ hL h0).mp sqL, (sq_le_sq₀ h0 hU).mp sqU⟩

end LatticeFracture

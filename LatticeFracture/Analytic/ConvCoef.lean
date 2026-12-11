/-
# The convolution constants of the rest as explicit numbers

Upper bounds of `slopeBack`, `slopeMax`, `convK`, `cConv1`, `cConv2n / k` in terms of bounds of
the wave number, the wave amplitude, the tip value and the speed.
-/
import LatticeFracture.Analytic.SysRest
import LatticeFracture.Analytic.Rho975
import LatticeFracture.WienerHopf.SupSharp
import LatticeFracture.WienerHopf.SymbolDeep

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k k₁ b kp ξ₁ ζ₁ β σ B ηs : ℝ}

/-- The slope constant behind the tip in terms of the wave amplitude. -/
theorem SupKData.slopeBack_le (S : SupKData k b kp ξ₁ ζ₁ β) {xu ρu βu pu : ℝ}
    (hξu : ξ₁ ≤ xu) (hxu : xu ≤ 1) (hρ : waveRho k b kp ξ₁ ζ₁ β ≤ ρu) (hβu : β ≤ βu)
    (hp : kp / (k - b) ≤ pu) :
    slopeBack k b kp ξ₁ ζ₁ β
      ≤ pu * (1 + ρu / (1 - xu ^ 2 / 24)) + 1 / 10 * (βu / (1 - 0.158)) / 2.592 := by
  have kd := S.kd
  have hk := kd.hk
  have hkp := kd.hkp
  have hξ := kd.hξ
  have hβ := S.hβ
  have hD : 0 < 2 * b * ξ₁ - 2 * k * Real.sin ξ₁ := by linarith [kd.free_deriv]
  have hkb : 0 < k - b := by linarith [kd.hbk]
  have hp0 : 0 < kp / (k - b) := div_pos hkp hkb
  have hρ0 := S.waveRho_nonneg (by linarith [Real.pi_gt_three])
  have hs := sin_ge_cubic (x := ξ₁ / 2) (by linarith)
  have hc : 0 < 1 - xu ^ 2 / 24 := by nlinarith
  have hs2 : ξ₁ * (1 - xu ^ 2 / 24) ≤ 2 * Real.sin (ξ₁ / 2) := by
    have : ξ₁ ^ 2 ≤ xu ^ 2 := pow_le_pow_left₀ hξ.le hξu 2
    nlinarith
  have hs0 : 0 < Real.sin (ξ₁ / 2) := by nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact norm_nonneg _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * kp * ξ₁ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) * N := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have eT : T * (2 * Real.sin (ξ₁ / 2)) = ξ₁ * (waveRho k b kp ξ₁ ζ₁ β * (kp / (k - b))) := by
    rw [hT]; unfold waveRho; rw [← hN]; field_simp
  have hρp : waveRho k b kp ξ₁ ζ₁ β * (kp / (k - b)) ≤ ρu * pu :=
    mul_le_mul hρ hp hp0.le (hρ0.trans hρ)
  have hTc : T * (1 - xu ^ 2 / 24) ≤ ρu * pu := by
    have h1 : T * (ξ₁ * (1 - xu ^ 2 / 24)) ≤ ξ₁ * (waveRho k b kp ξ₁ ζ₁ β * (kp / (k - b))) := by
      rw [← eT]; exact mul_le_mul_of_nonneg_left hs2 hT0
    have h2 : ξ₁ * (T * (1 - xu ^ 2 / 24)) ≤ ξ₁ * (ρu * pu) := by nlinarith
    exact le_of_mul_le_mul_left h2 hξ
  have hTle : T ≤ pu * (ρu / (1 - xu ^ 2 / 24)) := by
    rw [← mul_div_assoc, le_div_iff₀ hc]; linarith
  have he : Real.exp 0.158 ≤ 1 / (1 - 0.158) :=
    (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le
  have h3 : kp / k * (β * Real.exp 0.158) / 2.592 ≤ 1 / 10 * (βu / (1 - 0.158)) / 2.592 := by
    have e : kp / k = 1 / 10 := by rw [div_eq_div_iff hk.ne' (by norm_num)]; linarith [S.hN]
    rw [e]
    have : β * Real.exp 0.158 ≤ βu * (1 / (1 - 0.158)) :=
      mul_le_mul hβu he (Real.exp_pos _).le (hβ.le.trans hβu)
    have e2 : βu / (1 - 0.158) = βu * (1 / (1 - 0.158)) := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) (by norm_num)
  unfold slopeBack
  rw [abs_of_pos hp0, abs_of_pos (by positivity), ← hN, ← hT]
  nlinarith

/-- The uniform slope constant in terms of bounds of `slopeBack` and of the tip value. -/
theorem SupKData.slopeMax_le (S : SupKData k b kp ξ₁ ζ₁ β) {su hu bl : ℝ}
    (hsB : slopeBack k b kp ξ₁ ζ₁ β ≤ su)
    (h0 : 0 ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re)
    (hH : (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re ≤ hu) (hbl : 0 < bl) (hb : bl * k ≤ b) :
    slopeMax k b kp ξ₁ ζ₁ β σ
      ≤ max su (2 * hu + (3 * hu + (hu + su) + 1 / 10 * hu) / bl / 2) := by
  have hk := S.kd.hk
  have hb0 := S.kd.hb
  have hsb0 := S.slopeBack_nonneg
  unfold slopeMax
  refine max_le_max hsB ?_
  obtain ⟨H, hHd⟩ : ∃ H : ℝ, H = (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re := ⟨_, rfl⟩
  rw [← hHd] at h0 hH ⊢
  have ekp : kp = k / 10 := by linarith [S.hN]
  have e : (k * (3 * H + (H + slopeBack k b kp ξ₁ ζ₁ β)) + kp * H) / b / 2
      = (3 * H + (H + slopeBack k b kp ξ₁ ζ₁ β) + 1 / 10 * H) * (k / b) / 2 := by
    rw [ekp]; field_simp
  have hkb : k / b ≤ 1 / bl := by
    rw [div_le_div_iff₀ hb0 hbl]; linarith
  have hkb0 : 0 ≤ k / b := by positivity
  have hin : 3 * H + (H + slopeBack k b kp ξ₁ ζ₁ β) + 1 / 10 * H ≤ 3 * hu + (hu + su) + 1 / 10 * hu := by
    linarith
  have hin0 : 0 ≤ 3 * H + (H + slopeBack k b kp ξ₁ ζ₁ β) + 1 / 10 * H := by positivity
  have hm := mul_le_mul hin hkb hkb0 (hin0.trans hin)
  rw [e]
  have e2 : (3 * hu + (hu + su) + 1 / 10 * hu) / bl / 2
      = (3 * hu + (hu + su) + 1 / 10 * hu) * (1 / bl) / 2 := by ring
  rw [e2]
  linarith

theorem norm_ofReal_sub_I_le {ζ zu : ℝ} (hzu : 0 ≤ zu) (h : ζ ^ 2 + 1 ≤ zu ^ 2) :
    ‖(ζ : ℂ) - I‖ ≤ zu := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hzu]
  refine Real.sqrt_le_sqrt ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, ofReal_re, I_re, sub_zero, sub_im, ofReal_im, I_im, zero_sub]
  nlinarith

/-- The common factor of the convolution part, times `k`. -/
theorem convK_le (hk : 0 < k) {zu su eu Eu x2u : ℝ}
    (hz : ‖(ζ₁ : ℂ) - I‖ ≤ zu) (hs0 : 0 ≤ slopeMax k b kp ξ₁ ζ₁ β σ)
    (hs : slopeMax k b kp ξ₁ ζ₁ β σ ≤ su) (he : Real.exp B ≤ eu)
    (hE : Real.exp (7 / 2 * (ηs + 1)) ≤ Eu) (hx : ξ₁ ^ 2 ≤ x2u) :
    k * convK k b kp ηs ξ₁ ζ₁ β σ B
      ≤ 9 / 7 * ((1 + zu / (7 / 2)) / (7 / 2)) / (7 / 2) * (su * eu)
        * (Eu * (1 + (1 + x2u) / (45 / 4)) * eu * 0.1718) := by
  have e : k * convK k b kp ηs ξ₁ ζ₁ β σ B
      = 9 / 7 * ((1 + ‖(ζ₁ : ℂ) - I‖ / (7 / 2)) / (7 / 2)) / (7 / 2)
        * (slopeMax k b kp ξ₁ ζ₁ β σ * Real.exp B)
        * (Real.exp (7 / 2 * (ηs + 1)) * (1 + (1 + ξ₁ ^ 2) / (45 / 4)) * Real.exp B * 0.1718) := by
    unfold convK; field_simp
  rw [e]
  have hn0 := norm_nonneg ((ζ₁ : ℂ) - I)
  have hB0 := (Real.exp_pos B).le
  have hE0 := (Real.exp_pos (7 / 2 * (ηs + 1))).le
  have a1 : 9 / 7 * ((1 + ‖(ζ₁ : ℂ) - I‖ / (7 / 2)) / (7 / 2)) / (7 / 2)
      ≤ 9 / 7 * ((1 + zu / (7 / 2)) / (7 / 2)) / (7 / 2) := by
    have : ‖(ζ₁ : ℂ) - I‖ / (7 / 2) ≤ zu / (7 / 2) := div_le_div_of_nonneg_right hz (by norm_num)
    have h2 : (1 + ‖(ζ₁ : ℂ) - I‖ / (7 / 2)) / (7 / 2) ≤ (1 + zu / (7 / 2)) / (7 / 2) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have a2 : slopeMax k b kp ξ₁ ζ₁ β σ * Real.exp B ≤ su * eu := mul_le_mul hs he hB0 (hs0.trans hs)
  have a3 : Real.exp (7 / 2 * (ηs + 1)) * (1 + (1 + ξ₁ ^ 2) / (45 / 4)) * Real.exp B * 0.1718
      ≤ Eu * (1 + (1 + x2u) / (45 / 4)) * eu * 0.1718 := by
    have b1 : 1 + (1 + ξ₁ ^ 2) / (45 / 4) ≤ 1 + (1 + x2u) / (45 / 4) := by
      have := div_le_div_of_nonneg_right (by linarith : 1 + ξ₁ ^ 2 ≤ 1 + x2u)
        (by norm_num : (0 : ℝ) ≤ 45 / 4)
      linarith
    have b0 : 0 ≤ 1 + (1 + ξ₁ ^ 2) / (45 / 4) := by positivity
    have c1 := mul_le_mul hE b1 b0 (hE0.trans hE)
    have c2 := mul_le_mul c1 he hB0 ((mul_nonneg hE0 b0).trans c1)
    exact mul_le_mul_of_nonneg_right c2 (by norm_num)
  have p1 : 0 ≤ 9 / 7 * ((1 + ‖(ζ₁ : ℂ) - I‖ / (7 / 2)) / (7 / 2)) / (7 / 2) := by positivity
  have p2 : 0 ≤ slopeMax k b kp ξ₁ ζ₁ β σ * Real.exp B := mul_nonneg hs0 hB0
  have p3 : 0 ≤ Real.exp (7 / 2 * (ηs + 1)) * (1 + (1 + ξ₁ ^ 2) / (45 / 4)) * Real.exp B * 0.1718 := by
    positivity
  have m1 := mul_le_mul a1 a2 p2 (p1.trans a1)
  exact mul_le_mul m1 a3 p3 ((mul_nonneg p1 p2).trans m1)

theorem convK_nonneg (hk : 0 < k) (hs0 : 0 ≤ slopeMax k b kp ξ₁ ζ₁ β σ) :
    0 ≤ convK k b kp ηs ξ₁ ζ₁ β σ B := by
  unfold convK
  have hn0 := norm_nonneg ((ζ₁ : ℂ) - I)
  positivity

/-- The coefficient of the crossing strain in the convolution part. -/
theorem cConv1_le (hk : 0 < k) {κ1 Ku e35 : ℝ} (hk₁ : k₁ = κ1 * k) (hκ : κ1 ≤ 1)
    (hK : k * convK k b kp ηs ξ₁ ζ₁ β σ B ≤ Ku) (hK0 : 0 ≤ convK k b kp ηs ξ₁ ζ₁ β σ B)
    (he : Real.exp (-(7 / 2)) ≤ e35) :
    cConv1 k k₁ b kp ηs ξ₁ ζ₁ β σ B ≤ Ku * ((1 - κ1) * (1 + e35)) := by
  have e : cConv1 k k₁ b kp ηs ξ₁ ζ₁ β σ B
      = k * convK k b kp ηs ξ₁ ζ₁ β σ B * ((1 - κ1) * (1 + Real.exp (-(7 / 2)))) := by
    unfold cConv1; rw [hk₁]; ring
  rw [e]
  have h0 := (Real.exp_pos (-(7 / 2))).le
  have h1 : (1 - κ1) * (1 + Real.exp (-(7 / 2))) ≤ (1 - κ1) * (1 + e35) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  exact mul_le_mul hK h1 (mul_nonneg (by linarith) (by linarith))
    ((mul_nonneg hk.le hK0).trans hK)

theorem cConv1_nonneg (hk₁ : k₁ ≤ k) (hK0 : 0 ≤ convK k b kp ηs ξ₁ ζ₁ β σ B) :
    0 ≤ cConv1 k k₁ b kp ηs ξ₁ ζ₁ β σ B := by
  unfold cConv1
  have h0 := (Real.exp_pos (-(7 / 2))).le
  exact mul_nonneg hK0 (mul_nonneg (by linarith) (by linarith))

/-- The coefficient of the force range in the convolution part. -/
theorem cConv2n_le (hk : 0 < k) (hb : 0 < b) {κ1 Ku e35 bl : ℝ} (hk₁ : k₁ = κ1 * k)
    (hκ : κ1 ≤ 1) (hK : k * convK k b kp ηs ξ₁ ζ₁ β σ B ≤ Ku)
    (hK0 : 0 ≤ convK k b kp ηs ξ₁ ζ₁ β σ B) (he : Real.exp (-(7 / 2)) ≤ e35)
    (hbl : 0 < bl) (hbb : bl * k ≤ b) :
    cConv2n k k₁ b kp ηs ξ₁ ζ₁ β σ B
      ≤ Ku * ((1 - κ1) * (2 * (e35 / (7 / 2)) + 1 / (7 / 2))) * (1 / bl) := by
  have e : cConv2n k k₁ b kp ηs ξ₁ ζ₁ β σ B
      = k * convK k b kp ηs ξ₁ ζ₁ β σ B
        * ((1 - κ1) * (2 * (Real.exp (-(7 / 2)) / (7 / 2)) + 1 / (7 / 2))) * (k / b) := by
    unfold cConv2n; rw [hk₁]; field_simp
  rw [e]
  have h0 := (Real.exp_pos (-(7 / 2))).le
  have hkb : k / b ≤ 1 / bl := by rw [div_le_div_iff₀ hb hbl]; linarith
  have h1 : (1 - κ1) * (2 * (Real.exp (-(7 / 2)) / (7 / 2)) + 1 / (7 / 2))
      ≤ (1 - κ1) * (2 * (e35 / (7 / 2)) + 1 / (7 / 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 7 / 2)
    linarith
  have p1 : 0 ≤ (1 - κ1) * (2 * (Real.exp (-(7 / 2)) / (7 / 2)) + 1 / (7 / 2)) :=
    mul_nonneg (by linarith) (by positivity)
  have m1 := mul_le_mul hK h1 p1 ((mul_nonneg hk.le hK0).trans hK)
  exact mul_le_mul m1 hkb (by positivity) ((mul_nonneg (mul_nonneg hk.le hK0) p1).trans m1)

/-- `e^x ≤ (1 − x/8)^{-8}`: a sharp elementary bound for small `x`. -/
theorem exp_le_pow8 {x : ℝ} (h0 : 0 < x) (h1 : x < 8) :
    Real.exp x ≤ (1 / (1 - x / 8)) ^ 8 := by
  have h := (Real.exp_bound_div_one_sub_of_interval' (x := x / 8) (by positivity) (by linarith)).le
  have e : Real.exp x = Real.exp (x / 8) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h 8

/-- The explicit bound of the sharp Wiener–Hopf data as a number. -/
theorem exp_sharpB_le {β βl zb Bu eu : ℝ} (hβl : βl ≤ β) (hβ1 : β ≤ 1)
    (hz : (1 - βl) * (1000 / 999) ≤ zb) (hzb : zb < 1)
    (hB : 0.08 + (zb ^ 2 * (1 - zb)⁻¹ / 2 + zb) ≤ Bu) (hBu : Bu < 8)
    (he : (1 / (1 - Bu / 8)) ^ 8 ≤ eu) : Real.exp (0.08 + mobB β) ≤ eu := by
  have hz0 : 0 ≤ (1 - β) * (1000 / 999) := mul_nonneg (by linarith) (by norm_num)
  have hzz : (1 - β) * (1000 / 999) ≤ zb := le_trans (by nlinarith) hz
  have hi : (1 - (1 - β) * (1000 / 999))⁻¹ ≤ (1 - zb)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hi0 : 0 ≤ (1 - (1 - β) * (1000 / 999))⁻¹ := inv_nonneg.mpr (by linarith)
  have hsq : ((1 - β) * (1000 / 999)) ^ 2 ≤ zb ^ 2 := pow_le_pow_left₀ hz0 hzz 2
  have hm := mul_le_mul hsq hi hi0 (by positivity)
  have hmob : mobB β ≤ zb ^ 2 * (1 - zb)⁻¹ / 2 + zb := by unfold mobB; linarith
  have hmob0 : 0 ≤ mobB β := by unfold mobB; positivity
  have hBB : 0.08 + mobB β ≤ Bu := by linarith
  exact (Real.exp_le_exp.mpr hBB).trans ((exp_le_pow8 (by norm_num at hBB ⊢; linarith) hBu).trans he)

theorem exp_neg_seven_half_le : Real.exp (-(7 / 2)) ≤ 0.0302 := by
  have h := exp_seven_half_bounds.1
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h ⊢
  linarith

/-- The drift of the harmonic crack is at most `(1/10)/(1 − b_u)`. -/
theorem SupKData.drift_le (S : SupKData k b kp ξ₁ ζ₁ β) {bu : ℝ} (hbu : bu < 1)
    (hb : b ≤ bu * k) : kp / (k - b) ≤ 1 / 10 / (1 - bu) := by
  have hk := S.kd.hk
  have hkb : 0 < k - b := by linarith [S.kd.hbk]
  rw [div_le_div_iff₀ hkb (by linarith)]
  have := S.hN
  nlinarith

end LatticeFracture

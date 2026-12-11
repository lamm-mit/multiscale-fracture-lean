/-
# The free-body cut in wave form

Behind the tip the harmonic crack is the wave form anchored at the tip value (`cutWv`) up to an
exponentially small remainder, so the integrals of the profile in the free-body cut
(`AffSol.slope_cut_profile`) are explicit: `wave_profile_integral`, `wave_cut_comb`.  What is left
is the deviation of the profile from the wave form on the spacings `[s, s + 1]`, `[s + 1, s + 2]`
(only ahead of the tip is it not small) and the glue; it is a function of the position relative
to the tip alone and enters `SupKData.cut_wave` through a lower bound `Ψl`.
-/
import LatticeFracture.Analytic.CutProfile
import LatticeFracture.Analytic.HarmWindow

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

variable {k k₁ b kp ξ₁ ζ₁ β ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- Integral over one spacing of a wave profile `c₀ - p x - A (sin (χ - ξ x) - sin χ)`. -/
theorem wave_profile_integral (c₀ p A χ ξ y : ℝ) (hξ : ξ ≠ 0) :
    ∫ x in y..(y + 1), (c₀ - p * x - A * (sin (χ - ξ * x) - sin χ))
      = c₀ - p * (y + 1 / 2) + A * sin χ
        - A * (2 / ξ) * sin (ξ / 2) * sin (χ - ξ * (y + 1 / 2)) := by
  have hd : ∀ x ∈ uIcc y (y + 1),
      HasDerivAt (fun x : ℝ => c₀ * x - p * x ^ 2 / 2 - A * (cos (χ - ξ * x) / ξ) + A * sin χ * x)
        (c₀ - p * x - A * (sin (χ - ξ * x) - sin χ)) x := by
    intro x _
    have e1 : HasDerivAt (fun x : ℝ => χ - ξ * x) (-ξ) x := by
      have := ((hasDerivAt_id x).const_mul ξ).const_sub χ
      simpa using this
    have e2 := e1.cos
    have e3 : HasDerivAt (fun x : ℝ => c₀ * x - p * x ^ 2 / 2 - A * (cos (χ - ξ * x) / ξ)
        + A * sin χ * x)
        (c₀ * 1 - p * (2 * x ^ 1 * 1) / 2 - A * (-sin (χ - ξ * x) * (-ξ) / ξ) + A * sin χ * 1) x :=
      ((((hasDerivAt_id x).const_mul c₀).sub ((((hasDerivAt_id x).pow 2).const_mul p).div_const 2)).sub
        ((e2.div_const ξ).const_mul A)).add ((hasDerivAt_id x).const_mul (A * sin χ))
    convert e3 using 1
    field_simp
    ring
  have hc : Continuous fun x : ℝ => c₀ - p * x - A * (sin (χ - ξ * x) - sin χ) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have cs := cos_sub_cos (χ - ξ * (y + 1)) (χ - ξ * y)
  rw [show (χ - ξ * (y + 1) + (χ - ξ * y)) / 2 = χ - ξ * (y + 1 / 2) by ring,
    show (χ - ξ * (y + 1) - (χ - ξ * y)) / 2 = -(ξ / 2) by ring, sin_neg] at cs
  have key : cos (χ - ξ * (y + 1)) / ξ - cos (χ - ξ * y) / ξ
      = 2 / ξ * sin (ξ / 2) * sin (χ - ξ * (y + 1 / 2)) := by
    rw [← sub_div, cs]; ring
  beta_reduce
  linear_combination (-A) * key

/-- **The combination of integrals of the free-body cut for a wave profile.** -/
theorem wave_cut_comb (c₀ p ρ χ ξ a s : ℝ) (hξ : ξ ≠ 0) (hs : sin (ξ / 2) ≠ 0) :
    (∫ x in (s + 1)..(s + 2), (c₀ - p * x - p * ρ / (2 * sin (ξ / 2)) * (sin (χ - ξ * x) - sin χ)))
      - 2 * (∫ x in s..(s + 1), (c₀ - p * x - p * ρ / (2 * sin (ξ / 2)) * (sin (χ - ξ * x) - sin χ)))
      + ∫ x in (a + 1)..(a + 2), (c₀ - p * x - p * ρ / (2 * sin (ξ / 2)) * (sin (χ - ξ * x) - sin χ))
      = -p * (a + 2 - s) + p * (ρ / ξ) * (2 * sin (χ - ξ * (s + 1 / 2))
          - sin (χ - ξ * (s + 1 + 1 / 2)) - sin (χ - ξ * (a + 1 + 1 / 2))) := by
  have i1 := wave_profile_integral c₀ p (p * ρ / (2 * sin (ξ / 2))) χ ξ (s + 1) hξ
  have i2 := wave_profile_integral c₀ p (p * ρ / (2 * sin (ξ / 2))) χ ξ s hξ
  have i3 := wave_profile_integral c₀ p (p * ρ / (2 * sin (ξ / 2))) χ ξ (a + 1) hξ
  rw [show s + 1 + 1 = s + 2 by ring] at i1
  rw [show a + 1 + 1 = a + 2 by ring] at i3
  rw [i1, i2, i3]
  field_simp
  ring

/-- The wave form of the harmonic crack anchored at the tip value, continued to all positions. -/
noncomputable def cutWv (k b kp ξ₁ ζ₁ β σ : ℝ) (x : ℝ) : ℝ :=
  (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re - kp / (k - b) * x
    - kp / (k - b) * waveRho k b kp ξ₁ ζ₁ β / (2 * sin (ξ₁ / 2))
      * (sin (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * x) - sin (waveChi k b kp ξ₁ ζ₁ β))

theorem cutWv_continuous {σ : ℝ} : Continuous (cutWv k b kp ξ₁ ζ₁ β σ) := by
  unfold cutWv; fun_prop

set_option maxHeartbeats 800000 in
/-- **The free-body cut in wave form.**  `Ψl` bounds from below the deviation of the harmonic
crack from its wave form on the two spacings right of the cut, with the glue, relative to the
drift. -/
theorem SupKData.cut_wave (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ π)
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2)
    {cT F dc s wL Rm ψ Ψl hr : ℝ}
    (hrest : restP U (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) cT ηs F dc)
    (hdc : 0 ≤ dc) (h1 : ηs + 1 ≤ s) (h2 : s ≤ ηs + 2)
    (hw : ∀ t, ηs ≤ t → t ≤ ηs + 1 → wL ≤ U (t + 1) - U t)
    (hRm : Rm = -cT * (kp / (k - b))) (hRm0 : 0 ≤ Rm)
    (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    (hhr : harmR k kp β ≤ hr * (kp / (k - b)))
    (hΨ : Ψl * (kp / (k - b))
      ≤ (∫ x in (s + 1)..(s + 2), ((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re
            - cutWv k b kp ξ₁ ζ₁ β σ x))
        - 2 * (∫ x in s..(s + 1), ((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re
            - cutWv k b kp ξ₁ ζ₁ β σ x))
        - kp / k * ∫ x in s..(s + 1),
            (if x ∈ Ioi (0 : ℝ) then (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re else 0))
    (hnum : (ηs + 2 - s) * (Rm - wL)
        - Rm * (waveRho k b kp ξ₁ ζ₁ β / ξ₁) * (2 * sin (ψ - ξ₁ * (s - ηs))
            - sin (ψ - ξ₁ * (s - ηs + 1)) - sin (ψ - ξ₁))
        - Rm * (Ψl - 2 * hr) + (7 / 8 * F + 4 * dc) + kp / k * (2 / 7 * F + dc) ≤ 0) :
    U1 (s + 1) - U1 s ≤ 0 := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hb0 := S.kd.hb
  have hξ := S.kd.hξ
  have hp : 0 < kp / (k - b) := div_pos hkp (by linarith [S.kd.hbk])
  have hsin : 0 < sin (ξ₁ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re := ⟨_, rfl⟩
  have hHc : Continuous H := by
    rw [hH]; exact Complex.continuous_re.comp W.UcF_continuous
  obtain ⟨w, hwd⟩ : ∃ w : ℝ → ℝ, w = cutWv k b kp ξ₁ ζ₁ β σ := ⟨_, rfl⟩
  have hwc : Continuous w := by rw [hwd]; exact cutWv_continuous
  have hHx : ∀ x, (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re = H x := fun x => by rw [hH]
  simp only [hHx, ← hwd] at hΨ
  rw [← hH] at hrest
  -- the profile is the wave form behind the tip
  have hE : ∀ x, x ≤ 0 → |H x - w x| ≤ 2 * (hr * (kp / (k - b))) := by
    intro x hx
    have key := S.harm_wake_anchored W hπ hx
    have e3 : exp (3 * x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hR := S.harmR_nonneg
    rw [hH, hwd]
    unfold cutWv
    refine key.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + exp (3 * x) ≤ 2 by linarith) hR]
  have hE3 : -(2 * (hr * (kp / (k - b)))) ≤ ∫ x in (ηs + 1)..(ηs + 2), (H x - w x) := by
    have hcE : Continuous fun x => H x - w x := hHc.sub hwc
    have m := intervalIntegral.integral_mono_on (μ := volume) (a := ηs + 1) (b := ηs + 2)
      (by linarith) (continuous_const (y := -(2 * (hr * (kp / (k - b))))).intervalIntegrable _ _)
      (hcE.intervalIntegrable _ _)
      (fun x hx => (abs_le.mp (hE x (by linarith [hx.2]))).1)
    rw [intervalIntegral.integral_const] at m
    refine le_trans (le_of_eq ?_) m
    simp only [smul_eq_mul]; ring
  -- split the profile
  have ii : ∀ u v : ℝ, IntervalIntegrable H volume u v := fun u v => hHc.intervalIntegrable u v
  have iw : ∀ u v : ℝ, IntervalIntegrable w volume u v := fun u v => hwc.intervalIntegrable u v
  have sp : ∀ u v : ℝ, ∫ x in u..v, H x = (∫ x in u..v, (H x - w x)) + ∫ x in u..v, w x := by
    intro u v
    rw [intervalIntegral.integral_sub (ii u v) (iw u v)]; ring
  have comb := wave_cut_comb (H 0) (kp / (k - b)) (waveRho k b kp ξ₁ ζ₁ β)
    (waveChi k b kp ξ₁ ζ₁ β) ξ₁ ηs s hξ.ne' hsin.ne'
  have hw0 : ∀ x, w x = H 0 - kp / (k - b) * x
      - kp / (k - b) * waveRho k b kp ξ₁ ζ₁ β / (2 * sin (ξ₁ / 2))
        * (sin (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * x) - sin (waveChi k b kp ξ₁ ζ₁ β)) := by
    intro x; rw [hwd, hH]; rfl
  simp only [← hw0] at comb
  rw [show waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s + 1 / 2) = ψ - ξ₁ * (s - ηs) by rw [hψ]; ring,
    show waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s + 1 + 1 / 2) = ψ - ξ₁ * (s - ηs + 1) by rw [hψ]; ring,
    show waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 + 1 / 2) = ψ - ξ₁ by rw [hψ]; ring] at comb
  refine h.slope_cut_profile hk.le hkp.le hb0 hHc hrest hdc h1 h2 hw ?_
  rw [sp (s + 1) (s + 2), sp s (s + 1), sp (ηs + 1) (ηs + 2)]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * sin (ψ - ξ₁ * (s - ηs))
      - sin (ψ - ξ₁ * (s - ηs + 1)) - sin (ψ - ξ₁) := ⟨_, rfl⟩
  rw [← hT] at comb hnum
  obtain ⟨X1, hX1⟩ : ∃ X : ℝ, X = ∫ x in (s + 1)..(s + 2), (H x - w x) := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X : ℝ, X = ∫ x in s..(s + 1), (H x - w x) := ⟨_, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ X : ℝ, X = ∫ x in (ηs + 1)..(ηs + 2), (H x - w x) := ⟨_, rfl⟩
  obtain ⟨Xg, hXg⟩ : ∃ X : ℝ, X = ∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then H x else 0) :=
    ⟨_, rfl⟩
  obtain ⟨W1, hW1⟩ : ∃ X : ℝ, X = ∫ x in (s + 1)..(s + 2), w x := ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ X : ℝ, X = ∫ x in s..(s + 1), w x := ⟨_, rfl⟩
  obtain ⟨W3, hW3⟩ : ∃ X : ℝ, X = ∫ x in (ηs + 1)..(ηs + 2), w x := ⟨_, rfl⟩
  rw [← hX1, ← hX2, ← hXg] at hΨ
  rw [← hX3] at hE3
  rw [← hW1, ← hW2, ← hW3] at comb
  rw [← hX1, ← hX2, ← hX3, ← hXg, ← hW1, ← hW2, ← hW3]
  obtain ⟨p, hpd⟩ : ∃ p : ℝ, p = kp / (k - b) := ⟨_, rfl⟩
  rw [← hpd] at hΨ hE3 comb hRm hp
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = kp / k := ⟨_, rfl⟩
  rw [← hq] at hΨ hnum
  have hkq : kp = k * q := by rw [hq]; field_simp
  have hcT : cT = -Rm / p := by rw [hRm]; field_simp
  have hcT0 : cT ≤ 0 := by rw [hcT]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  -- the quantity multiplied by the multiple
  have hQ : -p * (ηs + 2 - s) + p * (waveRho k b kp ξ₁ ζ₁ β / ξ₁) * T + (Ψl - 2 * hr) * p
      ≤ (X1 + W1) - 2 * (X2 + W2) + (X3 + W3) - q * Xg := by linarith
  have hm := mul_le_mul_of_nonpos_left hQ hcT0
  have e1 : cT * (-p * (ηs + 2 - s) + p * (waveRho k b kp ξ₁ ζ₁ β / ξ₁) * T + (Ψl - 2 * hr) * p)
      = Rm * (ηs + 2 - s) - Rm * (waveRho k b kp ξ₁ ζ₁ β / ξ₁) * T - Rm * (Ψl - 2 * hr) := by
    rw [hcT]; field_simp; ring
  rw [e1] at hm
  have fin : k * (cT * ((X1 + W1) - 2 * (X2 + W2) + (X3 + W3)) + (7 / 8 * F + 4 * dc)
        - (ηs + 2 - s) * wL) - kp * (cT * Xg - (2 / 7 * F + dc))
      = k * (cT * ((X1 + W1) - 2 * (X2 + W2) + (X3 + W3) - q * Xg) + (7 / 8 * F + 4 * dc)
        + q * (2 / 7 * F + dc) - (ηs + 2 - s) * wL) := by
    rw [hkq]; ring
  rw [fin]
  exact mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)

end LatticeFracture

/-
# Admissibility of the glue ahead of the tip

For the constructed supersonic crack the glue springs ahead of the tip are stretched less than
the tip spring: `|U η| < -U 0` for every `η > 0`.

* Near the tip (`0 ≤ η ≤ X`) the profile is strictly increasing: the slope of the solution is
  the multiple `cT` of the slope of the harmonic crack up to a small rest, by the momentum
  balance of both (`AffSol.glue_flux`); the harmonic slope is negative at the tip
  (`SupKData.harm_slope_tip`, explicit wave form behind the tip) and its derivative is bounded
  on `(0, X)` by the equation of motion (`harm_slope_le`).
* Further ahead the profile is close to `cT β e^P e^{-β η}` (`SupKData.ahead_exp_sharp`,
  `SupKData.tip_exact`) up to the rest of the decomposition.
-/
import LatticeFracture.Analytic.CutProfile
import LatticeFracture.Fracture.MomentumLocal
import LatticeFracture.WienerHopf.HarmMomentum
import LatticeFracture.WienerHopf.AheadSharp
import LatticeFracture.Analytic.TipExact
import LatticeFracture.Analytic.HarmWindow
import LatticeFracture.Analytic.SysHarm
import LatticeFracture.WienerHopf.StrainWave
import LatticeFracture.Analytic.ConvCoef
import LatticeFracture.Analytic.TrialEnd

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology intervalIntegral

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- An integral of the rest weight over a unit interval right of `ηs + 1`. -/
theorem restW_int_abs_le {D : ℝ → ℝ} {F dc u y : ℝ} (hF : 0 ≤ F)
    (hD : ∀ t, ηs + 1 ≤ t → |D t| ≤ restW ηs F dc t) (hu : ηs + 1 + y ≤ u) (hy : 0 ≤ y) :
    |∫ t in u..(u + 1), D t| ≤ F * (2 / 7) * Real.exp (-(7 / 2) * y) + dc := by
  have h1 : ‖∫ t in u..(u + 1), D t‖ ≤ ∫ t in u..(u + 1), restW ηs F dc t := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
      (restW_continuous.intervalIntegrable _ _)
    refine Eventually.of_forall fun t ht => ?_
    rw [Real.norm_eq_abs]
    exact hD t (by linarith [ht.1])
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (restW_integral_le hF hu)

/-- **Slope of the solution near the tip** relative to the multiple of the harmonic slope, by
the momentum balances of the two. -/
theorem AffSol.glue_flux (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : 0 < b) (hk : 0 ≤ k)
    (hkp : 0 ≤ kp) (hηs : ηs ≤ -2) {H H1 : ℝ → ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) {c F dc : ℝ} (hF : 0 ≤ F) (hdc : 0 ≤ dc)
    (hμ : ∀ x, 0 ≤ x → momFlux k kp b H H1 x = kp)
    (hD : ∀ t, ηs + 1 ≤ t → |U t - c * H t| ≤ restW ηs F dc t) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    |b * (U1 x - c * H1 x)| ≤ 2 * b * (F * Real.exp (-(7 / 2)) + dc)
      + 2 * k * (F * (2 / 7) * (1 + Real.exp (-(7 / 2))) + 2 * dc)
      + 2 * kp * (F * Real.exp (-(7 / 2)) + dc) := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun s => (h.deriv s).continuousAt
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  set e := Real.exp (-(7 / 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  set wt := restW ηs F dc with hwt
  -- bounds of the weight
  have wt_nonneg : ∀ t, 0 ≤ wt t := fun t => by
    rw [hwt]; unfold restW; positivity
  have wt_le : ∀ t, 0 ≤ t → wt t ≤ F * e + dc := fun t ht => by
    have := restW_le (F := F) (dc := dc) (ηs := ηs) (s := t) (y := 1) hF (by linarith)
    rw [hwt]; simpa [he] using this
  have inner : ∀ z, 0 ≤ z → z ≤ 1 →
      ∫ t in (z - 1)..(z + 1), wt t ≤ F * (2 / 7) * (1 + e) + 2 * dc := by
    intro z hz0 _
    have hi := restW_continuous (ηs := ηs) (F := F) (dc := dc)
    rw [← integral_add_adjacent_intervals (b := z) (hi.intervalIntegrable _ _)
      (hi.intervalIntegrable _ _)]
    have a1 := restW_integral_le (ηs := ηs) (F := F) (dc := dc) (u := z - 1) (y := 0) hF
      (by linarith)
    have a2 := restW_integral_le (ηs := ηs) (F := F) (dc := dc) (u := z) (y := 1) hF
      (by linarith)
    rw [show z - 1 + 1 = z by ring] at a1
    simp only [mul_zero, Real.exp_zero, mul_one] at a1
    rw [show -(7 / 2 : ℝ) * 1 = -(7 / 2) by ring, ← he] at a2
    linarith
  -- the momentum constant
  have hrest := h.momentum_rest hb hk hkp (by linarith) hH hH1 (wt := wt)
    restW_continuous (μ := kp) (c := c) (δ := 1) (fun x h0 _ => hμ x h0)
    (fun t h1 _ => by rw [one_mul]; exact hD t (by linarith))
  have d1 : ∫ x in (0 : ℝ)..1, ∫ t in (x - 1)..(x + 1), wt t
      ≤ F * (2 / 7) * (1 + e) + 2 * dc := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x => ∫ t in (x - 1)..(x + 1), wt t) (C := F * (2 / 7) * (1 + e) + 2 * dc)
      (fun z hz => by
        rw [uIoc_of_le zero_le_one] at hz
        have hpos : 0 ≤ ∫ t in (z - 1)..(z + 1), wt t :=
          intervalIntegral.integral_nonneg (by linarith) fun t _ => wt_nonneg t
        rw [Real.norm_eq_abs, abs_of_nonneg hpos]
        exact inner z hz.1.le hz.2)
    rw [Real.norm_eq_abs] at this
    have := (le_abs_self _).trans this
    simpa using this
  have d2 : ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..x, wt t ≤ F * e + dc := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x => ∫ t in (0 : ℝ)..x, wt t) (C := F * e + dc)
      (fun z hz => by
        rw [uIoc_of_le zero_le_one] at hz
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := z)
          (f := wt) (C := F * e + dc) (fun t ht => by
            rw [uIoc_of_le hz.1.le] at ht
            rw [Real.norm_eq_abs, abs_of_nonneg (wt_nonneg t)]
            exact wt_le t ht.1.le)
        rw [sub_zero, abs_of_nonneg hz.1.le] at this
        have hFe : 0 ≤ F * e + dc := by positivity
        nlinarith [hz.2])
    rw [Real.norm_eq_abs] at this
    have := (le_abs_self _).trans this
    simpa using this
  have w0 := wt_le 0 le_rfl
  have w1 := wt_le 1 zero_le_one
  have hM : |(b - k₁) * ε - (k - k₁) * d - c * kp|
      ≤ b * (2 * (F * e + dc)) + k * (F * (2 / 7) * (1 + e) + 2 * dc)
        + kp * (F * e + dc) := by
    refine hrest.trans ?_
    rw [one_mul]
    have := mul_le_mul_of_nonneg_left d1 hk
    have := mul_le_mul_of_nonneg_left d2 hkp
    nlinarith
  -- the local balances at `x`
  have hloc := h.momentum_local hb.ne' hx0 (by linarith)
  have hHx := hμ x hx0
  unfold momFlux at hloc hHx
  -- the rest integrals
  have r1 := restW_int_abs_le (D := fun t => U t - c * H t) hF hD (u := x) (y := 1)
    (by linarith) zero_le_one
  have r2 := restW_int_abs_le (D := fun t => U t - c * H t) hF hD (u := x - 1) (y := 0)
    (by linarith) le_rfl
  rw [show x - 1 + 1 = x by ring] at r2
  simp only [mul_zero, Real.exp_zero, mul_one, show -(7 / 2 : ℝ) * 1 = -(7 / 2) by ring] at r1 r2
  have r3 : |∫ t in (0 : ℝ)..x, (U t - c * H t)| ≤ F * e + dc := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
      (f := fun t => U t - c * H t) (C := F * e + dc) (fun t ht => by
        rw [uIoc_of_le hx0] at ht
        rw [Real.norm_eq_abs]
        exact (hD t (by linarith [ht.1])).trans (wt_le t ht.1.le))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx0] at this
    have hFe : 0 ≤ F * e + dc := by positivity
    nlinarith
  have i1 : ∫ t in x..(x + 1), (U t - c * H t)
      = (∫ t in x..(x + 1), U t) - c * ∫ t in x..(x + 1), H t := by
    rw [integral_sub (hUc.intervalIntegrable _ _) ((hHc.intervalIntegrable _ _).const_mul c),
      intervalIntegral.integral_const_mul]
  have i2 : ∫ t in (x - 1)..x, (U t - c * H t)
      = (∫ t in (x - 1)..x, U t) - c * ∫ t in (x - 1)..x, H t := by
    rw [integral_sub (hUc.intervalIntegrable _ _) ((hHc.intervalIntegrable _ _).const_mul c),
      intervalIntegral.integral_const_mul]
  have i3 : ∫ t in (0 : ℝ)..x, (U t - c * H t)
      = (∫ t in (0 : ℝ)..x, U t) - c * ∫ t in (0 : ℝ)..x, H t := by
    rw [integral_sub (hUc.intervalIntegrable _ _) ((hHc.intervalIntegrable _ _).const_mul c),
      intervalIntegral.integral_const_mul]
  rw [i1] at r1
  rw [i2] at r2
  rw [i3] at r3
  have key : b * (U1 x - c * H1 x)
      = ((b - k₁) * ε - (k - k₁) * d - c * kp)
        + k * (((∫ t in x..(x + 1), U t) - c * ∫ t in x..(x + 1), H t)
          - ((∫ t in (x - 1)..x, U t) - c * ∫ t in (x - 1)..x, H t))
        - kp * ((∫ t in (0 : ℝ)..x, U t) - c * ∫ t in (0 : ℝ)..x, H t) := by
    rw [hloc]
    have := congrArg (fun z => c * z) hHx
    linear_combination (-1 : ℝ) * this
  rw [key]
  have t1 := abs_add_three ((b - k₁) * ε - (k - k₁) * d - c * kp)
    (k * (((∫ t in x..(x + 1), U t) - c * ∫ t in x..(x + 1), H t)
          - ((∫ t in (x - 1)..x, U t) - c * ∫ t in (x - 1)..x, H t)))
    (-(kp * ((∫ t in (0 : ℝ)..x, U t) - c * ∫ t in (0 : ℝ)..x, H t)))
  rw [← sub_eq_add_neg] at t1
  refine t1.trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hkp]
  have t2 := abs_sub ((∫ t in x..(x + 1), U t) - c * ∫ t in x..(x + 1), H t)
    ((∫ t in (x - 1)..x, U t) - c * ∫ t in (x - 1)..x, H t)
  have t3 := mul_le_mul_of_nonneg_left (t2.trans (add_le_add r1 r2)) hk
  have t4 := mul_le_mul_of_nonneg_left r3 hkp
  nlinarith

/-- A bound of the derivative of a function on `(0, X)` bounds its growth from `0`. -/
theorem slope_growth_le {G G' : ℝ → ℝ} (hc : Continuous G) (hd : ∀ x, x ≠ 0 → HasDerivAt G (G' x) x)
    {X M : ℝ} (hM : ∀ x, 0 < x → x < X → G' x ≤ M) {x : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ X) :
    G x ≤ G 0 + x * M := by
  rcases hx0.eq_or_lt with h0 | h0
  · subst h0; simp
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope G G' h0 hc.continuousOn
    (fun t ht => hd t (ne_of_gt ht.1))
  have hcM := hM c hc1.1 (lt_of_lt_of_le hc1.2 hxX)
  rw [hc2, sub_zero, div_le_iff₀ h0] at hcM
  linarith

/-- A function with positive derivative on `[0, X]` increases strictly from `0`. -/
theorem lt_of_pos_slope {G G' : ℝ → ℝ} (hd : ∀ x, HasDerivAt G (G' x) x) {X : ℝ}
    (hpos : ∀ x, 0 ≤ x → x ≤ X → 0 < G' x) {x : ℝ} (hx0 : 0 < x) (hxX : x ≤ X) :
    G 0 < G x := by
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope G G' hx0 hc.continuousOn
    (fun t _ => hd t)
  have := hpos c hc1.1.le (hc1.2.le.trans hxX)
  rw [hc2, sub_zero, lt_div_iff₀ hx0] at this
  linarith

variable {ξ₁ ζ₁ β : ℝ}

/-- **The slope of the harmonic crack at the tip**, from its explicit wave form behind the tip:
`H'(0) = -p + p ρ ξ₁ cos χ / (2 sin(ξ₁/2))` up to `k_p/k · β e^{0.158} / 2.592`. -/
theorem SupKData.harm_slope_tip (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ Real.pi) :
    |(U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re
        - (-(kp / (k - b)) + kp / (k - b) * waveRho k b kp ξ₁ ζ₁ β * ξ₁
            * Real.cos (waveChi k b kp ξ₁ ζ₁ β) / (2 * Real.sin (ξ₁ / 2)))|
      ≤ kp / k * (β * Real.exp 0.158) / 2.592 := by
  obtain ⟨α₁, h⟩ := S.wake_wave W
  obtain ⟨-, h1⟩ := h 0 le_rfl
  have hξ := S.kd.hξ
  have hsin : 0 < Real.sin (ξ₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  set w := Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ) with hw
  have hc : Up (LpS k b kp ξ₁ ζ₁ β) ((-ξ₁ : ℝ) : ℂ) = (starRingEnd ℂ) w := S.Up_neg_conj ξ₁
  rw [hc] at h1
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, Real.exp_zero] at h1
  have hre : (w + (starRingEnd ℂ) w) = ((2 * w.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [hre] at h1
  have hwre : w.re = ‖w‖ * Real.cos (waveChi k b kp ξ₁ ζ₁ β) := by
    unfold waveChi
    rw [← hw]
    nth_rewrite 1 [← Complex.norm_mul_cos_arg w]
    rfl
  have hD : 0 < 2 * b * ξ₁ - 2 * k * Real.sin ξ₁ := by linarith [S.kd.free_deriv]
  have hkb : 0 < k - b := by linarith [S.kd.hbk]
  have hkp := S.kd.hkp
  have hk := S.kd.hk
  have hR : ((((-(kp / (k - b)) : ℝ) : ℂ)
        + (kp : ℂ) * ξ₁ / ((2 * b * ξ₁ - 2 * k * Real.sin ξ₁ : ℝ) : ℂ) * ((2 * w.re : ℝ) : ℂ)))
      = (((-(kp / (k - b)) + kp * ξ₁ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) * (2 * w.re)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hR] at h1
  have h2 := (Complex.abs_re_le_norm _).trans h1
  rw [Complex.sub_re, Complex.ofReal_re] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 1
  rw [hwre]
  unfold waveRho
  rw [← hw]
  field_simp

set_option maxHeartbeats 4000000 in
/-- Near-tip bounds of the harmonic crack used for glue admissibility: the slope at the tip is
negative (at most `-p s0`) and the curvature on `(0, X)` is at most `p Bm / bL`. -/
theorem SupKData.glue_near_H (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm)
    (hkp : kp = 1 / 10 * k)
    {bL bU βL βU ξL ξU ρL ρU χL χU tL hrU X qB sL sU cU ea es s0 lX Bm : ℝ}
    (hb1 : bL * k ≤ b) (hb2 : b ≤ bU * k) (hbL : 0 < bL) (hbU : bU < 1)
    (hβ1 : βL ≤ β) (hβ2 : β ≤ βU) (hβL : 0 ≤ βL)
    (hξ1 : ξL ≤ ξ₁) (hξ2 : ξ₁ ≤ ξU) (hξU : ξU ^ 2 < 24)
    (hρ1 : ρL ≤ waveRho k b kp ξ₁ ζ₁ β) (hρ2 : waveRho k b kp ξ₁ ζ₁ β ≤ ρU)
    (hχ1 : χL ≤ waveChi k b kp ξ₁ ζ₁ β) (hχ2 : waveChi k b kp ξ₁ ζ₁ β ≤ χU) (hχL : 0 ≤ χL)
    (htip : tL * (kp / (k - b)) ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re)
    (hhr : harmR k kp β ≤ hrU * (kp / (k - b)))
    (hX0 : 0 < X) (hX1 : X ≤ 1)
    (hqB : (1 / (1 + βL / 8 + (βL / 8) ^ 2 / 2)) ^ 8 ≤ qB)
    (hsL : sL ≤ (χL + ξL * (1 - X)) - (χL + ξL * (1 - X)) ^ 3 / 6)
    (hsU : χU - χU ^ 3 / 6 + χU ^ 5 / 120 ≤ sU)
    (hcU : 1 - χL ^ 2 / 2 + χL ^ 4 / 24 ≤ cU)
    (hπ : χU + ξU ≤ 15707 / 10000) (htL : 0 < tL) (hρL : 0 ≤ ρL) (hξL : 0 ≤ ξL)
    (hea : ea = (1 / (1 - 233 / 10000)) * (1003 / 10000 + 2385 / 100000 * βU) * (10 * (1 - bL)))
    (hes : es = 1 / 10 * βU * (1 / (1 - 0.158)) / 2.592 * (10 * (1 - bL)))
    (hs0 : s0 = 1 - ρU * cU / (1 - ξU ^ 2 / 24) - es)
    (hlXe : lX = 1 - βU * X)
    (hBme : Bm = tL * (1 + lX * (qB - 21 / 10)) + 31 / 10 * ea + 1 - ρL / ξU * (sL - sU) + 2 * hrU)
    (hcU0 : 0 ≤ cU) (hsLU : sU ≤ sL) (hneg : 1 + lX * (qB - 21 / 10) ≤ 0) (hlX : 0 ≤ lX)
    (hBm : 0 ≤ Bm) :
    (U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re ≤ -(kp / (k - b) * s0) ∧
    ∀ t, 0 < t → t < X →
      stiffRhs k kp (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) t / b
        ≤ kp / (k - b) * Bm / bL := by
  have hk := S.kd.hk
  have hkb : 0 < k - b := by linarith [S.kd.hbk]
  have hb0 : 0 < b := S.kd.hb
  have hβ0 := S.hβ
  have hξ0 := S.kd.hξ
  have hkp0 : 0 < kp := S.kd.hkp
  obtain ⟨p, hpdef⟩ : ∃ p, p = kp / (k - b) := ⟨_, rfl⟩
  rw [← hpdef] at htip hhr
  have hp : 0 < p := by rw [hpdef]; exact div_pos hkp0 hkb
  have hpk : p * (k - b) = kp := by rw [hpdef]; field_simp
  have hpe : 1 ≤ p * (10 * (1 - bL)) := by
    have h1 : 10 * kp * (1 - bL) ≥ k - b := by rw [hkp]; nlinarith
    nlinarith
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ℝ, H = fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re := ⟨_, rfl⟩
  obtain ⟨H1, hH1def⟩ : ∃ H1 : ℝ → ℝ, H1 = fun t => (U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re := ⟨_, rfl⟩
  obtain ⟨hH', hH1c', hH2'⟩ := W.harm_regular
  have hH : ∀ x, HasDerivAt H (H1 x) x := fun x => by rw [hHdef, hH1def]; exact hH' x
  have hH1c : Continuous H1 := by rw [hH1def]; exact hH1c'
  have hH2 : ∀ x, x ∉ ({0} : Set ℝ) → HasDerivAt H1 (stiffRhs k kp H x / b) x := fun x hx => by
    rw [hHdef, hH1def]; exact hH2' x hx
  have hμ : ∀ x, 0 ≤ x → momFlux k kp b H H1 x = kp := fun x hx => by
    rw [hHdef, hH1def]; exact W.momFlux_harm hx
  -- the exponent `P` of the kernel factor
  obtain ⟨Pp, hPp⟩ : ∃ Pp, Pp = (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Real.exp Pp := ⟨_, rfl⟩
  have hPb := abs_le.mp S.ahead_P_sharp
  rw [← hPp] at hPb
  have hg0 : 0 < g := by rw [hg]; exact Real.exp_pos _
  have hgU : g ≤ 1 / (1 - 233 / 10000) := by
    have h1 : 1 - 233 / 10000 ≤ Real.exp (-Pp) := by
      have := Real.add_one_le_exp (-Pp); linarith [hPb.2]
    have h2 : g = 1 / Real.exp (-Pp) := by rw [hg, Real.exp_neg, one_div, inv_inv]
    rw [h2]; exact one_div_le_one_div_of_le (by norm_num) h1
  have htip0 : H 0 = β * g := by rw [hHdef, hg, hPp]; exact S.tip_exact W
  have hahead : ∀ η, 0 ≤ η → |H η - β * g * Real.exp (-β * η)| ≤ g * (0.1003 + 0.02385 * β) :=
    fun η hη => by rw [hHdef, hg, hPp]; exact S.ahead_exp_sharp W hη
  have herr : g * (0.1003 + 0.02385 * β) ≤ ea * p := by
    have h1 : 0.1003 + 0.02385 * β ≤ 1003 / 10000 + 2385 / 100000 * βU := by norm_num; linarith
    have h2 : g * (0.1003 + 0.02385 * β) ≤ (1 / (1 - 233 / 10000)) * (1003 / 10000 + 2385 / 100000 * βU) :=
      mul_le_mul hgU h1 (by positivity) (by norm_num)
    have h3 : 0 ≤ (1 / (1 - 233 / 10000)) * (1003 / 10000 + 2385 / 100000 * βU) := by
      have : 0 ≤ βU := by linarith
      positivity
    calc g * (0.1003 + 0.02385 * β) ≤ (1 / (1 - 233 / 10000)) * (1003 / 10000 + 2385 / 100000 * βU) * 1 := by linarith
      _ ≤ (1 / (1 - 233 / 10000)) * (1003 / 10000 + 2385 / 100000 * βU) * (p * (10 * (1 - bL))) :=
          mul_le_mul_of_nonneg_left hpe h3
      _ = ea * p := by rw [hea]; ring
  have hH0 : tL * p ≤ H 0 := by rw [hHdef]; exact htip
  have hH0g : H 0 = β * g := htip0
  have hπ2 : (15707 / 10000 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d4]
  -- (iv) the slope near the tip
  have hπξ : ξ₁ ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hχpi2 : waveChi k b kp ξ₁ ζ₁ β ≤ Real.pi / 2 := by linarith only [hχ2, hπ, hπ2, hξ0, hξ2]
  have hχ0 : 0 ≤ waveChi k b kp ξ₁ ζ₁ β := hχL.trans hχ1
  have hs2 : 0 < Real.sin (ξ₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_d4])
  have hs2u : 2 * Real.sin (ξ₁ / 2) ≤ ξU := by
    have := Real.sin_le (show 0 ≤ ξ₁ / 2 by linarith); linarith
  have hρ0 : 0 ≤ waveRho k b kp ξ₁ ζ₁ β := hρL.trans hρ1
  have hbLk : k ≤ b / bL := by rw [le_div_iff₀ hbL]; linarith
  have hkb1 : k / b ≤ 1 / bL := by
    rw [div_le_div_iff₀ hb0 hbL]; linarith
  -- the harmonic slope at the tip
  have hH10 : H1 0 ≤ -(p * s0) := by
    have t := abs_le.mp (S.harm_slope_tip W hπξ)
    rw [← hpdef] at t
    have hH1e : H1 0 = (U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re := by rw [hH1def]
    rw [← hH1e] at t
    -- cosine
    set c := Real.cos (waveChi k b kp ξ₁ ζ₁ β) with hc
    have hc0 : 0 ≤ c := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [hχ0, Real.pi_pos]) hχpi2
    have hcU' : c ≤ cU := by
      have a1 := Real.cos_le_cos_of_nonneg_of_le_pi hχL (by linarith) hχ1
      have a2 := cos_le_quartic hχL
      linarith only [a1, a2, hcU]
    -- the half-angle factor
    set ρ := waveRho k b kp ξ₁ ζ₁ β with hρ
    set s2 := Real.sin (ξ₁ / 2) with hs2d
    have hκ : 0 < 1 - ξU ^ 2 / 24 := by linarith
    have hs2l : ξ₁ * (1 - ξU ^ 2 / 24) ≤ 2 * s2 := by
      have a := sin_ge_cubic (show 0 ≤ ξ₁ / 2 by linarith)
      have hξsq : ξ₁ ^ 2 ≤ ξU ^ 2 := pow_le_pow_left₀ hξ0.le hξ2 2
      have : ξ₁ * (1 - ξU ^ 2 / 24) ≤ ξ₁ * (1 - ξ₁ ^ 2 / 24) :=
        mul_le_mul_of_nonneg_left (by linarith) hξ0.le
      linarith only [a, this]
    have hfac : ρ * ξ₁ * c / (2 * s2) ≤ ρU * cU / (1 - ξU ^ 2 / 24) := by
      rw [div_le_div_iff₀ (by linarith) hκ]
      have a := mul_le_mul_of_nonneg_left hs2l (mul_nonneg hρ0 hc0)
      have b1 : ρ * c ≤ ρU * cU := mul_le_mul hρ2 hcU' hc0 (hρ0.trans hρ2)
      have b2 := mul_le_mul_of_nonneg_right b1 (by linarith : 0 ≤ 2 * s2)
      calc ρ * ξ₁ * c * (1 - ξU ^ 2 / 24) = ρ * c * (ξ₁ * (1 - ξU ^ 2 / 24)) := by ring
        _ ≤ ρ * c * (2 * s2) := a
        _ ≤ ρU * cU * (2 * s2) := b2
    have hterm : p * ρ * ξ₁ * c / (2 * s2) ≤ p * (ρU * cU / (1 - ξU ^ 2 / 24)) := by
      have := mul_le_mul_of_nonneg_left hfac hp.le
      calc p * ρ * ξ₁ * c / (2 * s2) = p * (ρ * ξ₁ * c / (2 * s2)) := by ring
        _ ≤ _ := this
    have hexp : Real.exp 0.158 ≤ 1 / (1 - 0.158) := by
      have h1 : 1 - 0.158 ≤ Real.exp (-0.158) := by
        have := Real.add_one_le_exp (-0.158); linarith
      have h2 : Real.exp 0.158 = 1 / Real.exp (-0.158) := by
        rw [Real.exp_neg, one_div, inv_inv]
      rw [h2]; exact one_div_le_one_div_of_le (by norm_num) h1
    have hes' : kp / k * (β * Real.exp 0.158) / 2.592 ≤ es * p := by
      have e1 : kp / k = 1 / 10 := by rw [hkp]; field_simp
      rw [e1]
      have a : β * Real.exp 0.158 ≤ βU * (1 / (1 - 0.158)) :=
        mul_le_mul hβ2 hexp (Real.exp_pos _).le (by linarith)
      have h3 : 0 ≤ 1 / 10 * βU * (1 / (1 - 0.158)) / 2.592 := by
        have : 0 ≤ βU := by linarith
        positivity
      calc 1 / 10 * (β * Real.exp 0.158) / 2.592 ≤ 1 / 10 * (βU * (1 / (1 - 0.158))) / 2.592 := by
            gcongr
        _ = 1 / 10 * βU * (1 / (1 - 0.158)) / 2.592 * 1 := by ring
        _ ≤ 1 / 10 * βU * (1 / (1 - 0.158)) / 2.592 * (p * (10 * (1 - bL))) :=
            mul_le_mul_of_nonneg_left hpe h3
        _ = es * p := by rw [hes]; ring
    have e2 : p * ρ * ξ₁ * c / (2 * s2) = p * ρ * ξ₁ * Real.cos (waveChi k b kp ξ₁ ζ₁ β) / (2 * Real.sin (ξ₁ / 2)) := rfl
    have e3 : -(p * s0) = -p + p * (ρU * cU / (1 - ξU ^ 2 / 24)) + es * p := by rw [hs0]; ring
    rw [e3]
    linarith only [t.2, hterm, hes', e2]
  -- the curvature bound of the harmonic crack on `(0, X)`
  have hM : ∀ t, 0 < t → t < X → stiffRhs k kp H t / b ≤ p * Bm / bL := by
    intro t ht0 htX
    have hs : stiffRhs k kp H t = k * (H (t + 1) - 2 * H t + H (t - 1)) - kp * H t := by
      unfold stiffRhs; rw [if_pos (show t ∈ Ioi (0 : ℝ) from ht0)]
    have ha1 := abs_le.mp (hahead (t + 1) (by linarith only [ht0]))
    have ha0 := abs_le.mp (hahead t ht0.le)
    set u := Real.exp (-β * t) with hu
    set v := Real.exp (-β) with hv
    have euv : Real.exp (-β * (t + 1)) = u * v := by
      rw [hu, hv, ← Real.exp_add]; ring_nf
    rw [euv] at ha1
    have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg hβ0.le ht0.le; linarith only [this])
    have hu0 : 0 ≤ u := (Real.exp_pos _).le
    have hul : lX ≤ u := by
      have a := Real.add_one_le_exp (-β * t)
      have b1 : β * t ≤ βU * X := mul_le_mul hβ2 htX.le ht0.le (by linarith only [hβL, hβ1, hβ2])
      rw [hlXe]; linarith only [a, b1]
    have hvq : v ≤ qB := exp_le_of_neg 8 (by norm_num) hβL (by linarith only [hβ1]) hqB
    -- the wake behind the tip
    have hw := abs_le.mp (S.harm_wake_anchored W hπξ (s := t - 1) (by linarith only [htX, hX1]))
    rw [← hpdef] at hw
    have hH0e : H 0 = (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re := by rw [hHdef]
    have hHte : H (t - 1) = (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (t - 1)).re := by rw [hHdef]
    rw [← hH0e, ← hHte] at hw
    set ρ := waveRho k b kp ξ₁ ζ₁ β with hρ
    set χ := waveChi k b kp ξ₁ ζ₁ β with hχ
    set s2 := Real.sin (ξ₁ / 2) with hs2d
    have hhr0 : 0 ≤ harmR k kp β := by unfold harmR; positivity
    have hR : harmR k kp β * (1 + Real.exp (3 * (t - 1))) ≤ 2 * hrU * p := by
      have : Real.exp (3 * (t - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [htX, hX1])
      have a := mul_le_mul_of_nonneg_left this hhr0
      linarith only [a, hhr, show harmR k kp β * (1 + Real.exp (3 * (t - 1))) = harmR k kp β + harmR k kp β * Real.exp (3 * (t - 1)) by ring]
    -- the sine difference
    have hy0 : 0 ≤ χL + ξL * (1 - X) := by have := mul_nonneg hξL (by linarith only [hX1] : 0 ≤ 1 - X); linarith only [this, hχL]
    have hsin1 : sL ≤ Real.sin (χ - ξ₁ * (t - 1)) := by
      have a := sin_ge_cubic hy0
      have m1 : ξL * (1 - X) ≤ ξ₁ * (1 - t) := mul_le_mul hξ1 (by linarith only [htX]) (by linarith only [hX1]) hξ0.le
      have m2 : ξ₁ * (1 - t) ≤ ξU := by have := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 by linarith only [ht0]) hξ0.le; linarith only [this, hξ2]
      have b1 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := χL + ξL * (1 - X)) (y := χ - ξ₁ * (t - 1))
        (by linarith only [Real.pi_gt_d4, hy0]) (by linarith only [hχ2, m2, hπ, hπ2]) (by linarith only [hχ1, m1])
      linarith only [a, b1, hsL]
    have hsin2 : Real.sin χ ≤ sU := by
      have b1 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := χ) (y := χU)
        (by linarith only [Real.pi_gt_d4, hχ0]) (by linarith only [hπ, hπ2, hξ0, hξ2]) hχ2
      have a := sin_le_quintic (show 0 ≤ χU by linarith only [hχL, hχ1, hχ2])
      linarith only [b1, a, hsU]
    have hΔ : sL - sU ≤ Real.sin (χ - ξ₁ * (t - 1)) - Real.sin χ := by linarith only [hsin1, hsin2]
    have hA0 : 0 ≤ p * ρL / ξU := by
      have : 0 < ξU := by linarith only [hξ0, hξ2]
      have : 0 ≤ ρL := hρL
      positivity
    have hA : p * ρL / ξU ≤ p * ρ / (2 * s2) := by
      have hξU0 : 0 < ξU := by linarith only [hξ0, hξ2]
      rw [div_le_div_iff₀ hξU0 (by linarith only [hs2])]
      have := mul_le_mul hρ1 hs2u (by linarith only [hs2]) hρ0
      have := mul_le_mul_of_nonneg_left this hp.le
      have e1 : p * ρL * (2 * s2) = p * (ρL * (2 * s2)) := by ring
      have e2 : p * ρ * ξU = p * (ρ * ξU) := by ring
      linarith only [this, e1, e2]
    have hAΔ : p * ρL / ξU * (sL - sU) ≤ p * ρ / (2 * s2) * (Real.sin (χ - ξ₁ * (t - 1)) - Real.sin χ) :=
      mul_le_mul hA hΔ (by linarith only [hsLU]) (hA0.trans hA)
    have ew : p * ρ / (2 * s2) * (Real.sin (χ - ξ₁ * (t - 1)) - Real.sin χ)
        = p * ρ / (2 * s2) * (Real.sin (χ - ξ₁ * (t - 1)) - Real.sin χ) := rfl
    have hHm1 : H (t - 1) ≤ β * g + p * (1 - t) - p * ρL / ξU * (sL - sU) + 2 * hrU * p := by
      have e : H 0 - p * (t - 1) = β * g + p * (1 - t) := by rw [hH0g]; ring
      linarith only [hw.2, hR, hAΔ, e]
    -- assemble
    have hw0 : qB - 21 / 10 < 0 := by
      by_contra hc
      have : 0 ≤ lX * (qB - 21 / 10) := mul_nonneg hlX (not_lt.mp hc)
      linarith only [this, hneg]
    have m1 : u * (v - 21 / 10) ≤ lX * (qB - 21 / 10) := by
      have a : u * (v - 21 / 10) ≤ u * (qB - 21 / 10) := mul_le_mul_of_nonneg_left (by linarith only [hvq]) hu0
      have b1 : u * (qB - 21 / 10) ≤ lX * (qB - 21 / 10) := mul_le_mul_of_nonpos_right hul hw0.le
      linarith only [a, b1]
    have hbg : tL * p ≤ β * g := by rw [← hH0g]; exact hH0
    have m2 : β * g * (u * (v - 21 / 10) + 1) ≤ tL * p * (lX * (qB - 21 / 10) + 1) := by
      have a := mul_le_mul_of_nonneg_left (show u * (v - 21 / 10) + 1 ≤ lX * (qB - 21 / 10) + 1 by linarith only [m1])
        (by positivity : 0 ≤ β * g)
      have b1 := mul_le_mul_of_nonpos_right hbg (show lX * (qB - 21 / 10) + 1 ≤ 0 by linarith only [hneg])
      linarith only [a, b1]
    have hS : stiffRhs k kp H t ≤ k * (p * Bm) := by
      rw [hs, hkp]
      have hea' : g * (0.1003 + 0.02385 * β) ≤ ea * p := herr
      have e1 : H (t + 1) ≤ β * g * (u * v) + ea * p := by linarith only [ha1.2, hea']
      have e2 : β * g * u - ea * p ≤ H t := by linarith only [ha0.1, hea']
      have key : H (t + 1) - 2 * H t + H (t - 1) - 1 / 10 * H t
          ≤ β * g * (u * (v - 21 / 10) + 1) + 31 / 10 * (ea * p) + p * (1 - t)
            - p * ρL / ξU * (sL - sU) + 2 * hrU * p := by
        have e3 : β * g * (u * (v - 21 / 10) + 1) = β * g * (u * v) - 21 / 10 * (β * g * u) + β * g := by ring
        linarith only [e1, e2, hHm1, e3]
      have key2 : H (t + 1) - 2 * H t + H (t - 1) - 1 / 10 * H t ≤ p * Bm := by
        have e4 : p * Bm = tL * p * (lX * (qB - 21 / 10) + 1) + 31 / 10 * (ea * p) + p
            - p * ρL / ξU * (sL - sU) + 2 * hrU * p := by rw [hBme]; ring
        have : p * (1 - t) ≤ p := by have := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 by linarith only [ht0]) hp.le; linarith only [this]
        linarith only [key, m2, e4, this]
      have := mul_le_mul_of_nonneg_left key2 hk.le
      have e5 : k * (H (t + 1) - 2 * H t + H (t - 1) - 1 / 10 * H t)
          = k * (H (t + 1) - 2 * H t + H (t - 1)) - 1 / 10 * k * H t := by ring
      linarith only [this, e5]
    have hpB : 0 ≤ p * Bm := mul_nonneg hp.le hBm
    rw [div_le_div_iff₀ hb0 hbL]
    have := mul_le_mul_of_nonneg_left hS hbL.le
    have h2 : bL * (k * (p * Bm)) ≤ b * (p * Bm) := by
      have := mul_le_mul_of_nonneg_right hb1 hpB
      linarith only [this, show bL * (k * (p * Bm)) = bL * k * (p * Bm) by ring]
    linarith only [this, h2, show stiffRhs k kp H t * bL = bL * stiffRhs k kp H t by ring]
  have hH10e : (U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re = H1 0 := by rw [hH1def]
  refine ⟨by rw [hH10e, ← hpdef]; exact hH10, fun t h0 h1 => ?_⟩
  rw [← hHdef, ← hpdef]; exact hM t h0 h1

set_option maxHeartbeats 6000000 in
/-- **Glue admissibility of the constructed crack.**  The solution `U` is the multiple `cT` of
the harmonic crack `H` up to the rest `restW`; with box bounds of the parameters and three
numeric conditions (`C1`: pointwise upper side, `C2`: pointwise lower side from `X` on, `C3`:
slope near the tip) the tip value is negative and every glue spring ahead of the tip is
stretched less than the tip spring. -/
theorem SupKData.glue_admissible (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm)
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2) (hd : 0 < d)
    (hkp : kp = 1 / 10 * k) {cT Fn dn : ℝ}
    (hrest : restP U (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) cT ηs (Fn * d) (dn * d))
    (hdn : 0 ≤ dn)
    {bL bU βL βU ξL ξU ρL ρU χL χU tL rL rU hrU X qX qB sL sU cU : ℝ}
    (hb1 : bL * k ≤ b) (hb2 : b ≤ bU * k) (hbL : 0 < bL) (hbU : bU < 1)
    (hβ1 : βL ≤ β) (hβ2 : β ≤ βU) (hβL : 0 ≤ βL)
    (hξ1 : ξL ≤ ξ₁) (hξ2 : ξ₁ ≤ ξU) (hξU : ξU ^ 2 < 24)
    (hρ1 : ρL ≤ waveRho k b kp ξ₁ ζ₁ β) (hρ2 : waveRho k b kp ξ₁ ζ₁ β ≤ ρU)
    (hχ1 : χL ≤ waveChi k b kp ξ₁ ζ₁ β) (hχ2 : waveChi k b kp ξ₁ ζ₁ β ≤ χU) (hχL : 0 ≤ χL)
    (htip : tL * (kp / (k - b)) ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re)
    (hr1 : rL * d ≤ -cT * (kp / (k - b))) (hr2 : -cT * (kp / (k - b)) ≤ rU * d)
    (hhr : harmR k kp β ≤ hrU * (kp / (k - b)))
    (hX0 : 0 < X) (hX1 : X ≤ 1)
    (hqX : (1 / (1 + βL * X / 8 + (βL * X / 8) ^ 2 / 2)) ^ 8 ≤ qX)
    (hqB : (1 / (1 + βL / 8 + (βL / 8) ^ 2 / 2)) ^ 8 ≤ qB)
    (hsL : sL ≤ (χL + ξL * (1 - X)) - (χL + ξL * (1 - X)) ^ 3 / 6)
    (hsU : χU - χU ^ 3 / 6 + χU ^ 5 / 120 ≤ sU)
    (hcU : 1 - χL ^ 2 / 2 + χL ^ 4 / 24 ≤ cU)
    (hπ : χU + ξU ≤ 15707 / 10000) (hrL : 0 < rL) (htL : 0 < tL) (hρL : 0 ≤ ρL) (hξL : 0 ≤ ξL) :
    let ea := (1 / (1 - 233 / 10000)) * (1003 / 10000 + 2385 / 100000 * βU) * (10 * (1 - bL))
    let es := 1 / 10 * βU * (1 / (1 - 0.158)) / 2.592 * (10 * (1 - bL))
    let d0 := Fn * (302 / 10000) + dn
    let s0 := 1 - ρU * cU / (1 - ξU ^ 2 / 24) - es
    let lX := 1 - βU * X
    let Bm := tL * (1 + lX * (qB - 21 / 10)) + 31 / 10 * ea + 1 - ρL / ξU * (sL - sU) + 2 * hrU
    let Er := 2 * (Fn * (302 / 10000) + dn) + 2 / bL * (Fn * (2 / 7) * (1 + 302 / 10000) + 2 * dn)
      + 2 / 10 / bL * (Fn * (302 / 10000) + dn)
    0 ≤ Fn → 0 ≤ cU → sU ≤ sL → 1 + lX * (qB - 21 / 10) ≤ 0 →
    0 ≤ lX → 0 ≤ Bm → 0 ≤ tL * (1 - qX) - ea → 0 ≤ s0 - X * Bm / bL →
    rU * ea + 2 * d0 < rL * tL →
    2 * d0 < rL * (tL * (1 - qX) - ea) →
    Er < rL * (s0 - X * Bm / bL) →
    U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0 := by
  intro ea es d0 s0 lX Bm Er hFn hcU0 hsLU hneg hlX hBm hC2a hC3a C1 C2 C3
  have hea : ea = (1 / (1 - 233 / 10000)) * (1003 / 10000 + 2385 / 100000 * βU) * (10 * (1 - bL)) := rfl
  have hes : es = 1 / 10 * βU * (1 / (1 - 0.158)) / 2.592 * (10 * (1 - bL)) := rfl
  have hd0e : d0 = Fn * (302 / 10000) + dn := rfl
  have hs0 : s0 = 1 - ρU * cU / (1 - ξU ^ 2 / 24) - es := rfl
  have hlXe : lX = 1 - βU * X := rfl
  have hBme : Bm = tL * (1 + lX * (qB - 21 / 10)) + 31 / 10 * ea + 1 - ρL / ξU * (sL - sU) + 2 * hrU := rfl
  have hEre : Er = 2 * (Fn * (302 / 10000) + dn) + 2 / bL * (Fn * (2 / 7) * (1 + 302 / 10000) + 2 * dn)
      + 2 / 10 / bL * (Fn * (302 / 10000) + dn) := rfl
  clear_value ea es d0 s0 lX Bm Er
  have hk := S.kd.hk
  have hkb : 0 < k - b := by linarith [S.kd.hbk]
  have hb0 : 0 < b := S.kd.hb
  have hβ0 := S.hβ
  have hξ0 := S.kd.hξ
  have hkp0 : 0 < kp := S.kd.hkp
  obtain ⟨p, hpdef⟩ : ∃ p, p = kp / (k - b) := ⟨_, rfl⟩
  rw [← hpdef] at htip hr1 hr2 hhr
  have hp : 0 < p := by rw [hpdef]; exact div_pos hkp0 hkb
  have hpk : p * (k - b) = kp := by rw [hpdef]; field_simp
  have hpe : 1 ≤ p * (10 * (1 - bL)) := by
    have h1 : 10 * kp * (1 - bL) ≥ k - b := by rw [hkp]; nlinarith
    nlinarith
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ℝ, H = fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re := ⟨_, rfl⟩
  obtain ⟨H1, hH1def⟩ : ∃ H1 : ℝ → ℝ, H1 = fun t => (U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re := ⟨_, rfl⟩
  rw [← hHdef] at hrest
  obtain ⟨hH', hH1c', hH2'⟩ := W.harm_regular
  have hH : ∀ x, HasDerivAt H (H1 x) x := fun x => by rw [hHdef, hH1def]; exact hH' x
  have hH1c : Continuous H1 := by rw [hH1def]; exact hH1c'
  have hH2 : ∀ x, x ∉ ({0} : Set ℝ) → HasDerivAt H1 (stiffRhs k kp H x / b) x := fun x hx => by
    rw [hHdef, hH1def]; exact hH2' x hx
  have hμ : ∀ x, 0 ≤ x → momFlux k kp b H H1 x = kp := fun x hx => by
    rw [hHdef, hH1def]; exact W.momFlux_harm hx
  -- the exponent `P` of the kernel factor
  obtain ⟨Pp, hPp⟩ : ∃ Pp, Pp = (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Real.exp Pp := ⟨_, rfl⟩
  have hPb := abs_le.mp S.ahead_P_sharp
  rw [← hPp] at hPb
  have hg0 : 0 < g := by rw [hg]; exact Real.exp_pos _
  have hgU : g ≤ 1 / (1 - 233 / 10000) := by
    have h1 : 1 - 233 / 10000 ≤ Real.exp (-Pp) := by
      have := Real.add_one_le_exp (-Pp); linarith [hPb.2]
    have h2 : g = 1 / Real.exp (-Pp) := by rw [hg, Real.exp_neg, one_div, inv_inv]
    rw [h2]; exact one_div_le_one_div_of_le (by norm_num) h1
  have htip0 : H 0 = β * g := by rw [hHdef, hg, hPp]; exact S.tip_exact W
  have hahead : ∀ η, 0 ≤ η → |H η - β * g * Real.exp (-β * η)| ≤ g * (0.1003 + 0.02385 * β) :=
    fun η hη => by rw [hHdef, hg, hPp]; exact S.ahead_exp_sharp W hη
  have herr : g * (0.1003 + 0.02385 * β) ≤ ea * p := by
    have h1 : 0.1003 + 0.02385 * β ≤ 1003 / 10000 + 2385 / 100000 * βU := by norm_num; linarith
    have h2 : g * (0.1003 + 0.02385 * β) ≤ (1 / (1 - 233 / 10000)) * (1003 / 10000 + 2385 / 100000 * βU) :=
      mul_le_mul hgU h1 (by positivity) (by norm_num)
    have h3 : 0 ≤ (1 / (1 - 233 / 10000)) * (1003 / 10000 + 2385 / 100000 * βU) := by
      have : 0 ≤ βU := by linarith
      positivity
    calc g * (0.1003 + 0.02385 * β) ≤ (1 / (1 - 233 / 10000)) * (1003 / 10000 + 2385 / 100000 * βU) * 1 := by linarith
      _ ≤ (1 / (1 - 233 / 10000)) * (1003 / 10000 + 2385 / 100000 * βU) * (p * (10 * (1 - bL))) :=
          mul_le_mul_of_nonneg_left hpe h3
      _ = ea * p := by rw [hea]; ring
  have hea0 : 0 ≤ ea := by
    have : 0 ≤ βU := by linarith
    have : bL ≤ bU := le_of_mul_le_mul_right (hb1.trans hb2) hk
    have : 0 ≤ 1 - bL := by linarith
    rw [hea]; positivity
  -- the rest
  obtain ⟨-, hD⟩ := hrest
  have he35 := exp_neg_seven_half_le
  have hD0 : ∀ t, 0 ≤ t → |U t - cT * H t| ≤ d0 * d := fun t ht => by
    have h1 := (hD t (by linarith)).trans (restW_le (y := 1) (by positivity) (by linarith))
    rw [show -(7 / 2 : ℝ) * 1 = -(7 / 2) by ring] at h1
    have h2 := mul_le_mul_of_nonneg_left he35 (by positivity : 0 ≤ Fn * d)
    have e : d0 * d = Fn * d * (302 / 10000) + dn * d := by rw [hd0e]; ring
    rw [e]; norm_num at h2 ⊢; linarith
  -- the multiple
  have hcT : cT < 0 := by
    by_contra hc
    have hc' : 0 ≤ cT := le_of_not_gt hc
    have : -cT * p ≤ 0 := by have := mul_nonneg hc' hp.le; linarith
    have : 0 < rL * d := mul_pos hrL hd
    linarith
  have hrh : rL * d ≤ -cT * p := hr1
  have hcT0 : 0 < -cT := by linarith
  have hd0 : 0 ≤ d0 := by rw [hd0e]; positivity
  have hH0 : tL * p ≤ H 0 := by rw [hHdef]; exact htip
  have hH0g : H 0 = β * g := htip0
  have hπ2 : (15707 / 10000 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d4]
  -- (i) the tip value
  have i1 : cT * H 0 ≤ -(rL * tL * d) := by
    have a := mul_le_mul_of_nonneg_left hH0 hcT0.le
    have b2 := mul_le_mul_of_nonneg_left hrh htL.le
    calc cT * H 0 = -((-cT) * H 0) := by ring
      _ ≤ -((-cT) * (tL * p)) := neg_le_neg a
      _ = -(tL * (-cT * p)) := by ring
      _ ≤ -(tL * (rL * d)) := neg_le_neg b2
      _ = -(rL * tL * d) := by ring
  have hU0 := abs_le.mp (hD0 0 le_rfl)
  have mU0 : rL * tL * d - d0 * d ≤ -U 0 := by linarith [hU0.2]
  have C1d := mul_lt_mul_of_pos_right C1 hd
  have C2d := mul_lt_mul_of_pos_right C2 hd
  have C3d := mul_lt_mul_of_pos_right C3 hd
  have hd0d : 0 ≤ d0 * d := mul_nonneg hd0 hd.le
  have hea_d : 0 ≤ rU * ea * d := by
    have : 0 ≤ rU * d := by
      have := mul_pos hrL hd
      have : 0 ≤ -cT * p := by have := mul_pos hcT0 hp; linarith
      linarith
    have := mul_nonneg hea0 this
    linarith [show rU * ea * d = ea * (rU * d) by ring]
  have hU0neg : U 0 < 0 := by
    have : (rU * ea + 2 * d0) * d = rU * ea * d + 2 * (d0 * d) := by ring
    linarith [hU0.2]
  obtain ⟨hH10', hM'⟩ := S.glue_near_H W hkp hb1 hb2 hbL hbU hβ1 hβ2 hβL hξ1 hξ2 hξU hρ1 hρ2
    hχ1 hχ2 hχL (by rw [hpdef] at htip; exact htip) (by rw [hpdef] at hhr; exact hhr) hX0 hX1 hqB hsL hsU hcU hπ htL hρL hξL
    hea hes hs0 hlXe hBme hcU0 hsLU hneg hlX hBm
  have hH10 : H1 0 ≤ -(p * s0) := by rw [hH1def, hpdef]; exact hH10'
  have hM : ∀ t, 0 < t → t < X → stiffRhs k kp H t / b ≤ p * Bm / bL := by
    intro t h0 h1; rw [hHdef, hpdef]; exact hM' t h0 h1
  have hbLk : k ≤ b / bL := by rw [le_div_iff₀ hbL]; linarith
  have hslope : ∀ x, 0 ≤ x → x ≤ X → 0 < U1 x := by
    intro x hx0 hxX
    have fl := abs_le.mp (h.glue_flux hb0 hk.le hkp0.le hηs hH hH1c
      (by positivity : 0 ≤ Fn * d) (by positivity : 0 ≤ dn * d) hμ hD hx0 (hxX.trans hX1))
    have he0 : 0 ≤ Real.exp (-(7 / 2)) := (Real.exp_pos _).le
    have hErr : 2 * b * (Fn * d * Real.exp (-(7 / 2)) + dn * d)
        + 2 * k * (Fn * d * (2 / 7) * (1 + Real.exp (-(7 / 2))) + 2 * (dn * d))
        + 2 * kp * (Fn * d * Real.exp (-(7 / 2)) + dn * d) ≤ b * (Er * d) := by
      have A1 : Fn * d * Real.exp (-(7 / 2)) + dn * d ≤ (Fn * (302 / 10000) + dn) * d := by
        have := mul_le_mul_of_nonneg_left he35 (by positivity : 0 ≤ Fn * d)
        norm_num at this ⊢; nlinarith
      have A2 : Fn * d * (2 / 7) * (1 + Real.exp (-(7 / 2))) + 2 * (dn * d)
          ≤ (Fn * (2 / 7) * (1 + 302 / 10000) + 2 * dn) * d := by
        have := mul_le_mul_of_nonneg_left he35 (by positivity : 0 ≤ Fn * d * (2 / 7))
        norm_num at this ⊢; nlinarith
      have A1p : 0 ≤ (Fn * (302 / 10000) + dn) * d := by positivity
      have A2p : 0 ≤ (Fn * (2 / 7) * (1 + 302 / 10000) + 2 * dn) * d := by positivity
      have k1 := mul_le_mul_of_nonneg_right hbLk A2p
      have k2 := mul_le_mul_of_nonneg_right hbLk A1p
      have eE : b * (Er * d) = 2 * b * ((Fn * (302 / 10000) + dn) * d)
          + 2 * (b / bL * ((Fn * (2 / 7) * (1 + 302 / 10000) + 2 * dn) * d))
          + 2 / 10 * (b / bL * ((Fn * (302 / 10000) + dn) * d)) := by
        rw [hEre]; field_simp
      rw [hkp, eE]
      have t1 := mul_le_mul_of_nonneg_left A1 (by linarith : 0 ≤ 2 * b)
      have t2 := mul_le_mul_of_nonneg_left A2 (by linarith : 0 ≤ 2 * k)
      have t3 := mul_le_mul_of_nonneg_left A1 (by linarith : 0 ≤ 2 * (1 / 10 * k))
      linarith only [t1, t2, t3, k1, k2]
    have hgrow := slope_growth_le hH1c (fun t ht => hH2 t (by simpa using ht)) hM hx0 hxX
    have hpB : 0 ≤ p * Bm / bL := by have := mul_nonneg hp.le hBm; positivity
    have hgx : x * (p * Bm / bL) ≤ X * (p * Bm / bL) := mul_le_mul_of_nonneg_right hxX hpB
    have hH1x : p * (s0 - X * Bm / bL) ≤ -H1 x := by
      have e : p * (s0 - X * Bm / bL) = p * s0 - X * (p * Bm / bL) := by ring
      linarith only [hgrow, hH10, hgx, e]
    have a := mul_le_mul_of_nonneg_left hH1x hcT0.le
    have b2 := mul_le_mul_of_nonneg_right hrh hC3a
    have hU1 : b * (U1 x - cT * H1 x) ≥ -(b * (Er * d)) := by linarith only [fl.1, hErr]
    have hU1' : U1 x - cT * H1 x ≥ -(Er * d) := by
      have : b * (U1 x - cT * H1 x + Er * d) ≥ 0 := by linarith only [hU1]
      have := nonneg_of_mul_nonneg_right (by linarith only [this] : 0 ≤ b * (U1 x - cT * H1 x + Er * d)) hb0
      linarith
    have e1 : cT * H1 x = (-cT) * (-H1 x) := by ring
    have e2 : (-cT) * (p * (s0 - X * Bm / bL)) = (-cT * p) * (s0 - X * Bm / bL) := by ring
    have e3 : Er * d < rL * (s0 - X * Bm / bL) * d := C3d
    have e4 : rL * (s0 - X * Bm / bL) * d = rL * d * (s0 - X * Bm / bL) := by ring
    linarith only [hU1', a, b2, e1, e2, e3, e4]
  refine ⟨hU0neg, fun η hη => ?_⟩
  -- (ii) the upper side
  have hUη := abs_le.mp (hD0 η hη.le)
  have ii : U η ≤ rU * ea * d + d0 * d := by
    have ha := abs_le.mp (hahead η hη.le)
    have hpos : 0 ≤ β * g * Real.exp (-β * η) := by positivity
    have hm : -H η ≤ ea * p := by linarith [ha.1]
    have a := mul_le_mul_of_nonneg_left hm hcT0.le
    have b2 : ea * (-cT * p) ≤ ea * (rU * d) := mul_le_mul_of_nonneg_left hr2 hea0
    have e1 : cT * H η = (-cT) * (-H η) := by ring
    have e2 : (-cT) * (ea * p) = ea * (-cT * p) := by ring
    have e3 : ea * (rU * d) = rU * ea * d := by ring
    linarith [hUη.2]
  have hup : U η < -U 0 := by
    have : (rU * ea + 2 * d0) * d = rU * ea * d + 2 * (d0 * d) := by ring
    linarith
  -- (iii)/(iv) the lower side
  have hlow : U 0 < U η := by
    rcases le_or_gt X η with hXη | hηX
    · -- pointwise
      have ha := abs_le.mp (hahead η hη.le)
      have hq : Real.exp (-β * η) ≤ qX := by
        refine exp_le_of_neg 8 (by norm_num) (by positivity) ?_ hqX
        have : βL * X ≤ β * η := mul_le_mul hβ1 hXη hX0.le hβ0.le
        linarith
      have hq1 : 0 ≤ 1 - qX := by
        by_contra hc
        have : tL * (1 - qX) < 0 := mul_neg_of_pos_of_neg htL (by linarith)
        linarith
      have hHη : H η ≤ β * g * qX + ea * p := by
        have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ β * g)
        linarith [ha.2]
      have hdiff : p * (tL * (1 - qX) - ea) ≤ H 0 - H η := by
        have := mul_le_mul_of_nonneg_right hH0 hq1
        rw [hH0g] at this
        have e : p * (tL * (1 - qX) - ea) = tL * p * (1 - qX) - ea * p := by ring
        have e5 : β * g * (1 - qX) = β * g - β * g * qX := by ring
        rw [hH0g, e]
        linarith only [this, hHη, e5]
      have a := mul_le_mul_of_nonneg_left hdiff hcT0.le
      have b2 := mul_le_mul_of_nonneg_right hrh hC2a
      have e1 : U η - U 0 = (-cT) * (H 0 - H η) + ((U η - cT * H η) - (U 0 - cT * H 0)) := by ring
      have e2 : (-cT) * (p * (tL * (1 - qX) - ea)) = (-cT * p) * (tL * (1 - qX) - ea) := by ring
      have e3 : rL * (tL * (1 - qX) - ea) * d = rL * d * (tL * (1 - qX) - ea) := by ring
      have e4 : 2 * d0 * d = 2 * (d0 * d) := by ring
      linarith only [hUη.1, hU0.2, a, b2, e1, e2, e3, e4, C2d]
    · -- near the tip: positive slope
      exact lt_of_pos_slope h.deriv hslope hη hηX.le
  rw [abs_lt]
  exact ⟨by linarith only [hlow], hup⟩

end LatticeFracture

/-
# The free-body cut: deviation from the wave form, and the reduction to the two ends

`SupKData.cut_dev`: the deviation term `Ψl` of `SupKData.cut_wave` from two pointwise bounds of the
harmonic crack against its continued wave form ahead of the tip (`-εL p ≤ H - w` on `[0, 17/10]`,
`H - w ≤ εU p` on `[0, 7/10]`) and the tip value.  The resulting bound is a concave function of the
position of the cut, and so is the wave term (`trig_comb_concave`); hence the condition of the cut
only has to be checked at the two ends of the spacing (`SupKData.cut_ends`).
-/
import LatticeFracture.Analytic.CutWave

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

variable {k k₁ b kp ξ₁ ζ₁ β ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

theorem integral_ge_const {f : ℝ → ℝ} (hf : Continuous f) {u v c : ℝ} (huv : u ≤ v)
    (h : ∀ x, u ≤ x → x ≤ v → c ≤ f x) : c * (v - u) ≤ ∫ x in u..v, f x := by
  have m := intervalIntegral.integral_mono_on (μ := volume) huv
    (continuous_const (y := c).intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    (fun x hx => h x hx.1 hx.2)
  rw [intervalIntegral.integral_const] at m
  refine le_trans (le_of_eq ?_) m
  simp only [smul_eq_mul]; ring

theorem integral_le_const {f : ℝ → ℝ} (hf : Continuous f) {u v c : ℝ} (huv : u ≤ v)
    (h : ∀ x, u ≤ x → x ≤ v → f x ≤ c) : ∫ x in u..v, f x ≤ c * (v - u) := by
  have m := intervalIntegral.integral_mono_on (μ := volume) huv
    (hf.intervalIntegrable _ _) (continuous_const (y := c).intervalIntegrable _ _)
    (fun x hx => h x hx.1 hx.2)
  rw [intervalIntegral.integral_const] at m
  refine le_trans m (le_of_eq ?_)
  simp only [smul_eq_mul]; ring

set_option maxHeartbeats 1600000 in
/-- **The deviation term of the cut** from pointwise bounds ahead of the tip. -/
theorem SupKData.cut_dev (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ π)
    {s εL εU tu hr : ℝ} (hs : s + 1 ≤ 7 / 10)
    (hP1 : ∀ x, 0 ≤ x → x ≤ 17 / 10 → -εL * (kp / (k - b))
      ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re - cutWv k b kp ξ₁ ζ₁ β σ x)
    (hP2 : ∀ x, 0 ≤ x → x ≤ 7 / 10 →
      (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re - cutWv k b kp ξ₁ ζ₁ β σ x ≤ εU * (kp / (k - b)))
    (htu : (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re ≤ tu * (kp / (k - b)))
    (hhr : harmR k kp β ≤ hr * (kp / (k - b))) (hεL : 0 ≤ εL) (hεU : 0 ≤ εU) :
    (-εL * max (s + 2) 0 - (2 * εU + kp / k * tu - εL) * max (s + 1) 0 - 6 * hr) * (kp / (k - b))
      ≤ (∫ x in (s + 1)..(s + 2), ((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re
            - cutWv k b kp ξ₁ ζ₁ β σ x))
        - 2 * (∫ x in s..(s + 1), ((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re
            - cutWv k b kp ξ₁ ζ₁ β σ x))
        - kp / k * ∫ x in s..(s + 1),
            (if x ∈ Ioi (0 : ℝ) then (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re else 0) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hp : 0 < kp / (k - b) := div_pos hkp (by linarith [S.kd.hbk])
  have hq : 0 < kp / k := div_pos hkp hk
  have hR := S.harmR_nonneg
  have hhr0 : 0 ≤ hr := nonneg_of_mul_nonneg_left (hR.trans hhr) hp
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re := ⟨_, rfl⟩
  have hHc : Continuous H := by
    rw [hH]; exact Complex.continuous_re.comp W.UcF_continuous
  obtain ⟨w, hwd⟩ : ∃ w : ℝ → ℝ, w = cutWv k b kp ξ₁ ζ₁ β σ := ⟨_, rfl⟩
  have hwc : Continuous w := by rw [hwd]; exact cutWv_continuous
  have hHx : ∀ x, (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re = H x := fun x => by rw [hH]
  simp only [hHx, ← hwd] at hP1 hP2 htu ⊢
  obtain ⟨p, hpd⟩ : ∃ p : ℝ, p = kp / (k - b) := ⟨_, rfl⟩
  rw [← hpd] at hP1 hP2 htu hhr hp ⊢
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = kp / k := ⟨_, rfl⟩
  rw [← hqd] at hq ⊢
  have hEc : Continuous fun x => H x - w x := hHc.sub hwc
  have hE : ∀ x, x ≤ 0 → |H x - w x| ≤ 2 * (hr * p) := by
    intro x hx
    have key := S.harm_wake_anchored W hπ hx
    have e3 : exp (3 * x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    rw [hH, hwd, hpd]
    unfold cutWv
    refine key.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + exp (3 * x) ≤ 2 by linarith) hR]
  have hE1 : ∀ x, x ≤ 0 → -(2 * (hr * p)) ≤ H x - w x := fun x hx => (abs_le.mp (hE x hx)).1
  have hE2 : ∀ x, x ≤ 0 → H x - w x ≤ 2 * (hr * p) := fun x hx => (abs_le.mp (hE x hx)).2
  have hhp : 0 ≤ hr * p := mul_nonneg hhr0 hp.le
  have ii : ∀ u v : ℝ, IntervalIntegrable (fun x => H x - w x) volume u v :=
    fun u v => hEc.intervalIntegrable u v
  have ig : ∀ u v : ℝ,
      IntervalIntegrable (fun x => if x ∈ Ioi (0 : ℝ) then H x else 0) volume u v :=
    fun u v => intervalIntegrable_ite hHc measurableSet_Ioi u v
  have hH0 : ∀ x, 0 ≤ x → H x ≤ tu * p := by
    intro x hx
    have := W.re_UcF_ahead_le S.hβ (fun x => (S.Up_re' x).1) (fun x => (S.Up_re' x).2) hx
    rw [hHx, hHx] at this
    exact ((le_abs_self _).trans this).trans htu
  have htp : 0 ≤ tu * p := by
    have := W.re_UcF_ahead_le S.hβ (fun x => (S.Up_re' x).1) (fun x => (S.Up_re' x).2)
      (le_refl (0 : ℝ))
    rw [hHx] at this
    exact ((abs_nonneg _).trans this).trans htu
  -- the glue vanishes behind the tip
  have gl0 : ∀ u v : ℝ, u ≤ v → v ≤ 0 →
      ∫ x in u..v, (if x ∈ Ioi (0 : ℝ) then H x else 0) = 0 := by
    intro u v huv hv
    rw [← intervalIntegral.integral_zero (a := u) (b := v) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le huv] at hx
    have : x ∉ Ioi (0 : ℝ) := fun hh => by
      have : (0 : ℝ) < x := hh
      linarith [hx.2]
    simp [this]
  have glp : ∀ u v : ℝ, u ≤ v → 0 ≤ u →
      ∫ x in u..v, (if x ∈ Ioi (0 : ℝ) then H x else 0) ≤ tu * p * (v - u) := by
    intro u v huv hu
    have m := intervalIntegral.integral_mono_on (μ := volume) huv (ig u v)
      (continuous_const (y := tu * p).intervalIntegrable _ _)
      (fun x hx => by
        show (if x ∈ Ioi (0 : ℝ) then H x else 0) ≤ tu * p
        split_ifs
        · exact hH0 x (hu.trans hx.1)
        · exact htp)
    rw [intervalIntegral.integral_const] at m
    refine le_trans m (le_of_eq ?_)
    simp only [smul_eq_mul]; ring
  rcases le_total (s + 1) 0 with hz | hz
  · -- the cut and the spacing to its left are behind the tip
    rw [max_eq_right hz, mul_zero, sub_zero, gl0 s (s + 1) (by linarith) hz, mul_zero, sub_zero]
    have B2 : ∫ x in s..(s + 1), (H x - w x) ≤ 2 * (hr * p) := by
      have := integral_le_const hEc (u := s) (v := s + 1) (by linarith)
        (fun x _ hx => hE2 x (by linarith))
      linarith
    rcases le_total (s + 2) 0 with hy | hy
    · rw [max_eq_right hy, mul_zero]
      have B1 := integral_ge_const hEc (u := s + 1) (v := s + 2) (by linarith)
        (fun x _ hx => hE1 x (by linarith))
      nlinarith
    · rw [max_eq_left hy]
      have sp := intervalIntegral.integral_add_adjacent_intervals (ii (s + 1) 0) (ii 0 (s + 2))
      have B1a := integral_ge_const hEc (u := s + 1) (v := 0) hz (fun x _ hx => hE1 x hx)
      have B1b := integral_ge_const hEc (u := 0) (v := s + 2) hy
        (fun x hx0 hx => hP1 x hx0 (by linarith))
      have hl : -(s + 1) ≤ 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hl hhp]
  · -- the cut is ahead of the tip
    rw [max_eq_left hz, max_eq_left (by linarith : (0 : ℝ) ≤ s + 2)]
    have B1 := integral_ge_const hEc (u := s + 1) (v := s + 2) (by linarith)
      (fun x hx0 hx => hP1 x (by linarith) (by linarith))
    have sp := intervalIntegral.integral_add_adjacent_intervals (ii s 0) (ii 0 (s + 1))
    have B2a := integral_le_const hEc (u := s) (v := 0) (by linarith) (fun x _ hx => hE2 x hx)
    have B2b := integral_le_const hEc (u := 0) (v := s + 1) hz
      (fun x hx0 hx => hP2 x hx0 (by linarith))
    have spg := intervalIntegral.integral_add_adjacent_intervals (ig s 0) (ig 0 (s + 1))
    have G1 := gl0 s 0 (by linarith) le_rfl
    have G2 := glp 0 (s + 1) hz le_rfl
    have hl : -s ≤ 1 := by linarith
    have a1 := mul_le_mul_of_nonneg_left hl hhp
    have a2 := mul_le_mul_of_nonneg_left G2 hq.le
    have e1 : ∫ x in s..(s + 1), (H x - w x) ≤ 2 * (hr * p) + εU * p * (s + 1) := by
      rw [← sp]; nlinarith
    have e2 : q * ∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then H x else 0)
        ≤ q * (tu * p * (s + 1)) := by
      rw [← spg, G1, zero_add]; linarith
    have e3 : -εL * p ≤ ∫ x in (s + 1)..(s + 2), (H x - w x) := by linarith
    nlinarith

theorem half_le_sin {u : ℝ} (h1 : π / 6 ≤ u) (h2 : u ≤ 5 * π / 6) : 1 / 2 ≤ sin u := by
  have hpi := pi_pos
  rcases le_total u (π / 2) with c | c
  · rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) c h1
  · rw [← sin_pi_div_six, ← sin_pi_sub u]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- **Concavity of the wave term of the cut** along the spacing. -/
theorem trig_comb_concave (θ ξ : ℝ)
    (hpos : ∀ τ, 0 ≤ τ → τ ≤ 1 → 0 ≤ 2 * sin (θ - ξ * τ) - sin (θ - ξ - ξ * τ)) {τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (1 - τ) * (2 * sin θ - sin (θ - ξ)) + τ * (2 * sin (θ - ξ) - sin (θ - ξ - ξ))
      ≤ 2 * sin (θ - ξ * τ) - sin (θ - ξ - ξ * τ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun τ => 2 * sin (θ - ξ * τ) - sin (θ - ξ - ξ * τ) :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
      g = fun τ => -(2 * ξ) * cos (θ - ξ * τ) + ξ * cos (θ - ξ - ξ * τ) := ⟨_, rfl⟩
  have l1 : ∀ x : ℝ, HasDerivAt (fun τ : ℝ => θ - ξ * τ) (-ξ) x := fun x => by
    have := ((hasDerivAt_id x).const_mul ξ).const_sub θ
    simpa using this
  have l2 : ∀ x : ℝ, HasDerivAt (fun τ : ℝ => θ - ξ - ξ * τ) (-ξ) x := fun x => by
    have := ((hasDerivAt_id x).const_mul ξ).const_sub (θ - ξ)
    simpa using this
  have hd1 : ∀ x, HasDerivAt f (g x) x := by
    intro x
    rw [hf, hg]
    have := ((l1 x).sin.const_mul 2).sub (l2 x).sin
    convert this using 1
    ring
  have hd2 : ∀ x, HasDerivAt g (-(ξ ^ 2) * f x) x := by
    intro x
    rw [hf, hg]
    have := ((l1 x).cos.const_mul (-(2 * ξ))).add ((l2 x).cos.const_mul ξ)
    convert this using 1
    ring
  have hdf : deriv f = g := funext fun x => (hd1 x).deriv
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
  have conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) f := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) hfc.continuousOn
      (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt)
      (fun x _ => by rw [hdf]; exact (hd2 x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [interior_Icc] at hx
    show deriv (deriv f) x ≤ 0
    rw [hdf, (hd2 x).deriv]
    have := hpos x hx.1.le hx.2.le
    have h2 : 0 ≤ f x := by rw [hf]; exact this
    nlinarith [sq_nonneg ξ, mul_nonneg (sq_nonneg ξ) h2]
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key := conc.2 m0 m1 (show (0 : ℝ) ≤ 1 - τ by linarith) h0 (by ring)
  rw [hf] at key
  simp only [smul_eq_mul, mul_zero, sub_zero, mul_one, zero_add] at key
  exact key

set_option maxHeartbeats 1600000 in
/-- **The free-body cut reduced to the two ends of the spacing.** -/
theorem SupKData.cut_ends (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ π)
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs + 3 ≤ 7 / 10)
    {cT F dc wL Rm ψ εL εU tu hr : ℝ}
    (hrest : restP U (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) cT ηs F dc)
    (hdc : 0 ≤ dc)
    (hw : ∀ t, ηs ≤ t → t ≤ ηs + 1 → wL ≤ U (t + 1) - U t)
    (hRm : Rm = -cT * (kp / (k - b))) (hRm0 : 0 ≤ Rm)
    (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    (hph1 : π / 6 ≤ ψ - 2 * ξ₁) (hph2 : ψ - ξ₁ ≤ 5 * π / 6)
    (hP1 : ∀ x, 0 ≤ x → x ≤ 17 / 10 → -εL * (kp / (k - b))
      ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re - cutWv k b kp ξ₁ ζ₁ β σ x)
    (hP2 : ∀ x, 0 ≤ x → x ≤ 7 / 10 →
      (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) x).re - cutWv k b kp ξ₁ ζ₁ β σ x ≤ εU * (kp / (k - b)))
    (htu : (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re ≤ tu * (kp / (k - b)))
    (hhr : harmR k kp β ≤ hr * (kp / (k - b))) (hεL : 0 ≤ εL) (hεU : 0 ≤ εU)
    (hκ : εL ≤ 2 * εU + kp / k * tu)
    (hN0 : (Rm - wL)
        - Rm * (waveRho k b kp ξ₁ ζ₁ β / ξ₁) * (sin (ψ - ξ₁) - sin (ψ - 2 * ξ₁))
        + Rm * (εL * max (ηs + 3) 0 + (2 * εU + kp / k * tu - εL) * max (ηs + 2) 0 + 8 * hr)
        + (7 / 8 * F + 4 * dc) + kp / k * (2 / 7 * F + dc) ≤ 0)
    (hN1 : -(Rm * (waveRho k b kp ξ₁ ζ₁ β / ξ₁)
          * (2 * sin (ψ - 2 * ξ₁) - sin (ψ - 3 * ξ₁) - sin (ψ - ξ₁)))
        + Rm * (εL * max (ηs + 4) 0 + (2 * εU + kp / k * tu - εL) * max (ηs + 3) 0 + 8 * hr)
        + (7 / 8 * F + 4 * dc) + kp / k * (2 / 7 * F + dc) ≤ 0) :
    ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0 := by
  intro s h1 h2
  have hξ := S.kd.hξ
  have hρ0 := S.waveRho_nonneg hπ
  have hpi := pi_pos
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = s - ηs - 1 := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; linarith
  have hτ1 : τ ≤ 1 := by rw [hτ]; linarith
  have hs : s = ηs + 1 + τ := by rw [hτ]; ring
  have dev := S.cut_dev W hπ (s := s) (by linarith) hP1 hP2 htu hhr hεL hεU
  refine S.cut_wave W hπ h (by linarith) hrest hdc h1 h2 hw hRm hRm0 hψ hhr dev ?_
  -- concavity of the wave term
  have conc := trig_comb_concave (ψ - ξ₁) ξ₁ (fun t ht0 ht1 => by
    have a1 : π / 6 ≤ ψ - ξ₁ - ξ₁ * t := by nlinarith [mul_le_mul_of_nonneg_left ht1 hξ.le]
    have a2 : ψ - ξ₁ - ξ₁ * t ≤ 5 * π / 6 := by nlinarith [mul_nonneg hξ.le ht0]
    have := half_le_sin a1 a2
    have := sin_le_one (ψ - ξ₁ - ξ₁ - ξ₁ * t)
    linarith) hτ0 hτ1
  rw [show ψ - ξ₁ - ξ₁ = ψ - 2 * ξ₁ by ring, show ψ - 2 * ξ₁ - ξ₁ = ψ - 3 * ξ₁ by ring] at conc
  rw [show ψ - ξ₁ * (s - ηs) = ψ - ξ₁ - ξ₁ * τ by rw [hτ]; ring,
    show ψ - ξ₁ * (s - ηs + 1) = ψ - 2 * ξ₁ - ξ₁ * τ by rw [hτ]; ring,
    show ηs + 2 - s = 1 - τ by rw [hτ]; ring]
  -- convexity of the deviation term
  obtain ⟨M2, hM2⟩ : ∃ M : ℝ, M = max (ηs + 2) 0 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M : ℝ, M = max (ηs + 3) 0 := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M : ℝ, M = max (ηs + 4) 0 := ⟨_, rfl⟩
  rw [← hM2, ← hM3] at hN0
  rw [← hM3, ← hM4] at hN1
  have b2 : ηs + 2 ≤ M2 ∧ 0 ≤ M2 := by rw [hM2]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  have b3 : ηs + 3 ≤ M3 ∧ 0 ≤ M3 := by rw [hM3]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  have b4 : ηs + 4 ≤ M4 ∧ 0 ≤ M4 := by rw [hM4]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  have hτ' : 0 ≤ 1 - τ := by linarith
  have m1 : max (s + 1) 0 ≤ (1 - τ) * M2 + τ * M3 := by
    refine max_le ?_ (add_nonneg (mul_nonneg hτ' b2.2) (mul_nonneg hτ0 b3.2))
    have := mul_le_mul_of_nonneg_left b2.1 hτ'
    have := mul_le_mul_of_nonneg_left b3.1 hτ0
    rw [hs]; nlinarith
  have m2 : max (s + 2) 0 ≤ (1 - τ) * M3 + τ * M4 := by
    refine max_le ?_ (add_nonneg (mul_nonneg hτ' b3.2) (mul_nonneg hτ0 b4.2))
    have := mul_le_mul_of_nonneg_left b3.1 hτ'
    have := mul_le_mul_of_nonneg_left b4.1 hτ0
    rw [hs]; nlinarith
  obtain ⟨A1, hA1⟩ : ∃ A : ℝ, A = max (s + 1) 0 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : ℝ, A = max (s + 2) 0 := ⟨_, rfl⟩
  rw [← hA1] at m1
  rw [← hA2] at m2
  rw [← hA1, ← hA2]
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = 2 * εU + kp / k * tu - εL := ⟨_, rfl⟩
  rw [← hκd] at hN0 hN1 ⊢
  have hκ0 : 0 ≤ κ := by rw [hκd]; linarith
  obtain ⟨R0, hR0⟩ : ∃ R : ℝ, R = (7 / 8 * F + 4 * dc) + kp / k * (2 / 7 * F + dc) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Rm * (waveRho k b kp ξ₁ ζ₁ β / ξ₁) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; exact mul_nonneg hRm0 (div_nonneg hρ0 hξ.le)
  rw [← hG] at hN0 hN1 ⊢
  obtain ⟨S1, hS1⟩ : ∃ x : ℝ, x = sin (ψ - ξ₁) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ x : ℝ, x = sin (ψ - 2 * ξ₁) := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ x : ℝ, x = sin (ψ - 3 * ξ₁) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = 2 * sin (ψ - ξ₁ - ξ₁ * τ) - sin (ψ - 2 * ξ₁ - ξ₁ * τ) :=
    ⟨_, rfl⟩
  rw [← hS1, ← hS2, ← hS3, ← hY] at conc
  rw [← hS1, ← hS2] at hN0
  rw [← hS1, ← hS2, ← hS3] at hN1
  rw [← hS1, ← hY]
  have c1 := mul_le_mul_of_nonneg_left conc hG0
  have c2 := mul_le_mul_of_nonneg_left m1 (mul_nonneg hRm0 hκ0)
  have c3 := mul_le_mul_of_nonneg_left m2 (mul_nonneg hRm0 hεL)
  have n0 := mul_le_mul_of_nonneg_left hN0 hτ'
  have n1 := mul_le_mul_of_nonneg_left hN1 hτ0
  linarith

end LatticeFracture

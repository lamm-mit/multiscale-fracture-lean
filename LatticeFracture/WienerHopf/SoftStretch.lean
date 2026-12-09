/-
# Explicit bound on every bond stretch of the steady crack, for soft glue

For `k_p ≤ k/1000` and every speed between half the sound speed and the sound speed, every
bond of the steady crack is stretched by at most `|ε| (1 + M)`, where `ε` is the strain
emitted behind the tip and `M = stretchExcess` is explicit and tends to zero with `k_p/k`.
Consequently the crack whose bonds all stay below `d_on` exists up to an explicit tip
stretch, which matches the speed limit `subdon_speed_limit` up to the factor `(1 + M)`.
-/
import LatticeFracture.WienerHopf.VelocityIntegral
import LatticeFracture.WienerHopf.SoftResistance
import LatticeFracture.Fracture.SpeedLimit

open Complex MeasureTheory Set Filter Topology

namespace LatticeFracture

set_option maxHeartbeats 1600000 in
theorem stretch_arith {k kp kb ξ₁ β sb e π' I q1 q2 Q0 P0 : ℝ} (hk : 0 < k) (hkp : 0 < kp)
    (hkb0 : 0 < kb) (hξ0 : 0 < ξ₁) (hβ : 0 < β) (hsb : 0 ≤ sb) (he0 : 0 < e)
    (he : e ≤ 1.6488) (hπ : 3.14 ≤ π') (hξ : 12 * kb ≤ k * ξ₁ ^ 2) (hkb : kb ≤ k)
    (hP0 : P0 = kb / ξ₁ ^ 2) (hQ0 : Q0 = kp / P0)
    (hq1 : q1 ≤ kp * β * e / (ξ₁ * (0.01969 * k))) (hq2 : q2 ≤ kp * β * e / (ξ₁ * (0.01969 * k)))
    (hI : I ≤ 12 * (1 / ξ₁ ^ 2 * (kp * (2 * (20.75 * (kp / k)) / (0.01969 * k)))
              + 1 / ξ₁ ^ 2 * (kp * e * sb / (0.01969 * k * ξ₁)))
        + 24 * (1 / (2 * ξ₁ ^ 2) * (kp * e * (2 * (20.75 * (kp / k)) / (0.01969 * k))))
        + 9 * (1 / ξ₁ ^ 2 * (kp * β * (48 / 47 * k / 360) / (0.01969 * k * P0))
              + 1 / ξ₁ ^ 2 * (kp * β * e * (8.5 * (48 / 47 * k / 360) / ((0.01969 * k) ^ 2 * ξ₁))
                  + kp * β * e / (ξ₁ * (0.01969 * k))))
        + 4 / 9 * (kp * β * e * 20 / k + Q0 * β / ξ₁ ^ 2)
        + π' * (1.12 / ξ₁ ^ 2 * q1 + 1.12 / ξ₁ ^ 2 * q2)) :
    1 / (2 * π') * I + (Q0 / ξ₁ ^ 2 + (q1 + q2) / (2 * ξ₁ ^ 2))
      ≤ kp / kb * (1 + (889 * (kp / k) + 13.34 * (sb / ξ₁) + 37.05 * (β / ξ₁) + 2.62 * β)) := by
  have hπ0 : 0 < π' := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = kp / (ξ₁ ^ 2 * k) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = kp / k := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = kp / kb := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t : ℝ, t = sb / ξ₁ := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t : ℝ, t = β / ξ₁ := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hε0 : 0 < ε := by rw [hε]; positivity
  have ht10 : 0 ≤ t1 := by rw [ht1]; positivity
  have ht20 : 0 < t2 := by rw [ht2]; positivity
  have huε : u ≤ ε / 12 := by
    rw [hu, hε, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hκε : κ ≤ ε := by
    rw [hκ, hε]; exact div_le_div_of_nonneg_left hkp.le hkb0 hkb
  have hq : kp * β * e / (ξ₁ * (0.01969 * k)) = ξ₁ ^ 2 * (u * (e * t2)) / 0.01969 := by
    rw [hu, ht2]; field_simp
  rw [hq] at hq1 hq2
  have hQ : Q0 / ξ₁ ^ 2 = ε := by rw [hQ0, hP0, hε]; field_simp
  have e1 : 1 / ξ₁ ^ 2 * (kp * (2 * (20.75 * (kp / k)) / (0.01969 * k)))
      = u * κ * (41.5 / 0.01969) := by rw [hu, hκ]; field_simp; norm_num
  have e2 : 1 / ξ₁ ^ 2 * (kp * e * sb / (0.01969 * k * ξ₁)) = u * (e * t1) / 0.01969 := by
    rw [hu, ht1]; field_simp
  have e3 : 1 / (2 * ξ₁ ^ 2) * (kp * e * (2 * (20.75 * (kp / k)) / (0.01969 * k)))
      = u * (e * κ) * (20.75 / 0.01969) := by rw [hu, hκ]; field_simp
  have e4 : 1 / ξ₁ ^ 2 * (kp * β * (48 / 47 * k / 360) / (0.01969 * k * P0))
      = ε * β * (48 / 47 / 360 / 0.01969) := by rw [hP0, hε]; field_simp
  have e5 : 1 / ξ₁ ^ 2 * (kp * β * e * (8.5 * (48 / 47 * k / 360) / ((0.01969 * k) ^ 2 * ξ₁))
      + kp * β * e / (ξ₁ * (0.01969 * k)))
      = u * (e * t2) * (8.5 * (48 / 47 / 360) / 0.01969 ^ 2 + 1 / 0.01969) := by
    rw [hu, ht2]; field_simp
  have e6 : kp * β * e * 20 / k + Q0 * β / ξ₁ ^ 2 = 20 * (e * β * κ) + ε * β := by
    rw [← hQ, hκ]; field_simp
  rw [e1, e2, e3, e4, e5, e6] at hI
  have m1 : u * κ ≤ ε * κ / 12 := by
    have := mul_le_mul_of_nonneg_right huε hκ0.le; linarith
  have m2 : u * (e * κ) ≤ 1.6488 * (ε * κ) / 12 := by
    have : u * (e * κ) ≤ ε / 12 * (1.6488 * κ) :=
      mul_le_mul huε (mul_le_mul_of_nonneg_right he hκ0.le) (by positivity) (by positivity)
    linarith
  have m3 : u * (e * t1) ≤ 1.6488 * (ε * t1) / 12 := by
    have : u * (e * t1) ≤ ε / 12 * (1.6488 * t1) :=
      mul_le_mul huε (mul_le_mul_of_nonneg_right he ht10) (by positivity) (by positivity)
    linarith
  have m4 : u * (e * t2) ≤ 1.6488 * (ε * t2) / 12 := by
    have : u * (e * t2) ≤ ε / 12 * (1.6488 * t2) :=
      mul_le_mul huε (mul_le_mul_of_nonneg_right he ht20.le) (by positivity) (by positivity)
    linarith
  have m5 : e * β * κ ≤ 1.6488 * (ε * β) := by
    have : e * β * κ ≤ 1.6488 * β * ε :=
      mul_le_mul (mul_le_mul_of_nonneg_right he hβ.le) hκε hκ0.le (by positivity)
    linarith
  have hw1 : 1.12 / ξ₁ ^ 2 * q1 ≤ 1.12 * (u * (e * t2)) / 0.01969 := by
    have := mul_le_mul_of_nonneg_left hq1 (by positivity : (0 : ℝ) ≤ 1.12 / ξ₁ ^ 2)
    refine this.trans (le_of_eq ?_); field_simp
  have hw2 : 1.12 / ξ₁ ^ 2 * q2 ≤ 1.12 * (u * (e * t2)) / 0.01969 := by
    have := mul_le_mul_of_nonneg_left hq2 (by positivity : (0 : ℝ) ≤ 1.12 / ξ₁ ^ 2)
    refine this.trans (le_of_eq ?_); field_simp
  have hw3 : (q1 + q2) / (2 * ξ₁ ^ 2) ≤ (u * (e * t2)) / 0.01969 := by
    rw [div_le_iff₀ (by positivity)]
    have : (u * (e * t2)) / 0.01969 * (2 * ξ₁ ^ 2) = 2 * (ξ₁ ^ 2 * (u * (e * t2)) / 0.01969) := by
      ring
    rw [this]; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 12 * (u * κ * (41.5 / 0.01969) + u * (e * t1) / 0.01969)
      + 24 * (u * (e * κ) * (20.75 / 0.01969))
      + 9 * (ε * β * (48 / 47 / 360 / 0.01969)
        + u * (e * t2) * (8.5 * (48 / 47 / 360) / 0.01969 ^ 2 + 1 / 0.01969))
      + 4 / 9 * (20 * (e * β * κ) + ε * β) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hSb : S ≤ 6.28 * (ε * (888.99 * κ + 13.335 * t1 + 22.25 * t2 + 2.612 * β)) := by
    rw [hS]
    have hεκ : 0 ≤ ε * κ := by positivity
    have hεt1 : 0 ≤ ε * t1 := by positivity
    have hεt2 : 0 ≤ ε * t2 := by positivity
    have hεβ : 0 ≤ ε * β := by positivity
    have hX1 : 0 ≤ u * κ := by positivity
    have hX2 : 0 ≤ u * (e * κ) := by positivity
    have hX3 : 0 ≤ u * (e * t1) := by positivity
    have hX4 : 0 ≤ u * (e * t2) := by positivity
    have hX5 : 0 ≤ e * β * κ := by positivity
    generalize u * κ = X1 at *
    generalize u * (e * κ) = X2 at *
    generalize u * (e * t1) = X3 at *
    generalize u * (e * t2) = X4 at *
    generalize e * β * κ = X5 at *
    have er : 6.28 * (ε * (888.99 * κ + 13.335 * t1 + 22.25 * t2 + 2.612 * β))
        = 6.28 * (888.99 * (ε * κ) + 13.335 * (ε * t1) + 22.25 * (ε * t2) + 2.612 * (ε * β)) := by
      ring
    rw [er]
    generalize ε * κ = Y1 at *
    generalize ε * t1 = Y2 at *
    generalize ε * t2 = Y3 at *
    generalize ε * β = Y4 at *
    norm_num
    linarith
  have hIS : I ≤ S + π' * (2.24 * (u * (e * t2)) / 0.01969) := by
    rw [hS]
    have := mul_le_mul_of_nonneg_left (add_le_add hw1 hw2) hπ0.le
    have e8 : π' * (1.12 * (u * (e * t2)) / 0.01969 + 1.12 * (u * (e * t2)) / 0.01969)
        = π' * (2.24 * (u * (e * t2)) / 0.01969) := by ring
    rw [e8] at this
    exact hI.trans (add_le_add le_rfl this)
  have h2π : 1 / (2 * π') * S ≤ 1 / 6.28 * S :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) (by linarith)) hS0
  have hI2 : 1 / (2 * π') * I ≤ 1 / 6.28 * S + 1.12 * (u * (e * t2)) / 0.01969 := by
    have h := mul_le_mul_of_nonneg_left hIS (by positivity : (0 : ℝ) ≤ 1 / (2 * π'))
    have e7 : 1 / (2 * π') * (S + π' * (2.24 * (u * (e * t2)) / 0.01969))
        = 1 / (2 * π') * S + 1.12 * (u * (e * t2)) / 0.01969 := by field_simp; ring
    rw [e7] at h; linarith
  rw [hQ, ← hκ, ← ht1, ← ht2, ← hε]
  have er : ε * (1 + (889 * κ + 13.34 * t1 + 37.05 * t2 + 2.62 * β))
      = ε + 889 * (ε * κ) + 13.34 * (ε * t1) + 37.05 * (ε * t2) + 2.62 * (ε * β) := by ring
  have er2 : 6.28 * (ε * (888.99 * κ + 13.335 * t1 + 22.25 * t2 + 2.612 * β))
      = 6.28 * (888.99 * (ε * κ) + 13.335 * (ε * t1) + 22.25 * (ε * t2) + 2.612 * (ε * β)) := by
    ring
  rw [er]
  rw [er2] at hSb
  have hY1 : 0 ≤ ε * κ := by positivity
  have hY2 : 0 ≤ ε * t1 := by positivity
  have hY3 : 0 ≤ ε * t2 := by positivity
  have hY4 : 0 ≤ ε * β := by positivity
  generalize u * (e * t2) = X4 at *
  generalize ε * κ = Y1 at *
  generalize ε * t1 = Y2 at *
  generalize ε * t2 = Y3 at *
  generalize ε * β = Y4 at *
  generalize (q1 + q2) / (2 * ξ₁ ^ 2) = W at *
  generalize 1 / (2 * π') * I = J at *
  norm_num at hI2 hw3 m4 ⊢
  linarith

theorem exp_half_le : Real.exp (1 / 2) ≤ 1.6488 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  by_contra hc
  have hc' : 1.6488 < Real.exp (1 / 2) := not_le.mp hc
  nlinarith

section soft

variable {k b kp ξ₁ ζ₁ β : ℝ} (S : SoftData k b kp ξ₁ ζ₁ β) (hK : 1000 * kp ≤ k)
include S hK

/-- Hölder continuity of `log` of the plus factor on the real axis. -/
theorem SoftData.lap_holder {A σ₀ c : ℝ} (St : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c) (x y : ℝ) :
    ‖lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x - lap (lamF (ellF k b kp ξ₁ ζ₁ β)) y‖
      ≤ 20.75 * (kp / k) * Real.sqrt |x - y| := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hP := S.lam0_le hK
  have hA2 := (S.norm_A2 hK).2
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = kp / k := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκd]; positivity
  rw [← hκd] at hP hA2 ⊢
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ellF k b kp ξ₁ ζ₁ β (x : ℂ))
      ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) x := by
    intro x
    have e : (fun x : ℝ => ellF k b kp ξ₁ ζ₁ β (x : ℂ))
        = fun x : ℝ => ((ellR k kp ξ₁ ζ₁ β x : ℝ) : ℂ) := funext (S.ellF_real hK)
    rw [e]; exact (S.ellR_hasDerivAt hK x).ofReal_comp
  have hgc : Continuous fun x : ℝ => ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) :=
    continuous_ofReal.comp (S.ellR1_continuous hK)
  have hgi : Integrable fun x : ℝ => ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) :=
    (S.ellR1_integrable hK).ofReal
  have e2 : (fun x : ℝ => ‖((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ)‖ ^ 2)
      = fun x => ellR1 k kp ξ₁ ζ₁ β x ^ 2 := by
    funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hQ2 : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ)‖ ^ 2
      ≤ (5.85 * κ) ^ 2 := by
    rw [e2]
    refine inv_two_pi_mul_le hA2 (by positivity) ?_
    nlinarith [sq_nonneg κ]
  obtain ⟨hi, he⟩ := lamF_weighted_L2 St.hσ St.ell_diff St.ell_bdd hg hgc hgi
  have hcont := lamF_continuous St.hσ.le St.ell_diff St.ell_bdd
  have hL1 := (lamF_L1_bound St.hσ St.ell_diff St.ell_bdd hg hgc hgi (S := 1) one_pos
    (by positivity : (0 : ℝ) < 5.85 * κ) hP hQ2).1
  have hfi : IntegrableOn (lamF (ellF k b kp ξ₁ ζ₁ β)) (Ioi 0) :=
    (integrable_norm_iff hcont.aestronglyMeasurable).mp hL1
  have hle : ∫ s in Ioi (0 : ℝ), (s * ‖lamF (ellF k b kp ξ₁ ζ₁ β) s‖) ^ 2 ≤ (5.85 * κ) ^ 2 :=
    calc ∫ s in Ioi (0 : ℝ), (s * ‖lamF (ellF k b kp ξ₁ ζ₁ β) s‖) ^ 2
        ≤ ∫ s : ℝ, (s * ‖lamF (ellF k b kp ξ₁ ζ₁ β) s‖) ^ 2 :=
          setIntegral_le_integral hi (Eventually.of_forall fun s => by positivity)
      _ = _ := he
      _ ≤ (5.85 * κ) ^ 2 := hQ2
  have h := LatticeFracture.lap_holder hcont hfi (by positivity : (0 : ℝ) < 5.85 * κ)
    hi.integrableOn hle x y
  have hsπ : Real.sqrt Real.pi ≤ 1.7725 := by
    rw [show (1.7725 : ℝ) = Real.sqrt (1.7725 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by have := Real.pi_lt_d4; norm_num; linarith)
  have hs0 := Real.sqrt_nonneg |x - y|
  have hsπ0 := Real.sqrt_nonneg Real.pi
  refine h.trans ?_
  have : 2 * Real.sqrt Real.pi * (5.85 * κ) ≤ 20.75 * κ := by nlinarith
  exact mul_le_mul_of_nonneg_right this hs0

/-- The real-axis data of the soft-glue kernel. -/
theorem SoftData.realAxis {A σ₀ c : ℝ} (St : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c) :
    RealAxisData k b kp ξ₁ β (20.75 * (kp / k)) (0.01969 * k) (48 / 47 * k / 360)
      (LpW k b kp ξ₁ ζ₁ β) (fun x : ℝ => lap (lamF (ellF k b kp ξ₁ ζ₁ β)) (x : ℂ))
      (fun x : ℝ => Phi0 k (ξ₁ ^ 2) (x ^ 2)) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hξ := S.kd.hξ
  have hb4 := S.hb4
  exact
    { hk := hk
      hkp := hkp
      hβ := S.hβ
      hξ := hξ
      hξ4 := by
        have := S.xi_sq_le
        by_contra hc
        have hc' : 4 < ξ₁ := not_le.mp hc
        nlinarith
      hHc := by positivity
      hPm := by positivity
      hP1 := by positivity
      Up_eq := fun x => by
        beta_reduce
        rw [Complex.ofReal_zero]
        exact St.Up_real x
      H4_eq := fun x => S.kd.H4_eq x
      L_le := fun x => S.lap_le hK St x
      hol := fun x y => S.lap_holder hK St x y
      P_low := fun x hx => by
        refine S.Phi0_low ?_
        have := abs_le.mp hx
        nlinarith
      P_lip := fun x y _ _ => by
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ici (0 : ℝ))
          (f := Phi0 k (ξ₁ ^ 2)) (f' := Phi1 k (ξ₁ ^ 2)) (C := 48 / 47 * k / 360)
          (fun s _ => (Phi0_hasDerivAt k (ξ₁ ^ 2) s).hasDerivWithinAt)
          (fun s hs => by
            rw [Real.norm_eq_abs]
            exact Phi1_abs_le hk.le (by nlinarith [sq_nonneg ξ₁]) (by have : (0 : ℝ) ≤ s := hs; linarith))
          (convex_Ici 0) (show y ^ 2 ∈ Ici (0 : ℝ) from sq_nonneg y)
          (show x ^ 2 ∈ Ici (0 : ℝ) from sq_nonneg x)
        rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h
      far := fun x hx => by
        rw [hC_ofReal, Complex.norm_real, Real.norm_eq_abs]
        have hc := Real.neg_one_le_cos x
        have hx2 : 81 / 4 ≤ x ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg x]
        have h1 : 0.05 * k * x ^ 2 ≤ -(2 * k * (1 - Real.cos x) - b * x ^ 2) := by
          nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hx2),
            mul_nonneg (sub_nonneg.mpr hb4) (sq_nonneg x),
            mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ 1 + Real.cos x)]
        exact h1.trans (neg_le_abs _) }

set_option maxHeartbeats 1600000 in
/-- **Explicit bound on the velocity profile of the constructed crack.** -/
theorem SoftData.velocity_sup {A σ₀ c σ B : ℝ} {Lm : ℂ → ℂ}
    (St : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c)
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpW k b kp ξ₁ ζ₁ β) Lm) (hσ : σ ≤ β / 2) (η : ℝ) :
    ‖U1cF k b kp σ (LpW k b kp ξ₁ ζ₁ β) η‖
      ≤ kp / (k - b) * (1 + (889 * (kp / k) + 13.34 * (Real.sqrt β / ξ₁)
          + 37.05 * (β / ξ₁) + 2.62 * β)) := by
  have D := S.realAxis hK St
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hξ := S.kd.hξ
  have hβ := S.hβ
  have hbk := S.kd.hbk
  have hb0 := S.kd.hb
  have hv := W.velocity_bound (γ := β) (by linarith [W.hσ]) η
  have hI := D.rem_integral_le W
  have hP0 : Phi0 k (ξ₁ ^ 2) ((0 : ℝ) ^ 2) = (k - b) / ξ₁ ^ 2 := by
    have h1 := S.kd.Phi0_mul' 0
    rw [Gf0_zero] at h1
    rw [eq_div_iff (by positivity), show (0 : ℝ) ^ 2 = 0 by norm_num]
    linarith
  have hQ0 := D.Qf_zero_norm
  have hξ45 : |ξ₁| ≤ 9 / 2 := by rw [abs_of_pos hξ]; linarith [D.hξ4]
  have hq : ∀ p : ℝ, |p| = ξ₁ → ‖Qf k b kp ξ₁ (LpW k b kp ξ₁ ζ₁ β) (p : ℂ)‖
      ≤ kp * β * Real.exp (1 / 2) / (ξ₁ * (0.01969 * k)) := by
    intro p hp
    refine (D.Qf_norm_le (x := p) (by rw [hp]; linarith [D.hξ4])).trans ?_
    have := Real.exp_pos (1 / 2)
    refine div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← hp]; exact abs_le_norm_add_mul_I p β
  have hq1 := hq ξ₁ (abs_of_pos hξ)
  have hq2 := hq (-ξ₁) (by rw [abs_neg, abs_of_pos hξ])
  have e0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := by simp
  have e1 : -(ξ₁ : ℂ) = ((-ξ₁ : ℝ) : ℂ) := by push_cast; rfl
  rw [e0, e1] at hv
  refine hv.trans ?_
  exact stretch_arith (kb := k - b) (sb := Real.sqrt β) hk hkp (by linarith) hξ hβ
    (Real.sqrt_nonneg β) (Real.exp_pos _) exp_half_le Real.pi_gt_d2.le S.kd.xi_sq_ge
    (by linarith) hP0 hQ0 hq1 hq2 hI

end soft

/-! ### The theorems -/

/-- The relative excess of the largest bond stretch over the emitted strain, as an explicit
function of the stiffnesses and of `b = m w²`.  It tends to zero with `k_p / k` at fixed
speed. -/
noncomputable def stretchExcess (k b kp : ℝ) : ℝ :=
  889 * (kp / k)
    + (13.34 * Real.sqrt (Real.sqrt (kp / (k - b))) + 37.05 * Real.sqrt (kp / (k - b)))
      * Real.sqrt (k / (12 * (k - b)))
    + 2.62 * Real.sqrt (kp / (k - b))

section headline

variable {k m w : ℝ}

set_option maxHeartbeats 1600000 in
/-- **Every bond of the steady crack is stretched by at most `|ε| (1 + M)`, soft glue.**
For every speed between half the sound speed and the sound speed, `0 < k_p ≤ k/1000` and
`r ≠ 0` there is a steady, admissible crack with tip stretch `r` all of whose bond stretches
are at most `|ε| (1 + stretchExcess)`, where `ε` is the strain emitted behind the tip. -/
theorem soft_glue_stretch (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 1000 * kp ≤ k) {r : ℝ} (hr : r ≠ 0) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 ∧
        Admissible |r| U ∧
        ∀ η, |U (η + 1) - U η| ≤ |ε| * (1 + stretchExcess k (m * w ^ 2) kp) := by
  have kd := kernelData_of_speed hk hlo hhi hkp
  obtain ⟨β, hβ, hβ2, hroot⟩ := exists_beta hk hhi hkp
  have S : SoftData k (m * w ^ 2) kp (freeWavenumber k m w) (bondedWavenumber k m kp w) β :=
    ⟨kd, hβ, hroot, hlo, by linarith⟩
  obtain ⟨σ₀, c, St⟩ := S.weakData.exists_strip
  obtain ⟨σ, B, Lm, WH, hσ⟩ := St.whData_le
  obtain ⟨c₀, A, φ, C, U1, U2, sol⟩ := WH.solution_re
  have hkb : 0 < k - m * w ^ 2 := by linarith
  have hξ := kd.hξ
  obtain ⟨ξ₁, hξ₁⟩ : ∃ ξ : ℝ, ξ = freeWavenumber k m w := ⟨_, rfl⟩
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℂ → ℂ, Lp = LpW k (m * w ^ 2) kp (freeWavenumber k m w)
      (bondedWavenumber k m kp w) β := ⟨_, rfl⟩
  obtain ⟨Uc, hUc⟩ : ∃ Uc : ℝ → ℂ, Uc = UcF k (m * w ^ 2) kp σ Lp := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun η => (Uc η).re := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ e : ℝ, e = kp / (k - m * w ^ 2) := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; positivity
  have hsol : LatticeCrackSolution k m kp w (-u 0) (-ε₀) c₀ A (freeWavenumber k m w) φ C
      (σ / 4) u U1 U2 := by rw [hu, hUc, hLp, hε₀]; exact sol
  have hres := hsol.resistance (ζ₁ := bondedWavenumber k m kp w) kd.hkp.ne'
    (by have := kd.bond_root; linarith)
  have hune : u 0 ≠ 0 := by
    intro h0
    rw [h0] at hres
    have hl : 0 < (k - m * w ^ 2) * (-ε₀) ^ 2 * (freeWavenumber k m w) ^ 2 := by
      rw [neg_sq]; positivity
    have hz : kp * (-(0 : ℝ)) ^ 2 * (bondedWavenumber k m kp w) ^ 2 = 0 := by simp
    linarith
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = -r / u 0 := ⟨_, rfl⟩
  have hs := hsol.smul lam
  have e : lam * -u 0 = r := by rw [hlam]; field_simp
  rw [e] at hs
  refine ⟨_, _, _, _, _, _, _, _, _, hs, soft_glue_all_admissible hk hlo hhi hkp hK hr hs, ?_⟩
  -- the excess in terms of `β`, `ξ₁` is below `stretchExcess`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = stretchExcess k (m * w ^ 2) kp := ⟨_, rfl⟩
  have hx := kd.xi_sq_ge
  rw [← hξ₁] at hx hξ
  have hβs : β ≤ Real.sqrt ε₀ := by
    rw [hε₀]; exact Real.le_sqrt_of_sq_le hβ2
  have hsβ : Real.sqrt β ≤ Real.sqrt (Real.sqrt ε₀) := Real.sqrt_le_sqrt hβs
  have hinv : 1 / ξ₁ ≤ Real.sqrt (k / (12 * (k - m * w ^ 2))) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hMle : 889 * (kp / k) + 13.34 * (Real.sqrt β / ξ₁) + 37.05 * (β / ξ₁) + 2.62 * β ≤ M := by
    rw [hM]; unfold stretchExcess
    rw [← hε₀]
    have h1 : Real.sqrt β / ξ₁ ≤ Real.sqrt (Real.sqrt ε₀)
        * Real.sqrt (k / (12 * (k - m * w ^ 2))) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hsβ hinv (by positivity) (Real.sqrt_nonneg _)
    have h2 : β / ξ₁ ≤ Real.sqrt ε₀ * Real.sqrt (k / (12 * (k - m * w ^ 2))) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hβs hinv (by positivity) (Real.sqrt_nonneg _)
    linarith
  have hsup : ∀ η, ‖U1cF k (m * w ^ 2) kp σ Lp η‖ ≤ ε₀ * (1 + M) := by
    intro η
    have h := S.velocity_sup hK St WH hσ η
    rw [← hLp, ← hε₀, ← hξ₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hε₀0.le)
  have hWH : WHData k (m * w ^ 2) kp (freeWavenumber k m w) (bondedWavenumber k m kp w) σ B
      Lp Lm := by rw [hLp]; exact WH
  have hder : ∀ η : ℝ, HasDerivAt u ((U1cF k (m * w ^ 2) kp σ Lp η).re) η := by
    intro η
    rw [hu, hUc]
    exact hasDerivAt_re (hWH.UcF_hasDerivAt η)
  intro η
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (f := u)
    (f' := fun η => (U1cF k (m * w ^ 2) kp σ Lp η).re) (C := ε₀ * (1 + M))
    (fun x _ => (hder x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hsup x))
    convex_univ (mem_univ η) (mem_univ (η + 1))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have e1 : |η + 1 - η| = 1 := by simp
  rw [e1, mul_one, hM] at hmv
  beta_reduce
  rw [← mul_sub, abs_mul, abs_mul, abs_neg, abs_of_pos hε₀0, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmv (abs_nonneg _)

/-- **The same bound for every steady crack** (by uniqueness of the steady crack). -/
theorem soft_glue_stretch_all (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 1000 * kp ≤ k) {r : ℝ} (hr : r ≠ 0)
    {ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (η : ℝ) :
    |U (η + 1) - U η| ≤ |ε| * (1 + stretchExcess k (m * w ^ 2) kp) := by
  obtain ⟨ε', c₀', A', φ', C', δ', V, V1, V2, hV, -, hb⟩ :=
    soft_glue_stretch (k := k) (m := m) (w := w) hk hlo hhi hkp hK hr
  have h1 := lattice_resistance_explicit hk hlo hhi hkp h
  have h2 := lattice_resistance_explicit hk hlo hhi hkp hV
  have hkb : 0 < k - m * w ^ 2 := by linarith
  have hsq : ε ^ 2 = ε' ^ 2 := by
    have : (k - m * w ^ 2) / 2 * ε ^ 2 = (k - m * w ^ 2) / 2 * ε' ^ 2 := by rw [h1, h2]
    exact mul_left_cancel₀ (by positivity) this
  have habs : |ε| = |ε'| := (sq_eq_sq_iff_abs_eq_abs ε ε').mp hsq
  rw [steady_crack_unique hk hlo hhi hkp h hV, habs]
  exact hb η

/-- **Biharmonic lattice: the crack with all bonds below `d_on` exists up to an explicit
tip stretch.**  For the bilinear lattice (`k₀` below `d_on`, any `k₁` above), soft glue
`k_p ≤ k₀/1000` and every speed between half the sound speed and the sound speed of the
`k₀` chain: if `|r| √(k_p/(k₀ - m w²)) · F ≤ d_on` with the explicit factor
`F = √(1 + radiation correction) · (1 + stretchExcess)`, then the steady crack with tip
stretch `r` exists, is admissible, no bond is stretched beyond `d_on`, and its energy release
is the explicit harmonic resistance.  (By `subdon_speed_limit` the condition
`k_p r² < (k₀ - m w²) d_on²` is necessary, so the condition is sharp up to the factor `F`.) -/
theorem biharmonic_crack_exists_explicit {k₀ m kp w don : ℝ} (k₁ : ℝ) (hk : 0 < k₀)
    (hlo : k₀ / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k₀) (hkp : 0 < kp) (hK : 1000 * kp ≤ k₀)
    (hdon : 0 < don) {r : ℝ} (hr : r ≠ 0)
    (hsmall : |r| * Real.sqrt (kp / (k₀ - m * w ^ 2))
        * Real.sqrt (1 + kp / k₀ * (k₀ / (12 * (k₀ - m * w ^ 2)))
            * (k₀ / (k₀ - m * w ^ 2) + 7.32))
        * (1 + stretchExcess k₀ (m * w ^ 2) kp) ≤ don) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon.le) m kp w U U1 U2 ∧
      LatticeCrackSolution k₀ m kp w r ε c₀ A (freeWavenumber k₀ m w) φ C δ U U1 U2 ∧
      Admissible |r| U ∧
      (∀ η, |U (η + 1) - U η| ≤ don) ∧
      (k₀ - m * w ^ 2) / 2 * ε ^ 2 = latticeResistance k₀ m kp w r := by
  obtain ⟨ε, c₀, A, φ, C, δ, U, U1, U2, hs, hadm, hb⟩ :=
    soft_glue_stretch (k := k₀) (m := m) (w := w) hk hlo hhi hkp hK hr
  have hR := lattice_resistance_explicit hk hlo hhi hkp hs
  obtain ⟨-, hup⟩ := soft_glue_resistance hk hlo hhi hkp (by linarith) r
  have hkb : 0 < k₀ - m * w ^ 2 := by linarith
  obtain ⟨cr, hcr⟩ : ∃ cr : ℝ, cr = 1 + kp / k₀ * (k₀ / (12 * (k₀ - m * w ^ 2)))
      * (k₀ / (k₀ - m * w ^ 2) + 7.32) := ⟨_, rfl⟩
  have hcr0 : 0 < cr := by rw [hcr]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = stretchExcess k₀ (m * w ^ 2) kp := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; unfold stretchExcess; positivity
  rw [← hcr, ← hM] at hsmall
  rw [← hcr, ← hR] at hup
  rw [← hM] at hb
  have hε2 : ε ^ 2 ≤ r ^ 2 * (kp / (k₀ - m * w ^ 2)) * cr := by
    have e : r ^ 2 * (kp / (k₀ - m * w ^ 2)) * cr
        = (kp / 2 * r ^ 2 * cr) / ((k₀ - m * w ^ 2) / 2) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have hε : |ε| ≤ |r| * Real.sqrt (kp / (k₀ - m * w ^ 2)) * Real.sqrt cr := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs r,
      ← Real.sqrt_mul (sq_nonneg r), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hε2
  have hle : ∀ η, |U (η + 1) - U η| ≤ don := fun η =>
    (hb η).trans ((mul_le_mul_of_nonneg_right hε (by linarith)).trans hsmall)
  exact ⟨ε, c₀, A, φ, C, δ, U, U1, U2,
    hs.crack.nonlinear_of_le hdon.le (fun η => (le_abs_self _).trans (hle η)), hs, hadm, hle, hR⟩

end headline

/-! ### The sign of the emitted strain -/

/-- The emitted strain is the mean slope of the profile far behind the tip. -/
theorem LatticeCrackSolution.strain_tendsto {k m kp w r ε c₀ A ξ₁ φ C δ : ℝ}
    {U U1 U2 : ℝ → ℝ} (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    Tendsto (fun η : ℝ => U η / η) atBot (𝓝 ε) := by
  have hδ := h.δ_pos
  have hC : 0 ≤ C := by
    have := (h.ahead 0 le_rfl).1
    simp at this
    exact (abs_nonneg _).trans this
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |c₀| + |A| + C := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hlim : Tendsto (fun η : ℝ => K / -η) atBot (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds tendsto_neg_atBot_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun η => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with η hη
  have hb := (h.behind η hη.le).1
  have he : Real.exp (δ * η) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hcos := Real.abs_cos_le_one (ξ₁ * η + φ)
  have h1 : |U η - ε * η| ≤ K := by
    have e : U η - ε * η = (U η - wakeU ε c₀ A ξ₁ φ η) + c₀ + A * Real.cos (ξ₁ * η + φ) := by
      unfold wakeU; ring
    have a1 : |U η - wakeU ε c₀ A ξ₁ φ η| ≤ C := hb.trans (by nlinarith)
    have a2 : |A * Real.cos (ξ₁ * η + φ)| ≤ |A| := by
      rw [abs_mul]; nlinarith [abs_nonneg A]
    have a3 := abs_add_le ((U η - wakeU ε c₀ A ξ₁ φ η) + c₀) (A * Real.cos (ξ₁ * η + φ))
    have a4 := abs_add_le (U η - wakeU ε c₀ A ξ₁ φ η) c₀
    rw [e, hK]
    linarith
  have e2 : U η / η - ε = (U η - ε * η) / η := by
    rw [sub_div, mul_div_assoc, div_self hη.ne, mul_one]
  rw [Real.norm_eq_abs, e2, abs_div, abs_of_neg hη]
  exact div_le_div_of_nonneg_right h1 (by linarith)

/-- The emitted strain is determined by the profile. -/
theorem LatticeCrackSolution.strain_unique {k m kp w r ε c₀ A ξ₁ φ C δ : ℝ}
    {k' m' kp' w' r' ε' c₀' A' ξ₁' φ' C' δ' : ℝ} {U U1 U2 U1' U2' : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2)
    (h' : LatticeCrackSolution k' m' kp' w' r' ε' c₀' A' ξ₁' φ' C' δ' U U1' U2') : ε = ε' :=
  tendsto_nhds_unique h.strain_tendsto h'.strain_tendsto

section sign

variable {k m w : ℝ}

/-- **The emitted strain has the sign of the tip stretch, soft glue.**  For every steady
crack with `0 < k_p ≤ k/1000` (tip displacement `U 0 = -r`), `ε r > 0`: a crack opened by
tension emits tensile strain. -/
theorem soft_glue_strain_sign (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 1000 * kp ≤ k) {r : ℝ} (hr : r ≠ 0)
    {ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) : 0 < ε * r := by
  obtain ⟨ε', c₀', A', φ', C', δ', V, V1, V2, hV, -, hs⟩ :=
    soft_glue_admissible_sign (k := k) (m := m) (w := w) hk hlo hhi hkp hK hr
  have hUV := steady_crack_unique hk hlo hhi hkp h hV
  rw [← hUV] at hV
  rw [h.strain_unique hV]
  exact hs

/-- **Speed limit with only stretches bounded, soft glue.**  For `0 < k_p ≤ k/1000` and
tip stretch `r > 0`: if no bond of the steady crack is stretched beyond `d_on`
(compressions are not restricted), then `k_p r² < (k - m w²) d_on²`. -/
theorem subdon_speed_limit_soft (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 1000 * kp ≤ k) {r : ℝ} (hr : 0 < r)
    {ε c₀ A ξ₁ φ C δ don : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2)
    (hd : ∀ η, U (η + 1) - U η ≤ don) :
    kp * r ^ 2 < (k - m * w ^ 2) * don ^ 2 := by
  have hs := soft_glue_strain_sign hk hlo hhi hkp hK hr.ne' h
  have hε : 0 ≤ ε := (pos_of_mul_pos_left hs hr.le).le
  exact subdon_speed_limit_tensile hk hlo hhi hkp hr.ne' h hε hd

end sign

end LatticeFracture

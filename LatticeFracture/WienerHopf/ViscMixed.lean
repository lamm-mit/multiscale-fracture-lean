/-
# The mixed kernel: stiffer bonds ahead of the tip

Ahead of the tip the bonds of the bilinear chain are below `d_on` and have stiffness
`k + κ`; behind, in the wake, they have stiffness `k`.  The Wiener–Hopf kernel of this
mixed problem is `(g + κ m)/h`, `m = 2 (1 - cos ξ)`, where `g`, `h` are the symbols of the
viscous chain with stiffness `k`.  For small `κ` it is factorized perturbatively,

`g + κ m = g (1 + κ m / g)`, `log(1 + κ m/g) = ℓ₊ + ℓ₋`,

so the constants are uniform in `κ ∈ [0, κ₀]` (`ViscWH.exists_mix`).
-/
import LatticeFracture.WienerHopf.ViscSplit
import LatticeFracture.WienerHopf.ViscProfile

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The logarithm of the kernel correction. -/
noncomputable def ellMix (k b kp c κ : ℝ) (ξ : ℂ) : ℂ :=
  Complex.log (1 + κ * (2 * (1 - Complex.cos ξ)) / gV k b kp c ξ)

/-- Factorization data of the mixed kernel on the strip `|Im ξ| < s`. -/
structure MixWH (k b kp c κ s Bt q0 : ℝ) (Lp Lm : ℂ → ℂ) : Prop where
  hk : 0 < k
  hb : 0 < b
  hkp : 0 < kp
  hc : 0 ≤ c
  hκ : 0 ≤ κ
  hs : 0 < s
  hsh : s ≤ 1 / 4
  hq0 : 0 < q0
  hBt : 0 ≤ Bt
  Lp_diff : ∀ ξ : ℂ, -s < ξ.im → DifferentiableAt ℂ Lp ξ
  Lm_diff : ∀ ξ : ℂ, ξ.im < s → DifferentiableAt ℂ Lm ξ
  Lp_bdd : ∀ ξ : ℂ, -s < ξ.im → ‖Lp ξ‖ ≤ Bt
  Lm_bdd : ∀ ξ : ℂ, ξ.im < s → ‖Lm ξ‖ ≤ Bt
  q_low : ∀ ξ : ℂ, |ξ.im| < s → q0 ≤ ‖qV k b c ξ‖
  fac : ∀ ξ : ℂ, |ξ.im| < s → gV k b kp c ξ + κ * (2 * (1 - Complex.cos ξ))
    = qV k b c ξ * (ξ ^ 2 + 1) * cexp (Lp ξ) * cexp (Lm ξ)

theorem norm_cexp_ge (z : ℂ) : Real.exp (-‖z‖) ≤ ‖cexp z‖ := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (by linarith [neg_abs_le z.re, Complex.abs_re_le_norm z])

theorem norm_cexp_le (z : ℂ) : ‖cexp z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm z))

theorem mix_norm_sq_add_one_ge {ξ : ℂ} (h : |ξ.im| ≤ 1 / 4) : (1 + ξ.re ^ 2) / 2 ≤ ‖ξ ^ 2 + 1‖ := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hfac : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by
    have : (ξ + I) * (ξ - I) = ξ ^ 2 - I ^ 2 := by ring
    rw [this, I_sq]; ring
  have hp : ‖ξ + I‖ ^ 2 = ξ.re ^ 2 + (ξ.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hm : ‖ξ - I‖ ^ 2 = ξ.re ^ 2 + (ξ.im - 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  set t : ℝ := ξ.re ^ 2 + 9 / 16 with ht
  have ht0 : 0 ≤ t := by positivity
  have h3 : t ≤ ‖ξ + I‖ ^ 2 := by rw [hp, ht]; nlinarith
  have h4 : t ≤ ‖ξ - I‖ ^ 2 := by rw [hm, ht]; nlinarith
  have h5 : t ^ 2 ≤ (‖ξ + I‖ * ‖ξ - I‖) ^ 2 := by
    rw [mul_pow, sq]
    exact mul_le_mul h3 h4 ht0 (by positivity)
  have h6 := (abs_le_of_sq_le_sq' h5 (by positivity)).2
  rw [hfac, norm_mul]
  rw [ht] at h6
  linarith [sq_nonneg ξ.re]

theorem norm_m_le {ξ : ℂ} (h : |ξ.im| ≤ 1 / 2) : ‖2 * (1 - Complex.cos ξ)‖ ≤ 8 := by
  have h1 := norm_sub_le (1 : ℂ) (Complex.cos ξ)
  have h2 := norm_cos_le_three h
  rw [norm_mul]
  simp only [norm_one] at h1
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]; linarith

section

variable {k b kp c σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : ViscWH k b kp c σ B Lp Lm)
include W

/-- The reduced symbol is bounded below on the half strip. -/
theorem ViscWH.qV_lower : ∃ q0 : ℝ, 0 < q0 ∧ ∀ ξ : ℂ, |ξ.im| ≤ σ / 2 → q0 ≤ ‖qV k b c ξ‖ := by
  have hk := W.vd.hk
  have hb := W.vd.hb
  have hc := W.vd.hc
  have hσ := W.hσ
  have hσh := W.hσh
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + 32 * k / b + 32 * c / b := ⟨_, rfl⟩
  have h16 : 0 ≤ 32 * k / b := by positivity
  have h17 : 0 ≤ 32 * c / b := by positivity
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  set R : Set ℂ := Icc (-X) X ×ℂ Icc (-(σ / 2)) (σ / 2) with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have h0R : (0 : ℂ) ∈ R := by
    rw [hR, Complex.mem_reProdIm]
    simp only [zero_re, zero_im, mem_Icc]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcont : ContinuousOn (fun ξ : ℂ => ‖qV k b c ξ‖) R :=
    (qV_differentiable k b c).continuous.norm.continuousOn
  obtain ⟨ξm, hξm, hmin⟩ := hRc.exists_isMinOn ⟨0, h0R⟩ hcont
  have hξm' : |ξm.im| < σ := by
    rw [hR, Complex.mem_reProdIm] at hξm
    exact lt_of_le_of_lt (abs_le.mpr hξm.2) (by linarith)
  have hpos : 0 < ‖qV k b c ξm‖ := norm_pos_iff.mpr (W.fac ξm hξm').1
  refine ⟨min ‖qV k b c ξm‖ (b / 2), lt_min hpos (by linarith), fun ξ him => ?_⟩
  rcases le_or_gt |ξ.re| X with hre | hre
  · have hmem : ξ ∈ R := by
      rw [hR, Complex.mem_reProdIm]
      exact ⟨abs_le.mp hre, abs_le.mp him⟩
    exact (min_le_left _ _).trans (hmin hmem)
  · refine (min_le_right _ _).trans ?_
    have hx0 : 0 < |ξ.re| := by linarith
    have h1 : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
    have hn0 : 0 < ‖ξ‖ := by linarith
    have hfar : 32 * k ≤ b * ‖ξ‖ ^ 2 := by
      have h3 : 32 * k / b ≤ |ξ.re| := by rw [hX] at hre; linarith
      have h4 : 32 * k ≤ b * |ξ.re| := by
        rw [div_le_iff₀ hb] at h3; linarith
      have h5 : |ξ.re| ≤ ‖ξ‖ ^ 2 := by nlinarith
      nlinarith
    have hfar2 : 32 * c ≤ b * ‖ξ‖ := by
      have h3 : 32 * c / b ≤ |ξ.re| := by rw [hX] at hre; linarith
      have h4 : 32 * c ≤ b * |ξ.re| := by
        rw [div_le_iff₀ hb] at h3; linarith
      nlinarith
    have hlow := hV_lower hk hb hc.le (ξ := ξ) (by linarith) hfar hfar2
    rw [hV_eq, norm_mul, norm_pow] at hlow
    have hn2 : 0 < ‖ξ‖ ^ 2 := by positivity
    nlinarith

theorem ViscWH.gV_lower {q0 : ℝ} (hq0 : 0 < q0)
    (hq : ∀ ξ : ℂ, |ξ.im| ≤ σ / 2 → q0 ≤ ‖qV k b c ξ‖) {ξ : ℂ} (him : |ξ.im| ≤ σ / 2) :
    q0 * Real.exp (-B) * Real.exp (-B) / 2 * (1 + ξ.re ^ 2) ≤ ‖gV k b kp c ξ‖ := by
  have hσ := W.hσ
  have hσh := W.hσh
  obtain ⟨h1, h2⟩ := abs_le.mp him
  have hin : |ξ.im| < σ := lt_of_le_of_lt him (by linarith)
  rw [(W.fac ξ hin).2, norm_mul, norm_mul, norm_mul]
  have e1 := (Real.exp_le_exp.mpr (neg_le_neg (W.Lp_bdd ξ h1))).trans (norm_cexp_ge (Lp ξ))
  have e2 := (Real.exp_le_exp.mpr (neg_le_neg (W.Lm_bdd ξ h2))).trans (norm_cexp_ge (Lm ξ))
  have e3 := mix_norm_sq_add_one_ge (ξ := ξ) (by linarith)
  have e4 := hq ξ him
  have hE : 0 < Real.exp (-B) := Real.exp_pos _
  have hx : 0 < (1 + ξ.re ^ 2) / 2 := by positivity
  calc q0 * Real.exp (-B) * Real.exp (-B) / 2 * (1 + ξ.re ^ 2)
      = q0 * ((1 + ξ.re ^ 2) / 2) * Real.exp (-B) * Real.exp (-B) := by ring
    _ ≤ ‖qV k b c ξ‖ * ‖ξ ^ 2 + 1‖ * ‖cexp (Lp ξ)‖ * ‖cexp (Lm ξ)‖ := by
        gcongr

/-- **Factorization of the mixed kernel, uniform in the stiffness jump.** -/
theorem ViscWH.exists_mix : ∃ (q0 κ₀ A : ℝ), 0 < q0 ∧ 0 < κ₀ ∧ 0 ≤ A ∧ A * κ₀ ≤ 1 ∧
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      MixWH k b kp c κ (σ / 2) (B + 1) q0 (fun ξ => Lp ξ + splitP (ellMix k b kp c κ) ξ)
        (fun ξ => Lm ξ + splitM (ellMix k b kp c κ) ξ) ∧
      (∀ ξ : ℂ, -(σ / 2) < ξ.im → ‖splitP (ellMix k b kp c κ) ξ‖ ≤ A * κ) ∧
      (∀ ξ : ℂ, ξ.im < σ / 2 → ‖splitM (ellMix k b kp c κ) ξ‖ ≤ A * κ) := by
  have hσ := W.hσ
  have hσh := W.hσh
  obtain ⟨q0, hq0, hq⟩ := W.qV_lower
  obtain ⟨g0, hg0def⟩ : ∃ g0 : ℝ, g0 = q0 * Real.exp (-B) * Real.exp (-B) / 2 := ⟨_, rfl⟩
  have hg0 : 0 < g0 := by rw [hg0def]; positivity
  have hglow : ∀ ξ : ℂ, |ξ.im| ≤ σ / 2 → g0 * (1 + ξ.re ^ 2) ≤ ‖gV k b kp c ξ‖ := by
    intro ξ h; rw [hg0def]; exact W.gV_lower hq0 hq h
  have hB : 0 ≤ B := (norm_nonneg _).trans (W.Lp_bdd 0 (by simpa using by linarith))
  have hs : (0 : ℝ) < σ / 2 := by linarith
  have h4σ : 0 < 1 + 4 / σ := by positivity
  refine ⟨q0, g0 / (16 * (1 + 4 / σ)), 12 * (1 + 4 / σ) / g0, hq0, by positivity, by positivity,
    ?_, fun κ hκ hκ₀ => ?_⟩
  · have : 12 * (1 + 4 / σ) / g0 * (g0 / (16 * (1 + 4 / σ))) = 12 / 16 := by field_simp
    rw [this]; norm_num
  have hκg : 16 * κ ≤ g0 := by
    have h1 : κ * (16 * (1 + 4 / σ)) ≤ g0 := by rwa [le_div_iff₀ (by positivity)] at hκ₀
    have h2 : 0 ≤ κ * (4 / σ) := by positivity
    nlinarith
  -- the correction `z = κ m / g`
  have hz : ∀ ξ : ℂ, |ξ.im| < σ / 2 →
      ‖(κ : ℂ) * (2 * (1 - Complex.cos ξ)) / gV k b kp c ξ‖ ≤ 8 * κ / g0 / (1 + ξ.re ^ 2) := by
    intro ξ h
    have hx : 0 < 1 + ξ.re ^ 2 := by positivity
    have hgl := hglow ξ h.le
    have hgpos : 0 < ‖gV k b kp c ξ‖ := lt_of_lt_of_le (by positivity) hgl
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hκ, div_div, div_le_div_iff₀ hgpos (by positivity)]
    have hm := norm_m_le (ξ := ξ) (by linarith [h.le])
    calc κ * ‖2 * (1 - Complex.cos ξ)‖ * (g0 * (1 + ξ.re ^ 2))
        ≤ κ * 8 * ‖gV k b kp c ξ‖ := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hm hκ) hgl (by positivity) (by positivity)
      _ = 8 * κ * ‖gV k b kp c ξ‖ := by ring
  have hzhalf : ∀ ξ : ℂ, |ξ.im| < σ / 2 →
      ‖(κ : ℂ) * (2 * (1 - Complex.cos ξ)) / gV k b kp c ξ‖ ≤ 1 / 2 := by
    intro ξ h
    refine (hz ξ h).trans ?_
    have hx : 0 < 1 + ξ.re ^ 2 := by positivity
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ξ.re]
  have hgne : ∀ ξ : ℂ, |ξ.im| < σ / 2 → gV k b kp c ξ ≠ 0 := by
    intro ξ h
    have hgl := hglow ξ h.le
    have hx : 0 < 1 + ξ.re ^ 2 := by positivity
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hgl)
  have hSB : StripBdd (ellMix k b kp c κ) (σ / 2) (12 * κ / g0) := by
    refine ⟨fun ξ h => ?_, fun ξ h => ?_⟩
    · have hmem : 1 + (κ : ℂ) * (2 * (1 - Complex.cos ξ)) / gV k b kp c ξ ∈ slitPlane :=
        Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt (hzhalf ξ h) (by norm_num))
      have hd : DifferentiableAt ℂ
          (fun ξ : ℂ => 1 + (κ : ℂ) * (2 * (1 - Complex.cos ξ)) / gV k b kp c ξ) ξ :=
        (differentiableAt_const _).add
          (((differentiableAt_const _).mul ((differentiableAt_const _).mul
            ((differentiableAt_const _).sub Complex.differentiable_cos.differentiableAt))).div
            (gV_differentiable k b kp c ξ) (hgne ξ h))
      unfold ellMix
      exact hd.clog hmem
    · unfold ellMix
      refine (Complex.norm_log_one_add_half_le_self (hzhalf ξ h)).trans ?_
      have := hz ξ h
      have hx : 0 < 1 + ξ.re ^ 2 := by positivity
      calc 3 / 2 * ‖(κ : ℂ) * (2 * (1 - Complex.cos ξ)) / gV k b kp c ξ‖
          ≤ 3 / 2 * (8 * κ / g0 / (1 + ξ.re ^ 2)) := by gcongr
        _ = 12 * κ / g0 / (1 + ξ.re ^ 2) := by ring
  have hA : 12 * κ / g0 * (1 + 2 / (σ / 2)) = 12 * (1 + 4 / σ) / g0 * κ := by
    field_simp; ring
  have hbP : ∀ ξ : ℂ, -(σ / 2) < ξ.im → ‖splitP (ellMix k b kp c κ) ξ‖
      ≤ 12 * (1 + 4 / σ) / g0 * κ := fun ξ h => by
    rw [← hA]; exact hSB.splitP_bdd hs h
  have hbM : ∀ ξ : ℂ, ξ.im < σ / 2 → ‖splitM (ellMix k b kp c κ) ξ‖
      ≤ 12 * (1 + 4 / σ) / g0 * κ := fun ξ h => by
    rw [← hA]; exact hSB.splitM_bdd hs h
  have hAκ : 12 * (1 + 4 / σ) / g0 * κ ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hg0]
    have h1 : κ * (16 * (1 + 4 / σ)) ≤ g0 := by rwa [le_div_iff₀ (by positivity)] at hκ₀
    nlinarith [mul_nonneg hκ h4σ.le]
  refine ⟨⟨W.vd.hk, W.vd.hb, W.vd.hkp, W.vd.hc.le, hκ, hs, by linarith, hq0, by linarith,
    fun ξ h => (W.Lp_diff ξ (by linarith)).add (hSB.splitP_diff hs h),
    fun ξ h => (W.Lm_diff ξ (by linarith)).add (hSB.splitM_diff hs h),
    fun ξ h => ?_, fun ξ h => ?_, fun ξ h => hq ξ h.le, fun ξ h => ?_⟩, hbP, hbM⟩
  · exact (norm_add_le _ _).trans (add_le_add (W.Lp_bdd ξ h.le) ((hbP ξ h).trans hAκ))
  · exact (norm_add_le _ _).trans (add_le_add (W.Lm_bdd ξ h.le) ((hbM ξ h).trans hAκ))
  · have hin : |ξ.im| < σ := lt_of_lt_of_le h (by linarith)
    have hfac := (W.fac ξ hin).2
    have hg := hgne ξ h
    have hmem : 1 + (κ : ℂ) * (2 * (1 - Complex.cos ξ)) / gV k b kp c ξ ∈ slitPlane :=
      Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt (hzhalf ξ h) (by norm_num))
    have hne : 1 + (κ : ℂ) * (2 * (1 - Complex.cos ξ)) / gV k b kp c ξ ≠ 0 :=
      Complex.slitPlane_ne_zero hmem
    have hsum := hSB.split_eq hs h
    have hexp : cexp (splitP (ellMix k b kp c κ) ξ) * cexp (splitM (ellMix k b kp c κ) ξ)
        = 1 + (κ : ℂ) * (2 * (1 - Complex.cos ξ)) / gV k b kp c ξ := by
      rw [← Complex.exp_add, ← hsum]
      unfold ellMix
      exact Complex.exp_log hne
    rw [Complex.exp_add, Complex.exp_add]
    have e : gV k b kp c ξ + (κ : ℂ) * (2 * (1 - Complex.cos ξ))
        = gV k b kp c ξ * (1 + (κ : ℂ) * (2 * (1 - Complex.cos ξ)) / gV k b kp c ξ) := by
      field_simp
    rw [e, ← hexp]
    conv_lhs => rw [hfac]
    ring

end

end LatticeFracture

/-
# The plus factor of the viscous kernel on the imaginary axis; the tip value as a limit

* The logarithm of the viscous kernel is Hermitian on the real axis, so its inverse
  transform is real; hence the plus factor `L₊ = lap (lamF ℓ)` is real at the origin and
  tends to zero along the positive imaginary axis (`ViscData.exists_ViscWH_real`).
* For a forced pair the tip value of the profile is `lim s P(i s)`, `s → ∞`
  (`ViscPair.tip_tendsto`).

Together these fix the sign of the wake strain of the viscous crack relative to the tip
displacement.
-/
import LatticeFracture.WienerHopf.ViscPairTransform
import LatticeFracture.WienerHopf.WeakFactor

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem lamF_conj_herm {ℓ : ℂ → ℂ} (hh : ∀ x : ℝ, (starRingEnd ℂ) (ℓ x) = ℓ (-(x : ℂ)))
    (s : ℝ) : (starRingEnd ℂ) (lamF ℓ s) = lamF ℓ s := by
  unfold lamF
  rw [map_mul, ← integral_conj]
  have h1 : (starRingEnd ℂ) (1 / (2 * (Real.pi : ℂ))) = 1 / (2 * (Real.pi : ℂ)) := by
    have e : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    rw [e, conj_ofReal]
  rw [h1]
  congr 1
  rw [← integral_neg_eq_self (fun x : ℝ => ℓ x * cexp (-(I * x * s))) volume]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [map_mul, hh, ← Complex.exp_conj]
  have e1 : ((-x : ℝ) : ℂ) = -(x : ℂ) := by push_cast; rfl
  have e2 : (starRingEnd ℂ) (-(I * (x : ℂ) * (s : ℂ))) = -(I * -(x : ℂ) * s) := by
    simp only [map_neg, map_mul, conj_I, conj_ofReal]; ring
  rw [e1, e2]

theorem hV_conj_real (k b c x : ℝ) :
    (starRingEnd ℂ) (hV k b c (x : ℂ)) = hV k b c (-(x : ℂ)) := by
  have e : -(x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; rfl
  rw [e, hV_ofReal, hV_ofReal]
  simp only [map_add, map_mul, conj_ofReal, conj_I, Real.cos_neg]
  push_cast
  ring

section data

variable {k b kp c : ℝ} (h : ViscData k b kp c)
include h

theorem ViscData.MV_real_eq {x : ℝ} (hx : x ≠ 0) :
    MV k b kp c (x : ℂ)
      = ((kp : ℂ) + hV k b c (x : ℂ)) * (x : ℂ) ^ 2 / (hV k b c (x : ℂ) * ((x : ℂ) ^ 2 + 1)) := by
  have hq := h.qV_real_ne (k := k) (b := b) (c := c) x
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have h1 : ((x : ℂ) ^ 2 + 1) ≠ 0 := by
    have : ((x : ℂ) ^ 2 + 1) = ((x ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact ofReal_ne_zero.mpr (by positivity)
  unfold MV gV
  rw [hV_eq]
  field_simp

theorem ViscData.MV_conj (x : ℝ) :
    (starRingEnd ℂ) (MV k b kp c (x : ℂ)) = MV k b kp c (-(x : ℂ)) := by
  by_cases hx : x = 0
  · rw [hx, Complex.ofReal_zero, neg_zero]
    unfold MV gV
    rw [hV_eq, qV_zero]
    simp only [map_div₀, map_add, map_mul, map_sub, map_pow, map_zero, map_one, conj_ofReal]
  · have e : -(x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; rfl
    rw [e, h.MV_real_eq hx, h.MV_real_eq (neg_ne_zero.mpr hx), ← e]
    simp only [map_div₀, map_add, map_mul, map_pow, map_one, conj_ofReal, hV_conj_real]
    ring

/-- **Factorization with a real plus factor.**  `L₊(0)` is real and `L₊(i s) → 0`. -/
theorem ViscData.exists_ViscWH_real :
    ∃ (σ B : ℝ) (Lp Lm : ℂ → ℂ), ViscWH k b kp c σ B Lp Lm ∧ (Lp 0).im = 0 ∧
      Tendsto (fun s : ℝ => Lp ((s : ℂ) * I)) atTop (𝓝 0) := by
  obtain ⟨σ, K, hσ, hσh, hstrip⟩ := h.kernel_strip
  have hd : ∀ ξ : ℂ, |ξ.im| ≤ σ →
      DifferentiableAt ℂ (fun ξ => Complex.log (MV k b kp c ξ)) ξ := by
    intro ξ hξ
    obtain ⟨hH, hslit, -⟩ := hstrip ξ hξ
    have hE := sq_add_one_ne_zero (hξ.trans hσh)
    have hM : DifferentiableAt ℂ (MV k b kp c) ξ := by
      unfold MV
      exact (gV_differentiable k b kp c ξ).div ((qV_differentiable k b c ξ).mul (by fun_prop))
        (mul_ne_zero hH hE)
    exact hM.clog hslit
  have hb : ∀ ξ : ℂ, |ξ.im| ≤ σ →
      ‖(fun ξ => Complex.log (MV k b kp c ξ)) ξ‖ ≤ K / (1 + ξ.re ^ 2) :=
    fun ξ hξ => (hstrip ξ hξ).2.2
  obtain ⟨Lp, Lm, hLp, hLm, hbp, hbm, hLpeq, hsum⟩ := additive_split hσ hd hb
  have hfac : ∀ ξ : ℂ, |ξ.im| < σ → qV k b c ξ ≠ 0 ∧
      gV k b kp c ξ = qV k b c ξ * (ξ ^ 2 + 1) * cexp (Lp ξ) * cexp (Lm ξ) := by
    intro ξ hξ
    obtain ⟨hH, hslit, -⟩ := hstrip ξ hξ.le
    have hE := sq_add_one_ne_zero (hξ.le.trans hσh)
    refine ⟨hH, ?_⟩
    have h1 : cexp (Lp ξ) * cexp (Lm ξ) = MV k b kp c ξ := by
      rw [← Complex.exp_add, ← hsum ξ hξ, Complex.exp_log (slitPlane_ne_zero hslit)]
    rw [mul_assoc, h1]
    unfold MV
    field_simp
  have hherm : ∀ x : ℝ, (starRingEnd ℂ) ((fun ξ => Complex.log (MV k b kp c ξ)) (x : ℂ))
      = (fun ξ => Complex.log (MV k b kp c ξ)) (-(x : ℂ)) := by
    intro x
    beta_reduce
    have hs := h.MV_real_slit (k := k) (b := b) (kp := kp) (c := c) x
    rw [← h.MV_conj x, Complex.log_conj _ (Complex.mem_slitPlane_iff_arg.mp hs).1]
  refine ⟨σ, K / σ, Lp, Lm, ⟨h, hσ, hσh, hLp, hLm, hbp, hbm, hfac⟩, ?_, ?_⟩
  · rw [hLpeq]
    exact lap_zero_im_of_conj (lamF_conj_herm hherm)
  · have eb : ExpBdd (lamF fun ξ => Complex.log (MV k b kp c ξ)) (K / 2) (-σ) := fun s _ =>
      lamF_bound hd hb s (y := -σ) (by rw [abs_neg, abs_of_pos hσ])
    have hK : 0 ≤ K / 2 := eb.nonneg
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun s : ℝ => K / 2 / (s + σ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have him : ((s : ℂ) * I).im = s := by simp
    rw [hLpeq]
    have := lap_norm_le eb (ξ := (s : ℂ) * I) (by rw [him]; linarith)
    rw [him] at this
    rwa [sub_neg_eq_add] at this

end data

section pair

variable {k b kp c σ ch Nf Cp Cn : ℝ} {F P Nw : ℂ → ℂ}
  (G : ViscPair k b kp c σ ch F P Nw Nf Cp Cn)
include G

/-- The transform of the profile ahead of the tip is `P` in the upper half-plane. -/
theorem ViscPair.lap_UcG_upper {ξ : ℂ} (hξ : -(σ / 4) < ξ.im) :
    lap (UcG k b kp c σ F P) ξ = P ξ := by
  have hσ := G.hσ
  have hd := fun η : ℝ => G.decay (k := k) (b := b) η
  have eb : ExpBdd (UcG k b kp c σ F P) (phiC kp σ ch Nf Cp / 2) (-(σ / 4)) :=
    fun s _ => (hd s).1
  have hSo : IsOpen {z : ℂ | -(σ / 4) < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hSc : IsPreconnected {z : ℂ | -(σ / 4) < z.im} :=
    (convex_halfSpace_im_gt _).isPreconnected
  have hf : AnalyticOnNhd ℂ (lap (UcG k b kp c σ F P)) {z : ℂ | -(σ / 4) < z.im} :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (lap_differentiableAt G.UcG_continuous eb hz).differentiableWithinAt) hSo
  have hg : AnalyticOnNhd ℂ P {z : ℂ | -(σ / 4) < z.im} :=
    DifferentiableOn.analyticOnNhd (fun z hz => by
      have hz' : -(σ / 4) < z.im := hz
      exact (G.Up_differentiableAt (by linarith)).differentiableWithinAt) hSo
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ = ((0 : ℝ) : ℂ) + ((-(σ / 8) : ℝ) : ℂ) * I := ⟨_, rfl⟩
  have hz₀im : z₀.im = -(σ / 8) := by rw [hz₀]; exact line_im _ _
  have hz₀S : z₀ ∈ {z : ℂ | -(σ / 4) < z.im} := by
    show -(σ / 4) < z₀.im
    rw [hz₀im]; linarith
  have hloc : ∀ᶠ z in 𝓝 z₀, lap (UcG k b kp c σ F P) z = P z := by
    have hO : IsOpen {z : ℂ | -(σ / 4) < z.im ∧ z.im < 0} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hm : z₀ ∈ {z : ℂ | -(σ / 4) < z.im ∧ z.im < 0} := by
      show -(σ / 4) < z₀.im ∧ z₀.im < 0
      rw [hz₀im]; constructor <;> linarith
    filter_upwards [hO.mem_nhds hm] with z hz
    have h := G.lap_UcG_line hz.1 hz.2 z.re
    have e : ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I = z := Complex.re_add_im z
    rwa [e] at h
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hSc hz₀S hloc hξ

/-- **The tip value is `lim s P(i s)`.** -/
theorem ViscPair.tip_tendsto :
    Tendsto (fun s : ℝ => (s : ℂ) * P ((s : ℂ) * I)) atTop (𝓝 (UcG k b kp c σ F P 0)) := by
  have hσ := G.hσ
  have hd := fun η : ℝ => G.decay (k := k) (b := b) η
  have eb : ExpBdd (UcG k b kp c σ F P) (phiC kp σ ch Nf Cp / 2) (-(σ / 4)) :=
    fun s _ => (hd s).1
  have eb' : ExpBdd (U1cG k b kp c σ F P) (phiC kp σ ch Nf Cp / 2) (-(σ / 4)) :=
    fun s _ => (hd s).2
  have hC : 0 ≤ phiC kp σ ch Nf Cp / 2 := eb.nonneg
  have hlim : Tendsto (fun s : ℝ => phiC kp σ ch Nf Cp / 2 / (s + σ / 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hz : Tendsto (fun s : ℝ => lap (U1cG k b kp c σ F P) ((s : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have him : ((s : ℂ) * I).im = s := by simp
    have := lap_norm_le eb' (ξ := (s : ℂ) * I) (by rw [him]; linarith)
    rw [him] at this
    rwa [sub_neg_eq_add] at this
  have hsum := (tendsto_const_nhds (x := UcG k b kp c σ F P 0)).add hz
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have him : ((s : ℂ) * I).im = s := by simp
  have hld := lap_deriv (fun t => G.UcG_hasDerivAt t) G.U1cG_continuous eb eb'
    (ξ := (s : ℂ) * I) (by rw [him]; linarith)
  rw [G.lap_UcG_upper (by rw [him]; linarith)] at hld
  linear_combination hld - (s : ℂ) * P ((s : ℂ) * I) * I_mul_I

end pair

end LatticeFracture

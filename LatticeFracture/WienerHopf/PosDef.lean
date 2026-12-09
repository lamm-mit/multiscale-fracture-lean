/-
# A positive transform ahead of the tip bounds the profile by its tip value

If `u` is continuous, decays exponentially on `[0, ∞)`, and the real part of its one-sided
transform `∫₀^∞ u(s) e^{i x s} ds` is nonnegative and integrable on the real axis, then
`|u(η)| ≤ u(0)` for all `η ≥ 0`.

Proof: the even extension `u(|s|)` has the full-line transform `2 Re` of the one-sided one,
which is nonnegative, so by Fourier inversion `u(|η|)` is an average of unimodular numbers
with a positive weight whose total mass is `u(0)`.

This is the step from a property of the transform to admissibility of a steady crack: the
tip stretch is the largest stretch ahead of the tip.
-/
import LatticeFracture.WienerHopf.Inversion
import LatticeFracture.WienerHopf.Laplace
import LatticeFracture.WienerHopf.LineTransform

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem lap_conj_real (u : ℝ → ℝ) (x : ℝ) :
    (starRingEnd ℂ) (lap (fun s => (u s : ℂ)) x)
      = ∫ s in Ioi (0 : ℝ), (u s : ℂ) * cexp (-(I * x * s)) := by
  unfold lap
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  beta_reduce
  rw [map_mul, conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, conj_I, conj_ofReal]
  ring

/-- The even extension of an exponentially decaying function is integrable. -/
theorem integrable_even_ext {u : ℝ → ℝ} {C δ : ℝ} (hc : Continuous u) (hδ : 0 < δ)
    (hb : ∀ s, 0 ≤ s → |u s| ≤ C * Real.exp (-δ * s)) :
    Integrable fun s : ℝ => (u |s| : ℂ) := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb 0 le_rfl)
    simpa using this
  have hG : Integrable ((Ici (0 : ℝ)).indicator fun s : ℝ => C * Real.exp (-δ * s)) := by
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (exp_neg_integrableOn_Ioi 0 hδ).const_mul C
  have hsum := hG.add hG.comp_neg
  refine hsum.mono' ((continuous_ofReal.comp (hc.comp continuous_abs)).aestronglyMeasurable)
    (Eventually.of_forall fun s => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := hb |s| (abs_nonneg s)
  simp only [Pi.add_apply]
  rcases le_or_gt 0 s with hs | hs
  · rw [indicator_of_mem (show s ∈ Ici (0 : ℝ) from hs)]
    have h2 : 0 ≤ (Ici (0 : ℝ)).indicator (fun s : ℝ => C * Real.exp (-δ * s)) (-s) :=
      indicator_nonneg (fun x _ => by positivity) _
    rw [abs_of_nonneg hs] at h1 ⊢
    linarith
  · rw [indicator_of_notMem (show s ∉ Ici (0 : ℝ) from not_le.mpr hs),
      indicator_of_mem (show -s ∈ Ici (0 : ℝ) from by simp; exact hs.le)]
    rw [abs_of_neg hs] at h1 ⊢
    linarith

/-- Full-line transform of the even extension: twice the real part of the one-sided
transform. -/
theorem even_ext_transform {u : ℝ → ℝ} {C δ : ℝ} (hc : Continuous u) (hδ : 0 < δ)
    (hb : ∀ s, 0 ≤ s → |u s| ≤ C * Real.exp (-δ * s)) (x : ℝ) :
    (∫ s : ℝ, (u |s| : ℂ) * cexp (I * x * s))
      = 2 * (((lap (fun s => (u s : ℂ)) x).re : ℝ) : ℂ) := by
  have hf := integrable_even_ext hc hδ hb
  have hfe : Integrable fun s : ℝ => (u |s| : ℂ) * cexp (I * x * s) := by
    refine hf.norm.mono' ((continuous_ofReal.comp (hc.comp continuous_abs)).mul
      (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [norm_mul, norm_cexp_I_mul]
    simp
  rw [← integral_add_compl measurableSet_Ioi hfe, compl_Ioi]
  have h1 : (∫ s in Ioi (0 : ℝ), (u |s| : ℂ) * cexp (I * x * s))
      = lap (fun s => (u s : ℂ)) x := by
    unfold lap
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    beta_reduce
    rw [abs_of_pos hs]
  have h2 : (∫ s in Iic (0 : ℝ), (u |s| : ℂ) * cexp (I * x * s))
      = (starRingEnd ℂ) (lap (fun s => (u s : ℂ)) x) := by
    have := integral_comp_neg_Iic (0 : ℝ) (fun y : ℝ => (u |y| : ℂ) * cexp (-(I * x * y)))
    rw [neg_zero] at this
    rw [lap_conj_real]
    have e1 : (∫ s in Iic (0 : ℝ), (u |s| : ℂ) * cexp (I * x * s))
        = ∫ s in Iic (0 : ℝ), (fun y : ℝ => (u |y| : ℂ) * cexp (-(I * x * y))) (-s) := by
      refine setIntegral_congr_fun measurableSet_Iic fun s _ => ?_
      beta_reduce
      rw [abs_neg]
      congr 2
      push_cast; ring
    rw [e1, this]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    beta_reduce
    rw [abs_of_pos hs]
  rw [h1, h2, Complex.add_conj]
  push_cast
  ring

/-- **A nonnegative transform bounds the profile by its value at the origin.** -/
theorem abs_le_of_re_lap_nonneg {u : ℝ → ℝ} {C δ : ℝ} (hc : Continuous u) (hδ : 0 < δ)
    (hb : ∀ s, 0 ≤ s → |u s| ≤ C * Real.exp (-δ * s))
    (hpos : ∀ x : ℝ, 0 ≤ (lap (fun s => (u s : ℂ)) x).re)
    (hint : Integrable fun x : ℝ => (lap (fun s => (u s : ℂ)) x).re) :
    ∀ η, 0 ≤ η → |u η| ≤ u 0 := by
  have hf := integrable_even_ext hc hδ hb
  have hfc : Continuous fun s : ℝ => (u |s| : ℂ) := continuous_ofReal.comp (hc.comp continuous_abs)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun x : ℝ => 2 * (((lap (fun s => (u s : ℂ)) x).re : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have hFi : Integrable F := by
    rw [hF]; exact (hint.ofReal).const_mul 2
  have hFt : ∀ x : ℝ, F x = ∫ s : ℝ, (u |s| : ℂ) * cexp (I * x * s) := fun x => by
    rw [even_ext_transform hc hδ hb x, hF]
  have hinv := fourier_inversion' hfc hf hFt hFi
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm : ∀ x : ℝ, ‖F x‖ = 2 * (lap (fun s => (u s : ℂ)) x).re := fun x => by
    rw [hF]; beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos x)]
    simp
  -- value at the origin
  have h0 : (u 0 : ℂ) = ((1 / (2 * Real.pi) * ∫ x : ℝ, 2 * (lap (fun s => (u s : ℂ)) x).re : ℝ) : ℂ) := by
    have := hinv 0
    beta_reduce at this
    rw [abs_zero] at this
    rw [this]
    have e : (∫ x : ℝ, F x * cexp (-(I * x * ((0 : ℝ) : ℂ))))
        = ((∫ x : ℝ, 2 * (lap (fun s => (u s : ℂ)) x).re : ℝ) : ℂ) := by
      rw [show ((∫ x : ℝ, 2 * (lap (fun s => (u s : ℂ)) x).re : ℝ) : ℂ)
        = ∫ x : ℝ, ((2 * (lap (fun s => (u s : ℂ)) x).re : ℝ) : ℂ) from integral_ofReal.symm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      rw [hF]
      simp
    rw [e]
    push_cast; ring
  have h0' : u 0 = 1 / (2 * Real.pi) * ∫ x : ℝ, 2 * (lap (fun s => (u s : ℂ)) x).re :=
    Complex.ofReal_injective h0
  intro η hη
  have h1 := hinv η
  beta_reduce at h1
  rw [abs_of_nonneg hη] at h1
  have h2 : ‖(u η : ℂ)‖ ≤ 1 / (2 * Real.pi) * ∫ x : ℝ, ‖F x‖ := by
    rw [h1, norm_mul]
    have e1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := norm_inv_two_pi
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [norm_mul, Complex.norm_exp]
    simp
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  rw [h0']
  refine h2.trans (le_of_eq ?_)
  congr 1
  exact integral_congr_ae (Eventually.of_forall hnorm)

/-- Real form of the inversion formula for the even extension: for `η ≥ 0`,
`u(η) = (1/2π) ∫ 2 Re F(x) cos(x η) dx`. -/
theorem even_ext_inversion {u : ℝ → ℝ} {C δ : ℝ} (hc : Continuous u) (hδ : 0 < δ)
    (hb : ∀ s, 0 ≤ s → |u s| ≤ C * Real.exp (-δ * s))
    (hint : Integrable fun x : ℝ => (lap (fun s => (u s : ℂ)) x).re) {η : ℝ} (hη : 0 ≤ η) :
    u η = 1 / (2 * Real.pi)
      * ∫ x : ℝ, 2 * (lap (fun s => (u s : ℂ)) x).re * Real.cos (x * η) := by
  have hf := integrable_even_ext hc hδ hb
  have hfc : Continuous fun s : ℝ => (u |s| : ℂ) := continuous_ofReal.comp (hc.comp continuous_abs)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun x : ℝ => 2 * (((lap (fun s => (u s : ℂ)) x).re : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have hFi : Integrable F := by
    rw [hF]; exact (hint.ofReal).const_mul 2
  have hFt : ∀ x : ℝ, F x = ∫ s : ℝ, (u |s| : ℂ) * cexp (I * x * s) := fun x => by
    rw [even_ext_transform hc hδ hb x, hF]
  have h1 := fourier_inversion' hfc hf hFt hFi η
  beta_reduce at h1
  rw [abs_of_nonneg hη] at h1
  have hGi : Integrable fun x : ℝ => F x * cexp (-(I * x * η)) := by
    refine hFi.norm.mono' (hFi.aestronglyMeasurable.mul (by fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_exp]
    simp
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h2
  rw [h2]
  have e1 : (1 / (2 * (Real.pi : ℂ)) * ∫ x : ℝ, F x * cexp (-(I * x * η))).re
      = 1 / (2 * Real.pi) * (∫ x : ℝ, F x * cexp (-(I * x * η))).re := by
    have : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  have e3 : (∫ x : ℝ, F x * cexp (-(I * x * η))).re
      = ∫ x : ℝ, (F x * cexp (-(I * x * η))).re := (integral_re hGi).symm
  rw [e1, e3]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [hF]
  have e2 : cexp (-(I * x * η)) = cexp (((-(x * η) : ℝ) : ℂ) * I) := by
    congr 1; push_cast; ring
  rw [e2, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  beta_reduce
  have e4 : (2 * (((lap (fun s => (u s : ℂ)) x).re : ℝ) : ℂ))
      * (((Real.cos (x * η) : ℝ) : ℂ) + ((-Real.sin (x * η) : ℝ) : ℂ) * I)
      = ((2 * (lap (fun s => (u s : ℂ)) x).re * Real.cos (x * η) : ℝ) : ℂ)
        + ((2 * (lap (fun s => (u s : ℂ)) x).re * -Real.sin (x * η) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e4, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

/-- **Strict form**: if moreover `u 0 > 0`, then `|u η| < u 0` for every `η > 0`. -/
theorem abs_lt_of_re_lap_nonneg {u : ℝ → ℝ} {C δ : ℝ} (hc : Continuous u) (hδ : 0 < δ)
    (hb : ∀ s, 0 ≤ s → |u s| ≤ C * Real.exp (-δ * s))
    (hpos : ∀ x : ℝ, 0 ≤ (lap (fun s => (u s : ℂ)) x).re)
    (hint : Integrable fun x : ℝ => (lap (fun s => (u s : ℂ)) x).re) (h0 : 0 < u 0) :
    ∀ η, 0 < η → |u η| < u 0 := by
  intro η hη
  by_contra hcon
  have hge : u 0 ≤ |u η| := not_lt.mp hcon
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun x : ℝ => (lap (fun s => (u s : ℂ)) x).re := ⟨_, rfl⟩
  have hpint : Integrable p := by rw [hp]; exact hint
  have hppos : ∀ x, 0 ≤ p x := fun x => by rw [hp]; exact hpos x
  have hI0 : u 0 = 1 / (2 * Real.pi) * ∫ x : ℝ, 2 * p x * Real.cos (x * 0) := by
    rw [hp]; exact even_ext_inversion hc hδ hb hint (le_refl (0 : ℝ))
  have hIη : u η = 1 / (2 * Real.pi) * ∫ x : ℝ, 2 * p x * Real.cos (x * η) := by
    rw [hp]; exact even_ext_inversion hc hδ hb hint hη.le
  -- the sign σ with σ u(η) = |u η|
  obtain ⟨σ, hσ, hσu⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * u η = |u η| := by
    rcases le_or_gt 0 (u η) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
  have hσabs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> simp
  have hcosint : Integrable fun x : ℝ => 2 * p x * Real.cos (x * η) := by
    refine (hpint.const_mul 2).norm.mono'
      ((hpint.const_mul 2).aestronglyMeasurable.mul (by fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have := Real.abs_cos_le_one (x * η)
    rw [Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) this
  have hwint : Integrable fun x : ℝ => 2 * p x * (1 - σ * Real.cos (x * η)) := by
    have := (hpint.const_mul 2).sub (hcosint.const_mul σ)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hwnn : ∀ x, 0 ≤ 2 * p x * (1 - σ * Real.cos (x * η)) := fun x => by
    have h1 : σ * Real.cos (x * η) ≤ 1 := by
      have := Real.abs_cos_le_one (x * η)
      have h2 : |σ * Real.cos (x * η)| ≤ 1 := by rw [abs_mul, hσabs, one_mul]; exact this
      exact (le_abs_self _).trans h2
    have := hppos x
    exact mul_nonneg (by linarith) (by linarith)
  have hwzero : ∫ x : ℝ, 2 * p x * (1 - σ * Real.cos (x * η)) = 0 := by
    have hsplit : (∫ x : ℝ, 2 * p x * (1 - σ * Real.cos (x * η)))
        = (∫ x : ℝ, 2 * p x * Real.cos (x * 0)) - σ * ∫ x : ℝ, 2 * p x * Real.cos (x * η) := by
      rw [← integral_const_mul, ← integral_sub]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp; ring
      · simpa using hpint.const_mul 2
      · exact hcosint.const_mul σ
    have hπ : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    have hle : (∫ x : ℝ, 2 * p x * (1 - σ * Real.cos (x * η))) ≤ 0 := by
      have h3 : 1 / (2 * Real.pi) * (∫ x : ℝ, 2 * p x * (1 - σ * Real.cos (x * η)))
          = u 0 - |u η| := by
        rw [hsplit, mul_sub, ← hI0, ← hσu, hIη]; ring
      have h4 : 1 / (2 * Real.pi) * (∫ x : ℝ, 2 * p x * (1 - σ * Real.cos (x * η))) ≤ 0 := by
        rw [h3]; linarith
      by_contra hpos'
      have := mul_pos hπ (not_le.mp hpos')
      linarith
    exact le_antisymm hle (integral_nonneg hwnn)
  have hae : (fun x : ℝ => 2 * p x * (1 - σ * Real.cos (x * η))) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hwnn hwint).mp hwzero
  -- the weight vanishes almost everywhere
  have hS : ({x : ℝ | Real.sin (x * η) = 0} : Set ℝ).Countable := by
    refine (Set.countable_range fun n : ℤ => (n : ℝ) * Real.pi / η).mono fun x hx => ?_
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hx
    exact ⟨n, by beta_reduce; rw [hn]; field_simp⟩
  have hpae : p =ᵐ[volume] 0 := by
    have hnull : ∀ᵐ x : ℝ, x ∉ {x : ℝ | Real.sin (x * η) = 0} :=
      measure_eq_zero_iff_ae_notMem.mp (hS.measure_zero volume)
    filter_upwards [hae, hnull] with x hx hxS
    simp only [Pi.zero_apply] at hx ⊢
    rcases mul_eq_zero.mp hx with h | h
    · linarith
    · exfalso
      apply hxS
      have hcos : σ * Real.cos (x * η) = 1 := by linarith
      have hsq : Real.cos (x * η) ^ 2 = 1 := by
        have : (σ * Real.cos (x * η)) ^ 2 = 1 := by rw [hcos]; ring
        rw [mul_pow] at this
        have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> ring
        rw [hσ2, one_mul] at this
        exact this
      have := Real.sin_sq_add_cos_sq (x * η)
      have hs : Real.sin (x * η) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp hs
  have hzero : (∫ x : ℝ, 2 * p x * Real.cos (x * 0)) = 0 := by
    rw [integral_eq_zero_of_ae]
    filter_upwards [hpae] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    rw [hx]; ring
  rw [hzero, mul_zero] at hI0
  linarith

end LatticeFracture

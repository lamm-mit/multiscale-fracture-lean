/-
# The momentum flux of the harmonic crack

For the harmonic steady crack the momentum flux through every point ahead of the tip equals
`k_p ∫₀^∞ U = -(k - b) ε` (`LatticeCrackSolution.momFlux_eq`, from the long-wave limit of the
Wiener–Hopf equation); for the normalized profile `Re UcF` this is `k_p`
(`WHData.momFlux_harm`).  This is the constant `μ` of `AffSol.momentum_rest`.
-/
import LatticeFracture.Fracture.MomentumLocal
import LatticeFracture.WienerHopf.Resistance
import LatticeFracture.WienerHopf.AheadBound

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem LatticeCrackSolution.momFlux_eq {k m kp w r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hb : m * w ^ 2 ≠ 0)
    {x : ℝ} (hx : 0 ≤ x) :
    momFlux k kp (m * w ^ 2) U U1 x = -(k - m * w ^ 2) * ε := by
  have hδ := h.δ_pos
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun s => (h.crack.deriv s).continuousAt
  have hH2 : ∀ x, x ∉ ({0} : Set ℝ) → 0 < x →
      HasDerivAt U1 (stiffRhs k kp U x / (m * w ^ 2)) x := by
    intro x hx0 hpos
    refine (h.crack.deriv2 x hpos.ne').congr_deriv ?_
    have e := h.crack.bonded x hpos
    have hm : x ∈ Ioi (0 : ℝ) := hpos
    simp only [stiffRhs, if_pos hm]
    rw [← e, mul_div_cancel_left₀ _ hb]
  have ha : Tendsto (fun η : ℝ => C * Real.exp (-δ * η)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => δ * η) atTop atTop := tendsto_id.const_mul_atTop hδ
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    simpa [Function.comp, neg_mul] using h2
  have t0 : Tendsto U atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with η hη
    rw [Real.norm_eq_abs]; exact (h.ahead η hη).1
  have t1 : Tendsto U1 atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with η hη
    rw [Real.norm_eq_abs]; exact (h.ahead η hη).2
  have hint : IntegrableOn U (Ioi 0) := by
    have hg : IntegrableOn (fun η : ℝ => |C| * Real.exp (-δ * η)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hδ).const_mul |C|
    refine Integrable.mono' hg hUc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun η hη => ?_)
    rw [Real.norm_eq_abs]
    exact ((h.ahead η (le_of_lt hη)).1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have hm := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have key := stiff_momFlux_eq_of_tendsto hb h.crack.deriv h.crack.cont1 (countable_singleton 0)
    hH2 t0 t1 hm hx
  rw [key]
  have hz := h.fwd_zero
  have hl : lap (fwd U) 0 = ((∫ s in Ioi (0 : ℝ), U s : ℝ) : ℂ) := by
    unfold lap fwd
    rw [show (∫ s in Ioi (0 : ℝ), (U s : ℂ) * cexp (I * 0 * s)) = ∫ s in Ioi (0 : ℝ), (U s : ℂ)
      from integral_congr_ae (Eventually.of_forall fun s => by simp)]
    exact integral_ofReal
  rw [hl] at hz
  have : ((kp * ∫ s in Ioi (0 : ℝ), U s : ℝ) : ℂ) = ((-(k - m * w ^ 2) * ε : ℝ) : ℂ) := by
    push_cast; exact hz
  exact_mod_cast this

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ}

/-- **The momentum flux of the normalized harmonic crack is `k_p`.** -/
theorem WHData.momFlux_harm (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) {x : ℝ} (hx : 0 ≤ x) :
    momFlux k kp b (fun η => (UcF k b kp σ Lp η).re) (fun η => (U1cF k b kp σ Lp η).re) x
      = kp := by
  have e : b * (1 : ℝ) ^ 2 = b := by ring
  have W' : WHData k (b * (1 : ℝ) ^ 2) kp ξ₁ ζ₁ σ B Lp Lm := by rw [e]; exact W
  obtain ⟨c₀, A, φ, C, U1, U2, sol⟩ := W'.solution_re
  have kd := W.kd
  have h1 : U1 = fun η => (U1cF k (b * (1 : ℝ) ^ 2) kp σ Lp η).re := funext fun η =>
    (sol.crack.deriv η).unique (hasDerivAt_re (W'.UcF_hasDerivAt η))
  have key := sol.momFlux_eq (by rw [e]; exact kd.hb.ne') hx
  rw [h1] at key
  simp only [e] at key
  rw [key]
  have : k - b ≠ 0 := by linarith [kd.hbk]
  field_simp

end LatticeFracture

/-
# Bounds on a one-sided transform on the real axis

Generic estimates used for the explicit soft-glue threshold:

* `lap_real_norm_le`: on the real axis, `‖lap f x‖ ≤ ∫₀^∞ ‖f‖`.
* `integral_tail_le`: `∫_S^∞ ‖f‖ ≤ Q/√S` if `∫_S^∞ (s ‖f s‖)² ≤ Q²` (Cauchy–Schwarz in the form
  of a weighted arithmetic–geometric mean inequality).
* `integral_norm_le_split`: `∫₀^∞ ‖f‖ ≤ S P + Q/√S` if `‖f‖ ≤ P` on `[0, S]`.
* `plancherel_inv`: `∫ ‖g‖² = 2π ∫ ‖μ‖²` for `μ(s) = (1/2π) ∫ g(x) e^{-ixs} dx`, when `g` and `μ`
  are integrable and `g` is continuous.
-/
import LatticeFracture.WienerHopf.Laplace
import LatticeFracture.WienerHopf.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem lap_real_norm_le (f : ℝ → ℂ) (x : ℝ) : ‖lap f x‖ ≤ ∫ s in Ioi (0 : ℝ), ‖f s‖ := by
  unfold lap
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [norm_mul, norm_cexp_I_mul]
  simp

theorem rpow_neg_two_eq {s : ℝ} (hs : 0 < s) : s ^ (-2 : ℝ) = (s⁻¹) ^ 2 := by
  rw [Real.rpow_neg hs.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]

theorem integral_tail_le {f : ℝ → ℂ} {S Q : ℝ} (hf : Continuous f) (hS : 0 < S) (hQ : 0 < Q)
    (hi : IntegrableOn (fun s => (s * ‖f s‖) ^ 2) (Ioi S))
    (hle : ∫ s in Ioi S, (s * ‖f s‖) ^ 2 ≤ Q ^ 2) :
    IntegrableOn (fun s => ‖f s‖) (Ioi S) ∧ ∫ s in Ioi S, ‖f s‖ ≤ Q / Real.sqrt S := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (Q * Real.sqrt S) := ⟨_, rfl⟩
  have hsq : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hp : IntegrableOn (fun s : ℝ => s ^ (-2 : ℝ)) (Ioi S) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hS
  have hpv : ∫ s in Ioi S, s ^ (-2 : ℝ) = S⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hS]
    have : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    ring
  have hdom : IntegrableOn (fun s => θ / 2 * (s * ‖f s‖) ^ 2 + 1 / (2 * θ) * s ^ (-2 : ℝ)) (Ioi S) :=
    (hi.const_mul _).add (hp.const_mul _)
  have hpt : ∀ s ∈ Ioi S, ‖f s‖ ≤ θ / 2 * (s * ‖f s‖) ^ 2 + 1 / (2 * θ) * s ^ (-2 : ℝ) := by
    intro s hs
    have hs0 : 0 < s := hS.trans hs
    rw [rpow_neg_two_eq hs0]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s * ‖f s‖ := ⟨_, rfl⟩
    have e : ‖f s‖ = u * s⁻¹ := by rw [hu]; field_simp
    rw [← hu, e]
    have h1 : 0 ≤ (θ * u - s⁻¹) ^ 2 := sq_nonneg _
    have h2 : u * s⁻¹ * (2 * θ) ≤ θ ^ 2 * u ^ 2 + (s⁻¹) ^ 2 := by nlinarith
    have h3 : θ / 2 * u ^ 2 + 1 / (2 * θ) * s⁻¹ ^ 2 = (θ ^ 2 * u ^ 2 + (s⁻¹) ^ 2) / (2 * θ) := by
      field_simp
    rw [h3, le_div_iff₀ (by positivity)]
    exact h2
  have hint : IntegrableOn (fun s => ‖f s‖) (Ioi S) := by
    refine Integrable.mono' hdom hf.norm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hpt s hs
  refine ⟨hint, ?_⟩
  have h1 : ∫ s in Ioi S, ‖f s‖
      ≤ ∫ s in Ioi S, (θ / 2 * (s * ‖f s‖) ^ 2 + 1 / (2 * θ) * s ^ (-2 : ℝ)) :=
    setIntegral_mono_on hint hdom measurableSet_Ioi hpt
  have h2 : ∫ s in Ioi S, (θ / 2 * (s * ‖f s‖) ^ 2 + 1 / (2 * θ) * s ^ (-2 : ℝ))
      = θ / 2 * (∫ s in Ioi S, (s * ‖f s‖) ^ 2) + 1 / (2 * θ) * S⁻¹ := by
    rw [integral_add (hi.const_mul _) (hp.const_mul _), integral_const_mul, integral_const_mul,
      hpv]
  have h3 : θ / 2 * (∫ s in Ioi S, (s * ‖f s‖) ^ 2) ≤ θ / 2 * Q ^ 2 :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have h4 : θ / 2 * Q ^ 2 + 1 / (2 * θ) * S⁻¹ = Q / Real.sqrt S := by
    have hSs : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
    rw [hθ]
    field_simp
    nlinarith
  linarith

theorem integral_norm_le_split {f : ℝ → ℂ} {S P Q : ℝ} (hf : Continuous f) (hS : 0 < S)
    (hQ : 0 < Q) (hP : ∀ s ∈ Icc 0 S, ‖f s‖ ≤ P)
    (hi : IntegrableOn (fun s => (s * ‖f s‖) ^ 2) (Ioi S))
    (hle : ∫ s in Ioi S, (s * ‖f s‖) ^ 2 ≤ Q ^ 2) :
    IntegrableOn (fun s => ‖f s‖) (Ioi 0) ∧ ∫ s in Ioi (0 : ℝ), ‖f s‖ ≤ S * P + Q / Real.sqrt S := by
  obtain ⟨ht, hQb⟩ := integral_tail_le hf hS hQ hi hle
  have hc : IntegrableOn (fun s => ‖f s‖) (Ioc 0 S) :=
    (hf.norm.integrableOn_Icc (a := 0) (b := S)).mono_set Ioc_subset_Icc_self
  have hU : Ioc 0 S ∪ Ioi S = Ioi 0 := Ioc_union_Ioi_eq_Ioi hS.le
  have hall : IntegrableOn (fun s => ‖f s‖) (Ioi 0) := by rw [← hU]; exact hc.union ht
  refine ⟨hall, ?_⟩
  rw [← hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hc ht]
  have h1 : ∫ s in Ioc 0 S, ‖f s‖ ≤ ∫ _s in Ioc 0 S, P := by
    refine setIntegral_mono_on hc (integrableOn_const (by simp)) measurableSet_Ioc
      fun s hs => hP s (Ioc_subset_Icc_self hs)
  have h2 : ∫ _s in Ioc 0 S, P = S * P := by
    rw [setIntegral_const]
    simp [hS.le]
  linarith

theorem norm_cexp_neg_I_mul' (x s : ℝ) : ‖cexp (-(I * (x : ℂ) * (s : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- **Plancherel** for an integrable pair: if `μ(s) = (1/2π) ∫ g(x) e^{-ixs} dx` with `g`
continuous and integrable and `μ` integrable, then `∫ ‖g‖² = 2π ∫ ‖μ‖²`. -/
theorem plancherel_inv {g μ : ℝ → ℂ} (hc : Continuous g) (hi : Integrable g)
    (hμ : ∀ s : ℝ, μ s = 1 / (2 * Real.pi) * ∫ x : ℝ, g x * cexp (-(I * x * s)))
    (hμi : Integrable μ) :
    (∫ x : ℝ, g x * (starRingEnd ℂ) (g x))
      = 2 * Real.pi * ∫ s : ℝ, μ s * (starRingEnd ℂ) (μ s) := by
  have hπc : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hinv : ∀ x : ℝ, g x = ∫ s : ℝ, μ s * cexp (I * x * s) :=
    fourier_inversion hc hi hμ hμi
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ → ℂ,
      K = fun x s => g x * (starRingEnd ℂ) (μ s) * cexp (-(I * x * s)) := ⟨_, rfl⟩
  have hcexp : ∀ x s : ℝ, (starRingEnd ℂ) (cexp (I * x * s)) = cexp (-(I * x * s)) := by
    intro x s
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have h1 : ∀ x : ℝ, g x * (starRingEnd ℂ) (g x) = ∫ s : ℝ, K x s := by
    intro x
    have e : (starRingEnd ℂ) (g x) = ∫ s : ℝ, (starRingEnd ℂ) (μ s) * cexp (-(I * x * s)) := by
      conv_lhs => rw [hinv x]
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [map_mul, hcexp]
    rw [e, ← integral_const_mul, hK]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    ring
  have h2 : ∀ s : ℝ, (∫ x : ℝ, K x s) = 2 * Real.pi * (μ s * (starRingEnd ℂ) (μ s)) := by
    intro s
    have e : (∫ x : ℝ, g x * cexp (-(I * x * s))) = 2 * Real.pi * μ s := by
      rw [hμ s, ← mul_assoc, mul_one_div_cancel hπc, one_mul]
    have e2 : (∫ x : ℝ, K x s)
        = (starRingEnd ℂ) (μ s) * ∫ x : ℝ, g x * cexp (-(I * x * s)) := by
      rw [← integral_const_mul, hK]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      ring
    rw [e2, e]
    ring
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => g z.1 * (starRingEnd ℂ) (μ z.2))
      (volume.prod volume) :=
    (hi.aestronglyMeasurable.comp_fst).mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable hμi.aestronglyMeasurable).comp_snd)
  have hprod : Integrable (fun z : ℝ × ℝ => ‖g z.1‖ * ‖μ z.2‖) (volume.prod volume) :=
    hi.norm.mul_prod hμi.norm
  have hKi : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine Integrable.mono' hprod ?_ (Eventually.of_forall fun z => ?_)
    · rw [hK]
      have hcont : Continuous fun z : ℝ × ℝ => cexp (-(I * (z.1 : ℂ) * (z.2 : ℂ))) := by
        fun_prop
      exact hmeas.mul hcont.aestronglyMeasurable
    · rw [hK]
      simp only [Function.uncurry]
      rw [norm_mul, norm_mul, norm_cexp_neg_I_mul', RCLike.norm_conj]
      simp
  calc (∫ x : ℝ, g x * (starRingEnd ℂ) (g x)) = ∫ x : ℝ, ∫ s : ℝ, K x s :=
        integral_congr_ae (Eventually.of_forall h1)
    _ = ∫ s : ℝ, ∫ x : ℝ, K x s := integral_integral_swap hKi
    _ = ∫ s : ℝ, 2 * Real.pi * (μ s * (starRingEnd ℂ) (μ s)) :=
        integral_congr_ae (Eventually.of_forall h2)
    _ = 2 * Real.pi * ∫ s : ℝ, μ s * (starRingEnd ℂ) (μ s) := integral_const_mul _ _

end LatticeFracture

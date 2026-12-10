/-
# A Laplace multiplier acts as a convolution

If `T` is in the class `‖T(s)‖ ≤ C e^{r s}` and `G` is bounded by `C_G/(1 + x²)` on the line
`Im ξ = y` with `r < y`, then

  `invT (lap T · G) y η = ∫₀^∞ T(s) · invT G y (η - s) ds`.

So a response whose transform is `lap T` times the transform of a known profile is an average
of shifted copies of that profile, and is bounded by `‖T‖₁` times the size of the profile:
for every `η`, ahead of the tip as well as behind it.
-/
import LatticeFracture.WienerHopf.LineTransform
import LatticeFracture.WienerHopf.Laplace

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem invT_lap_mul {T : ℝ → ℂ} {G : ℂ → ℂ} {C r y CG : ℝ} (hT : Continuous T)
    (hb : ExpBdd T C r) (hy : r < y) (hG : LineBdd G y CG) (η : ℝ) :
    invT (fun ξ => lap T ξ * G ξ) y η = ∫ s in Ioi (0 : ℝ), T s * invT G y (η - s) := by
  have hC : 0 ≤ C := hb.nonneg
  have hCG : 0 ≤ CG := by
    have := (norm_nonneg _).trans (hG.bdd 0)
    simpa using this
  set K : ℝ → ℝ → ℂ := fun x s =>
    T s * cexp (I * ((x : ℂ) + y * I) * s) * G ((x : ℂ) + y * I)
      * cexp (-(I * ((x : ℂ) + y * I) * η)) with hK
  have hn1 : ∀ (x s : ℝ), ‖cexp (I * ((x : ℂ) + y * I) * s)‖ = Real.exp (-(y * s)) := by
    intro x s
    rw [Complex.norm_exp]; congr 1; simp
  have hn2 : ∀ (x t : ℝ), ‖cexp (-(I * ((x : ℂ) + y * I) * t))‖ = Real.exp (y * t) := by
    intro x t
    rw [Complex.norm_exp]; congr 1; simp
  -- integrability on the product
  have hg1 : Integrable (fun x : ℝ => CG / (1 + x ^ 2) * Real.exp (y * η)) :=
    (integrable_bound_inv CG).mul_const _
  have hg2 : Integrable (fun s : ℝ => C * Real.exp (-(y - r) * s)) (volume.restrict (Ioi 0)) :=
    (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hy)).const_mul C
  have hprod : Integrable (fun z : ℝ × ℝ =>
      (CG / (1 + z.1 ^ 2) * Real.exp (y * η)) * (C * Real.exp (-(y - r) * z.2)))
      (volume.prod (volume.restrict (Ioi 0))) := hg1.mul_prod hg2
  have hcont : Continuous (Function.uncurry K) := by
    have c1 : Continuous fun z : ℝ × ℝ => T z.2 := hT.comp continuous_snd
    have c2 : Continuous fun z : ℝ × ℝ => G ((z.1 : ℂ) + y * I) := hG.cont.comp continuous_fst
    have c3 : Continuous fun z : ℝ × ℝ => cexp (I * ((z.1 : ℂ) + y * I) * z.2) := by fun_prop
    have c4 : Continuous fun z : ℝ × ℝ => cexp (-(I * ((z.1 : ℂ) + y * I) * η)) := by fun_prop
    exact ((c1.mul c3).mul c2).mul c4
  have hKi : Integrable (Function.uncurry K) (volume.prod (volume.restrict (Ioi 0))) := by
    refine Integrable.mono' hprod hcont.aestronglyMeasurable ?_
    have e : (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))
        = ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).mpr
      (Eventually.of_forall fun z hz => ?_)
    have hz2 : 0 < z.2 := hz.2
    simp only [Function.uncurry, hK]
    rw [norm_mul, norm_mul, norm_mul, hn1, hn2]
    have a1 := hb z.2 hz2.le
    have a2 := hG.bdd z.1
    have e2 : Real.exp (-(y - r) * z.2) = Real.exp (r * z.2) * Real.exp (-(y * z.2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e2]
    calc ‖T z.2‖ * Real.exp (-(y * z.2)) * ‖G ((z.1 : ℂ) + y * I)‖ * Real.exp (y * η)
        ≤ (C * Real.exp (r * z.2)) * Real.exp (-(y * z.2)) * (CG / (1 + z.1 ^ 2))
            * Real.exp (y * η) := by
          gcongr
      _ = CG / (1 + z.1 ^ 2) * Real.exp (y * η)
            * (C * (Real.exp (r * z.2) * Real.exp (-(y * z.2)))) := by ring
  have h1 : ∀ x : ℝ, (∫ s in Ioi (0 : ℝ), K x s)
      = lap T ((x : ℂ) + y * I) * G ((x : ℂ) + y * I)
        * cexp (-(I * ((x : ℂ) + y * I) * η)) := by
    intro x
    unfold lap
    rw [← integral_mul_const, ← integral_mul_const]
  have h2 : ∀ s : ℝ, (∫ x : ℝ, K x s) = T s * (2 * Real.pi * invT G y (η - s)) := by
    intro s
    unfold invT
    have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have := Real.pi_pos
      exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
    rw [← mul_assoc (2 * (Real.pi : ℂ)), mul_one_div_cancel hπ, one_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hK]
    have e : cexp (-(I * ((x : ℂ) + y * I) * ((η - s : ℝ) : ℂ)))
        = cexp (I * ((x : ℂ) + y * I) * s) * cexp (-(I * ((x : ℂ) + y * I) * η)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e]; ring
  have hπ' : (1 / (2 * (Real.pi : ℂ))) * (2 * Real.pi) = 1 := by
    have := Real.pi_pos
    have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
    field_simp
  calc invT (fun ξ => lap T ξ * G ξ) y η
      = 1 / (2 * Real.pi) * ∫ x : ℝ, ∫ s in Ioi (0 : ℝ), K x s := by
        unfold invT
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (h1 x).symm
    _ = 1 / (2 * Real.pi) * ∫ s in Ioi (0 : ℝ), ∫ x : ℝ, K x s := by
        rw [integral_integral_swap hKi]
    _ = 1 / (2 * Real.pi) * ∫ s in Ioi (0 : ℝ), T s * (2 * Real.pi * invT G y (η - s)) := by
        congr 1
        exact integral_congr_ae (Eventually.of_forall h2)
    _ = ∫ s in Ioi (0 : ℝ), T s * invT G y (η - s) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp only
        linear_combination (T s * invT G y (η - s)) * hπ'

/-- **Size of a convolution response**: if the profile `invT G y` is bounded by `h` on
`(-∞, η]`, the response at `η` is at most `C/(-r) · h`. -/
theorem invT_lap_mul_le {T : ℝ → ℂ} {G : ℂ → ℂ} {C r y CG h : ℝ} (hT : Continuous T)
    (hb : ExpBdd T C r) (hr : r < 0) (hy : r < y) (hG : LineBdd G y CG) {η : ℝ}
    (hh : ∀ t, t ≤ η → ‖invT G y t‖ ≤ h) :
    ‖invT (fun ξ => lap T ξ * G ξ) y η‖ ≤ C / (-r) * h := by
  have hC : 0 ≤ C := hb.nonneg
  rw [invT_lap_mul hT hb hy hG η]
  have hg : IntegrableOn (fun s : ℝ => C * Real.exp (r * s) * h) (Ioi 0) := by
    have := ((exp_neg_integrableOn_Ioi 0 (neg_pos.mpr hr)).const_mul C).mul_const h
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp
  have hbound : ∀ s ∈ Ioi (0 : ℝ), ‖T s * invT G y (η - s)‖ ≤ C * Real.exp (r * s) * h := by
    intro s hs
    have hs0 : 0 < s := hs
    rw [norm_mul]
    have a1 := hb s hs0.le
    have a2 := hh (η - s) (by linarith)
    exact mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
  have := norm_integral_le_of_norm_le hg
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound))
  refine this.trans (le_of_eq ?_)
  rw [integral_mul_const, integral_const_mul, integral_exp_mul_Ioi hr 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

end LatticeFracture

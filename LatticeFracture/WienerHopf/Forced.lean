/-
# The transformed lattice equation on a half-line, with a force

`lap_symbol` with a force term `g` on the right side of the lattice equation.  This is the
first step of the representation of a crack tip that is driven by forces behind it.
-/
import LatticeFracture.WienerHopf.Transform
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- A solution of the lattice equation with foundation stiffness `q` and force `g` on `s > 0`. -/
structure ForcedHalfLine (k m w q : ℝ) (V V1 V2 g : ℝ → ℂ) : Prop where
  deriv : ∀ s, HasDerivAt V (V1 s) s
  deriv2 : ∀ s, 0 < s → HasDerivAt V1 (V2 s) s
  cont1 : Continuous V1
  eq : ∀ s, 0 < s →
    m * w ^ 2 * V2 s = k * (V (s + 1) - 2 * V s + V (s - 1)) - q * V s + g s

section

variable {k m w q : ℝ} {V V1 V2 g : ℝ → ℂ}

theorem ForcedHalfLine.cont (h : ForcedHalfLine k m w q V V1 V2 g) : Continuous V :=
  continuous_iff_continuousAt.mpr fun s => (h.deriv s).continuousAt

/-- Without force this is a `HalfLineSolution`. -/
theorem HalfLineSolution.forced (h : HalfLineSolution k m w q V V1 V2) :
    ForcedHalfLine k m w q V V1 V2 (fun _ => 0) :=
  ⟨h.deriv, h.deriv2, h.cont1, fun s hs => by rw [h.eq s hs]; ring⟩

theorem thetaFun_hasDerivAt_forced (h : ForcedHalfLine k m w q V V1 V2 g) (ξ : ℂ) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (thetaFun k m w V V1 ξ)
      (-((q + hsym k m w ξ) * (V s * cexp (I * ξ * s))) + g s * cexp (I * ξ * s)) s := by
  have hVc := h.cont
  have hfB : Continuous (fun t : ℝ => V t * cexp (I * ξ * (t - 1))) := by fun_prop
  have hfC : Continuous (fun t : ℝ => V t * cexp (I * ξ * (t + 1))) := by fun_prop
  have hA : HasDerivAt (fun s : ℝ => cexp (I * ξ * s) * (V1 s - I * ξ * V s))
      (I * ξ * cexp (I * ξ * s) * (V1 s - I * ξ * V s)
        + cexp (I * ξ * s) * (V2 s - I * ξ * V1 s)) s :=
    (hasDerivAt_cexp_I_mul ξ s).mul ((h.deriv2 s hs).sub ((h.deriv s).const_mul (I * ξ)))
  have hB := hasDerivAt_integral_right hfB s
  have hC := hasDerivAt_integral_left hfC s
  have hall : HasDerivAt (thetaFun k m w V V1 ξ) _ s :=
    (hA.const_mul ((m : ℂ) * w ^ 2)).sub ((hB.sub hC).const_mul (k : ℂ))
  refine hall.congr_deriv ?_
  have e1 : cexp (I * ξ * ((s + 1 : ℝ) - 1)) = cexp (I * ξ * s) := by
    congr 1; push_cast; ring
  have e2 : cexp (I * ξ * ((s : ℂ) - 1)) = cexp (I * ξ * s) * cexp (-(I * ξ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e3 : cexp (I * ξ * ((s : ℂ) + 1)) = cexp (I * ξ * s) * cexp (I * ξ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e4 : cexp (I * ξ * ((s - 1 : ℝ) + 1)) = cexp (I * ξ * s) := by
    congr 1; push_cast; ring
  simp only [e1, e4]
  rw [e2, e3]
  unfold hsym
  have he := h.eq s hs
  have I2 : I ^ 2 = -1 := Complex.I_sq
  linear_combination (cexp (I * ξ * s)) * he
    - (m * w ^ 2 * cexp (I * ξ * s) * ξ ^ 2 * V s) * I2

/-- **Transformed lattice equation on a half-line, with a force.** -/
theorem lap_symbol_forced (h : ForcedHalfLine k m w q V V1 V2 g) (hgc : Continuous g)
    {C a : ℝ} (hb : ExpBdd V C a) (hb1 : ExpBdd V1 C a) (hg : ExpBdd g C a) {ξ : ℂ}
    (hξ : a < ξ.im) :
    (q + hsym k m w ξ) * lap V ξ = tipData k m w V V1 ξ + lap g ξ := by
  have hVc := h.cont
  have hint := lap_integrableOn hVc hb hξ
  have hgi := lap_integrableOn hgc hg hξ
  have hlimV := tendsto_lap_integrand hb hξ
  have hlimV1 := tendsto_lap_integrand hb1 hξ
  have hlim : Tendsto (thetaFun k m w V V1 ξ) atTop (𝓝 0) := by
    have hA : Tendsto (fun s : ℝ => cexp (I * ξ * s) * (V1 s - I * ξ * V s)) atTop (𝓝 0) := by
      have := hlimV1.sub (hlimV.const_mul (I * ξ))
      simp only [mul_zero, sub_zero] at this
      refine this.congr fun s => by ring
    have hfB : Tendsto (fun t : ℝ => V t * cexp (I * ξ * (t - 1))) atTop (𝓝 0) := by
      have := hlimV.mul_const (cexp (-(I * ξ)))
      rw [zero_mul] at this
      refine this.congr fun t => ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    have hfC : Tendsto (fun t : ℝ => V t * cexp (I * ξ * (t + 1))) atTop (𝓝 0) := by
      have := hlimV.mul_const (cexp (I * ξ))
      rw [zero_mul] at this
      refine this.congr fun t => ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    have hB := tendsto_integral_window hfB 0 1
    have hC := tendsto_integral_window hfC (-1) 0
    have := (hA.const_mul ((m : ℂ) * w ^ 2)).sub ((hB.sub hC).const_mul (k : ℂ))
    simp only [mul_zero, sub_zero] at this
    refine this.congr fun s => ?_
    unfold thetaFun
    simp only [add_zero, ← sub_eq_add_neg]
  have hi1 : IntegrableOn (fun s : ℝ => -((q + hsym k m w ξ) * (V s * cexp (I * ξ * s))))
      (Ioi 0) := (hint.const_mul (q + hsym k m w ξ)).neg
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (thetaFun_continuous hVc h.cont1 ξ).continuousAt.continuousWithinAt
    (fun s (hs : s ∈ Ioi (0 : ℝ)) => thetaFun_hasDerivAt_forced h ξ (mem_Ioi.mp hs))
    (hi1.add hgi) hlim
  have e : (∫ s in Ioi (0 : ℝ), (-((q + hsym k m w ξ) * (V s * cexp (I * ξ * s)))
      + g s * cexp (I * ξ * s))) = -((q + hsym k m w ξ) * ∫ s in Ioi (0 : ℝ), V s * cexp (I * ξ * s))
        + ∫ s in Ioi (0 : ℝ), g s * cexp (I * ξ * s) := by
    rw [integral_add hi1 hgi, integral_neg, integral_const_mul]
  rw [e, thetaFun_zero] at key
  unfold lap
  linear_combination -key

/-- A solution of the lattice equation with a force, twice differentiable off a set `E`
(the points where the force jumps). -/
structure ForcedHalfLineOff (k m w q : ℝ) (E : Set ℝ) (V V1 V2 g : ℝ → ℂ) : Prop where
  deriv : ∀ s, HasDerivAt V (V1 s) s
  deriv2 : ∀ s, 0 < s → s ∉ E → HasDerivAt V1 (V2 s) s
  cont1 : Continuous V1
  eq : ∀ s, 0 < s → s ∉ E →
    m * w ^ 2 * V2 s = k * (V (s + 1) - 2 * V s + V (s - 1)) - q * V s + g s

theorem ForcedHalfLineOff.cont {E : Set ℝ} (h : ForcedHalfLineOff k m w q E V V1 V2 g) :
    Continuous V :=
  continuous_iff_continuousAt.mpr fun s => (h.deriv s).continuousAt

theorem thetaFun_hasDerivAt_forcedOff {E : Set ℝ} (h : ForcedHalfLineOff k m w q E V V1 V2 g)
    (ξ : ℂ) {s : ℝ} (hs : 0 < s) (hE : s ∉ E) :
    HasDerivAt (thetaFun k m w V V1 ξ)
      (-((q + hsym k m w ξ) * (V s * cexp (I * ξ * s))) + g s * cexp (I * ξ * s)) s := by
  have hVc := h.cont
  have hfB : Continuous (fun t : ℝ => V t * cexp (I * ξ * (t - 1))) := by fun_prop
  have hfC : Continuous (fun t : ℝ => V t * cexp (I * ξ * (t + 1))) := by fun_prop
  have hA : HasDerivAt (fun s : ℝ => cexp (I * ξ * s) * (V1 s - I * ξ * V s))
      (I * ξ * cexp (I * ξ * s) * (V1 s - I * ξ * V s)
        + cexp (I * ξ * s) * (V2 s - I * ξ * V1 s)) s :=
    (hasDerivAt_cexp_I_mul ξ s).mul ((h.deriv2 s hs hE).sub ((h.deriv s).const_mul (I * ξ)))
  have hB := hasDerivAt_integral_right hfB s
  have hC := hasDerivAt_integral_left hfC s
  have hall : HasDerivAt (thetaFun k m w V V1 ξ) _ s :=
    (hA.const_mul ((m : ℂ) * w ^ 2)).sub ((hB.sub hC).const_mul (k : ℂ))
  refine hall.congr_deriv ?_
  have e1 : cexp (I * ξ * ((s + 1 : ℝ) - 1)) = cexp (I * ξ * s) := by
    congr 1; push_cast; ring
  have e2 : cexp (I * ξ * ((s : ℂ) - 1)) = cexp (I * ξ * s) * cexp (-(I * ξ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e3 : cexp (I * ξ * ((s : ℂ) + 1)) = cexp (I * ξ * s) * cexp (I * ξ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e4 : cexp (I * ξ * ((s - 1 : ℝ) + 1)) = cexp (I * ξ * s) := by
    congr 1; push_cast; ring
  simp only [e1, e4]
  rw [e2, e3]
  unfold hsym
  have he := h.eq s hs hE
  have I2 : I ^ 2 = -1 := Complex.I_sq
  linear_combination (cexp (I * ξ * s)) * he
    - (m * w ^ 2 * cexp (I * ξ * s) * ξ ^ 2 * V s) * I2


/-- **Transformed lattice equation on a half-line, with a force that may jump on a countable
set.** -/
theorem lap_symbol_forcedOff {E : Set ℝ} (hE : E.Countable)
    (h : ForcedHalfLineOff k m w q E V V1 V2 g) {C a : ℝ} (hb : ExpBdd V C a)
    (hb1 : ExpBdd V1 C a) {ξ : ℂ} (hξ : a < ξ.im)
    (hgi : IntegrableOn (fun s : ℝ => g s * cexp (I * ξ * s)) (Ioi 0)) :
    (q + hsym k m w ξ) * lap V ξ = tipData k m w V V1 ξ + lap g ξ := by
  have hVc := h.cont
  have hint := lap_integrableOn hVc hb hξ
  have hlimV := tendsto_lap_integrand hb hξ
  have hlimV1 := tendsto_lap_integrand hb1 hξ
  have hlim : Tendsto (thetaFun k m w V V1 ξ) atTop (𝓝 0) := by
    have hA : Tendsto (fun s : ℝ => cexp (I * ξ * s) * (V1 s - I * ξ * V s)) atTop (𝓝 0) := by
      have := hlimV1.sub (hlimV.const_mul (I * ξ))
      simp only [mul_zero, sub_zero] at this
      refine this.congr fun s => by ring
    have hfB : Tendsto (fun t : ℝ => V t * cexp (I * ξ * (t - 1))) atTop (𝓝 0) := by
      have := hlimV.mul_const (cexp (-(I * ξ)))
      rw [zero_mul] at this
      refine this.congr fun t => ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    have hfC : Tendsto (fun t : ℝ => V t * cexp (I * ξ * (t + 1))) atTop (𝓝 0) := by
      have := hlimV.mul_const (cexp (I * ξ))
      rw [zero_mul] at this
      refine this.congr fun t => ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    have hB := tendsto_integral_window hfB 0 1
    have hC := tendsto_integral_window hfC (-1) 0
    have := (hA.const_mul ((m : ℂ) * w ^ 2)).sub ((hB.sub hC).const_mul (k : ℂ))
    simp only [mul_zero, sub_zero] at this
    refine this.congr fun s => ?_
    unfold thetaFun
    simp only [add_zero, ← sub_eq_add_neg]
  have hi1 : IntegrableOn (fun s : ℝ => -((q + hsym k m w ξ) * (V s * cexp (I * ξ * s))))
      (Ioi 0) := (hint.const_mul (q + hsym k m w ξ)).neg
  have hF := hi1.add hgi
  have hΘc := thetaFun_continuous (k := k) (m := m) (w := w) hVc h.cont1 ξ
  have hfin : ∀ B : ℝ, 0 ≤ B →
      (∫ s in (0 : ℝ)..B, (-((q + hsym k m w ξ) * (V s * cexp (I * ξ * s)))
        + g s * cexp (I * ξ * s)))
        = thetaFun k m w V V1 ξ B - thetaFun k m w V V1 ξ 0 := fun B hB =>
    integral_eq_of_hasDerivAt_off_countable_of_le _ _ hB hE hΘc.continuousOn
      (fun x hx => thetaFun_hasDerivAt_forcedOff h ξ hx.1.1 hx.2)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mpr
        (hF.mono_set Ioc_subset_Ioi_self))
  have ht1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hF tendsto_id
  have ht2 : Tendsto (fun B : ℝ => thetaFun k m w V V1 ξ B - thetaFun k m w V V1 ξ 0) atTop
      (𝓝 (0 - thetaFun k m w V V1 ξ 0)) := hlim.sub tendsto_const_nhds
  have key := tendsto_nhds_unique (ht1.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB
    exact hfin B hB)) ht2
  have e : (∫ s in Ioi (0 : ℝ), (-((q + hsym k m w ξ) * (V s * cexp (I * ξ * s)))
      + g s * cexp (I * ξ * s))) = -((q + hsym k m w ξ) * ∫ s in Ioi (0 : ℝ), V s * cexp (I * ξ * s))
        + ∫ s in Ioi (0 : ℝ), g s * cexp (I * ξ * s) := by
    rw [integral_add hi1 hgi, integral_neg, integral_const_mul]
  have key' : -((q + hsym k m w ξ) * ∫ s in Ioi (0 : ℝ), V s * cexp (I * ξ * s))
        + (∫ s in Ioi (0 : ℝ), g s * cexp (I * ξ * s)) = 0 - thetaFun k m w V V1 ξ 0 := by
    rw [← e]; exact key
  rw [thetaFun_zero] at key'
  unfold lap
  linear_combination -key'

end

end LatticeFracture

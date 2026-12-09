/-
# Transform of the lattice equation on a half-line

For a function `V` on the line that satisfies, for `s > 0`,

  `m w² V''(s) = k (V(s+1) - 2 V(s) + V(s-1)) - q V(s)`

and is exponentially bounded on `s ≥ 0`, the one-sided transform satisfies

  `(q + h(ξ)) · lap V ξ = tipData V ξ`,   `h(ξ) = k (2 - e^{iξ} - e^{-iξ}) - m w² ξ²`,

where `tipData` only involves `V` on `[-1, 1]` and `V'(0)` (`lap_symbol`).  The proof is a
single application of the fundamental theorem of calculus to the "Lagrange bracket"
`thetaFun`, whose derivative is `-(q + h(ξ)) V(s) e^{iξs}` (`thetaFun_hasDerivAt`).
-/
import LatticeFracture.WienerHopf.Laplace

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Symbol of the free chain: `h(ξ) = k (2 - e^{iξ} - e^{-iξ}) - m w² ξ²`. -/
noncomputable def hsym (k m w : ℝ) (ξ : ℂ) : ℂ :=
  k * (2 - cexp (I * ξ) - cexp (-(I * ξ))) - m * w ^ 2 * ξ ^ 2

theorem hsym_neg (k m w : ℝ) (ξ : ℂ) : hsym k m w (-ξ) = hsym k m w ξ := by
  unfold hsym
  have e1 : I * -ξ = -(I * ξ) := by ring
  rw [e1, neg_neg]
  ring

theorem hsym_differentiable (k m w : ℝ) : Differentiable ℂ (hsym k m w) := by
  unfold hsym; fun_prop

/-- A solution of the lattice equation with foundation stiffness `q` on `s > 0`. -/
structure HalfLineSolution (k m w q : ℝ) (V V1 V2 : ℝ → ℂ) : Prop where
  deriv : ∀ s, HasDerivAt V (V1 s) s
  deriv2 : ∀ s, 0 < s → HasDerivAt V1 (V2 s) s
  cont1 : Continuous V1
  eq : ∀ s, 0 < s → m * w ^ 2 * V2 s = k * (V (s + 1) - 2 * V s + V (s - 1)) - q * V s

section

variable {k m w q : ℝ} {V V1 V2 : ℝ → ℂ}

theorem HalfLineSolution.cont (h : HalfLineSolution k m w q V V1 V2) : Continuous V :=
  continuous_iff_continuousAt.mpr fun s => (h.deriv s).continuousAt

theorem hasDerivAt_integral_right {f : ℝ → ℂ} (hf : Continuous f) (η : ℝ) :
    HasDerivAt (fun x => ∫ t in x..(x + 1), f t) (f (η + 1) - f η) η := by
  have h1 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..(x + 1), f t) (f (η + 1)) η :=
    HasDerivAt.comp_add_const η 1 (hf.integral_hasStrictDerivAt 0 (η + 1)).hasDerivAt
  have h2 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f η) η :=
    (hf.integral_hasStrictDerivAt 0 η).hasDerivAt
  refine (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)).symm

theorem hasDerivAt_integral_left {f : ℝ → ℂ} (hf : Continuous f) (η : ℝ) :
    HasDerivAt (fun x => ∫ t in (x - 1)..x, f t) (f η - f (η - 1)) η := by
  have h1 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f η) η :=
    (hf.integral_hasStrictDerivAt 0 η).hasDerivAt
  have h2 : HasDerivAt (fun x => ∫ t in (0 : ℝ)..(x - 1), f t) (f (η - 1)) η :=
    HasDerivAt.comp_sub_const η 1 (hf.integral_hasStrictDerivAt 0 (η - 1)).hasDerivAt
  refine (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)).symm

theorem tendsto_integral_window {f : ℝ → ℂ} (h0 : Tendsto f atTop (𝓝 0)) (a b : ℝ) :
    Tendsto (fun x => ∫ t in (x + a)..(x + b), f t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : 0 < |b - a| + 1 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h0 (ε / (|b - a| + 1))
    (div_pos hε hd))
  refine eventually_atTop.mpr ⟨N - min a b, fun x hx => ?_⟩
  have hb : ∀ t ∈ uIoc (x + a) (x + b), ‖f t‖ ≤ ε / (|b - a| + 1) := by
    intro t ht
    have h1 : min (x + a) (x + b) < t := ht.1
    have h2 : N ≤ min (x + a) (x + b) := by
      rw [min_add_add_left]
      linarith
    have := hN t (by linarith)
    rw [dist_eq_norm, sub_zero] at this
    exact this.le
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [dist_eq_norm, sub_zero]
  have e : x + b - (x + a) = b - a := by ring
  rw [e] at this
  calc ‖∫ t in (x + a)..(x + b), f t‖ ≤ ε / (|b - a| + 1) * |b - a| := this
    _ < ε / (|b - a| + 1) * (|b - a| + 1) := by
        apply mul_lt_mul_of_pos_left (by linarith) (div_pos hε hd)
    _ = ε := by field_ring

/-- The Lagrange bracket of `V` with the exponential `e^{iξs}`. -/
noncomputable def thetaFun (k m w : ℝ) (V V1 : ℝ → ℂ) (ξ : ℂ) (s : ℝ) : ℂ :=
  m * w ^ 2 * (cexp (I * ξ * s) * (V1 s - I * ξ * V s))
    - k * ((∫ t in s..(s + 1), V t * cexp (I * ξ * (t - 1)))
        - ∫ t in (s - 1)..s, V t * cexp (I * ξ * (t + 1)))

/-- The data of the solution near the tip that enter the transformed equation. -/
noncomputable def tipData (k m w : ℝ) (V V1 : ℝ → ℂ) (ξ : ℂ) : ℂ :=
  m * w ^ 2 * (V1 0 - I * ξ * V 0)
    - k * ((∫ t in (0 : ℝ)..1, V t * cexp (I * ξ * (t - 1)))
        - ∫ t in (-1 : ℝ)..0, V t * cexp (I * ξ * (t + 1)))

theorem thetaFun_zero (k m w : ℝ) (V V1 : ℝ → ℂ) (ξ : ℂ) :
    thetaFun k m w V V1 ξ 0 = tipData k m w V V1 ξ := by
  unfold thetaFun tipData
  simp

theorem thetaFun_continuous (hV : Continuous V) (hV1 : Continuous V1) (ξ : ℂ) :
    Continuous (thetaFun k m w V V1 ξ) := by
  have hfB : Continuous (fun t : ℝ => V t * cexp (I * ξ * (t - 1))) := by fun_prop
  have hfC : Continuous (fun t : ℝ => V t * cexp (I * ξ * (t + 1))) := by fun_prop
  have hB : Continuous (fun x : ℝ => ∫ t in x..(x + 1), V t * cexp (I * ξ * (t - 1))) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_integral_right hfB x).continuousAt
  have hC : Continuous (fun x : ℝ => ∫ t in (x - 1)..x, V t * cexp (I * ξ * (t + 1))) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_integral_left hfC x).continuousAt
  have hE : Continuous (fun s : ℝ => cexp (I * ξ * s)) := by fun_prop
  exact (continuous_const.mul (hE.mul (hV1.sub (continuous_const.mul hV)))).sub
    (continuous_const.mul (hB.sub hC))

theorem thetaFun_hasDerivAt (h : HalfLineSolution k m w q V V1 V2) (ξ : ℂ) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (thetaFun k m w V V1 ξ) (-((q + hsym k m w ξ) * (V s * cexp (I * ξ * s)))) s := by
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

/-- **Transformed lattice equation on a half-line.** -/
theorem lap_symbol (h : HalfLineSolution k m w q V V1 V2) {C a : ℝ} (hb : ExpBdd V C a)
    (hb1 : ExpBdd V1 C a) {ξ : ℂ} (hξ : a < ξ.im) :
    (q + hsym k m w ξ) * lap V ξ = tipData k m w V V1 ξ := by
  have hVc := h.cont
  have hint := lap_integrableOn hVc hb hξ
  have hlimV := tendsto_lap_integrand hb hξ
  have hlimV1 := tendsto_lap_integrand hb1 hξ
  -- the bracket vanishes at infinity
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
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (thetaFun_continuous hVc h.cont1 ξ).continuousAt.continuousWithinAt
    (fun s (hs : s ∈ Ioi (0 : ℝ)) => thetaFun_hasDerivAt h ξ (mem_Ioi.mp hs)) (hint.const_mul (q + hsym k m w ξ)).neg hlim
  rw [integral_neg, integral_const_mul, thetaFun_zero] at key
  unfold lap
  linear_combination -key

end

end LatticeFracture

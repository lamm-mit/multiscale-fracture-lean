/-
# Pieces of the a-priori bound system

* `winDrive_integral_bounds`: the integral of the window drive against a nonnegative kernel,
  from a range of the wake strain one spacing behind and a weighted bound of the difference
  `D = U - c H` one spacing ahead.  (`AffSol.multiple_bounds` is the case of the full window
  and a constant weight.)
* `AffSol.crossing_strain_cubic`: **the strain of the switch bond**, exactly: the multiple of
  the reference strain, the value `A = D(ηs + 1)` with its signed coefficient, the two drive
  integrals (against the companion `v` of the cubic test function and against
  `sin (ω (t - ηs))`) and the remainder right of the window.
-/
import LatticeFracture.Fracture.CubicTest
import LatticeFracture.Fracture.TipMultiple

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

/-- Bounds of a drive integral with a nonnegative kernel on `[s₀, p]`. -/
theorem winDrive_integral_bounds {k k₁ d c : ℝ} {U H : ℝ → ℝ} (hcU : Continuous U)
    (hcH : Continuous H) (hk : 0 ≤ k) (hk₁ : 0 ≤ k₁) {s₀ p : ℝ} (hsp : s₀ ≤ p)
    {K wt : ℝ → ℝ} (hK : Continuous K) (hwt : Continuous wt)
    (hKpos : ∀ t, s₀ ≤ t → t ≤ p → 0 ≤ K t) {glo ghi δ : ℝ}
    (hwake : ∀ t, s₀ ≤ t → t ≤ p → glo ≤ U t - U (t - 1) - d ∧ U t - U (t - 1) - d ≤ ghi)
    (hahead : ∀ t, s₀ ≤ t → t ≤ p → |U (t + 1) - c * H (t + 1)| ≤ δ * wt t) :
    k * c * (∫ t in s₀..p, K t * (H t - H (t - 1))) - k * d * (∫ t in s₀..p, K t)
          - k₁ * ghi * (∫ t in s₀..p, K t) - k * δ * (∫ t in s₀..p, K t * wt t)
        ≤ ∫ t in s₀..p, K t * winDrive k k₁ d c U H t
      ∧ ∫ t in s₀..p, K t * winDrive k k₁ d c U H t
        ≤ k * c * (∫ t in s₀..p, K t * (H t - H (t - 1))) - k * d * (∫ t in s₀..p, K t)
          - k₁ * glo * (∫ t in s₀..p, K t) + k * δ * (∫ t in s₀..p, K t * wt t) := by
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume s₀ p :=
    fun hf => hf.intervalIntegrable _ _
  have c1 : Continuous fun t => K t * (U (t + 1) - c * H (t + 1)) := by fun_prop
  have c2 : Continuous fun t => K t * (U t - U (t - 1) - d) := by fun_prop
  have c3 : Continuous fun t => K t * (H t - H (t - 1)) := by fun_prop
  have c4 : Continuous fun t => K t * wt t := by fun_prop
  have split : ∫ t in s₀..p, K t * winDrive k k₁ d c U H t
      = k * (∫ t in s₀..p, K t * (U (t + 1) - c * H (t + 1)))
        - k₁ * (∫ t in s₀..p, K t * (U t - U (t - 1) - d))
        - k * d * (∫ t in s₀..p, K t)
        + k * c * ∫ t in s₀..p, K t * (H t - H (t - 1)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii c1).const_mul _) ((ii c2).const_mul _),
      ← intervalIntegral.integral_sub
        (((ii c1).const_mul _).sub ((ii c2).const_mul _)) ((ii hK).const_mul _),
      ← intervalIntegral.integral_add
        ((((ii c1).const_mul _).sub ((ii c2).const_mul _)).sub ((ii hK).const_mul _))
        ((ii c3).const_mul _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show _ = _
    unfold winDrive
    ring
  have b1u : ∫ t in s₀..p, K t * (U (t + 1) - c * H (t + 1))
      ≤ δ * ∫ t in s₀..p, K t * wt t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (μ := volume) hsp (ii c1)
      (ii (continuous_const.mul c4)) fun t ht => ?_
    have := mul_le_mul_of_nonneg_left (le_of_abs_le (hahead t ht.1 ht.2)) (hKpos t ht.1 ht.2)
    linarith
  have b1l : -(δ * ∫ t in s₀..p, K t * wt t)
      ≤ ∫ t in s₀..p, K t * (U (t + 1) - c * H (t + 1)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on (μ := volume) hsp
      (ii (continuous_const.mul c4)).neg (ii c1) fun t ht => ?_
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hahead t ht.1 ht.2))
      (hKpos t ht.1 ht.2)
    linarith
  have b2u : ∫ t in s₀..p, K t * (U t - U (t - 1) - d) ≤ ghi * ∫ t in s₀..p, K t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (μ := volume) hsp (ii c2)
      (ii (continuous_const.mul hK)) fun t ht => ?_
    have := mul_le_mul_of_nonneg_left (hwake t ht.1 ht.2).2 (hKpos t ht.1 ht.2)
    linarith
  have b2l : glo * ∫ t in s₀..p, K t ≤ ∫ t in s₀..p, K t * (U t - U (t - 1) - d) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (μ := volume) hsp
      (ii (continuous_const.mul hK)) (ii c2) fun t ht => ?_
    have := mul_le_mul_of_nonneg_left (hwake t ht.1 ht.2).1 (hKpos t ht.1 ht.2)
    linarith
  rw [split]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left b1l hk, mul_le_mul_of_nonneg_left b2u hk₁]
  · nlinarith [mul_le_mul_of_nonneg_left b1u hk, mul_le_mul_of_nonneg_left b2l hk₁]

/-- **The strain of the switch bond**, exact form with the slope at the right end of the
window eliminated by a cubic test function. -/
theorem AffSol.crossing_strain_cubic {k k₁ kp b ηs d ε ω L α β : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : k ≠ 0) (hω0 : ω ≠ 0) (hω : ω ^ 2 * b = k)
    (hηs : ηs ≤ -1) (hL : 0 < L)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x) :
    let ψ := cubT L α β (ηs + 1)
    let ψ1 := cubT1 L α β (ηs + 1)
    let ψ2 := cubT2 L α β (ηs + 1)
    let v := compV k b ω ηs ψ ψ1 ψ2 (cubT3 L β)
    let v1 := compV1 k b ω ηs ψ ψ1 ψ2 (cubT3 L β)
    let N := b * α - k * v (ηs + 1)
    let A := U (ηs + 1) - c * H (ηs + 1)
    b * N * ω * (U (ηs + 1) - U ηs - d)
      = b * N * ω * (c * (H (ηs + 1) - H ηs) - d)
        + A * (b * N * ω * (1 - cos ω) - b * (k * v1 (ηs + 1) - b * (β - 2 * α / L)) * sin ω)
        - k * sin ω * (∫ t in ηs..(ηs + 1), v t * winDrive k k₁ d c U H t)
        + b * sin ω * greenRem k kp b (ηs + 1) (ηs + 1 + L) ψ ψ2 (fun y => U y - c * H y)
        - N * ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * winDrive k k₁ d c U H t := by
  intro ψ ψ1 ψ2 v v1 N A
  have key := h.window_strain_cubic (L := L) (α := α) (β := β) hk hω0 hω hηs hL (c := c)
    hH hH1 hEH hH2 (s := ηs) le_rfl (by linarith)
  simp only [] at key
  rw [show cubT L α β (ηs + 1) (ηs + 1) = α from cubT_start,
    show cubT1 L α β (ηs + 1) (ηs + 1) = β - 2 * α / L from cubT1_start,
    show ηs + 1 - ηs = 1 by ring, mul_one] at key
  show b * (b * α - k * v (ηs + 1)) * ω * (U (ηs + 1) - U ηs - d) = _
  linear_combination key

/-- `|∫ f D| ≤ δ ∫ |f| wt` if `|D| ≤ δ wt` on the interval. -/
theorem abs_integral_mul_le {f D wt : ℝ → ℝ} {u v δ : ℝ} (huv : u ≤ v) (hf : Continuous f)
    (hD : Continuous D) (hwt : Continuous wt) (hb : ∀ s, u ≤ s → s ≤ v → |D s| ≤ δ * wt s) :
    |∫ s in u..v, f s * D s| ≤ δ * ∫ s in u..v, |f s| * wt s := by
  have hc : Continuous fun s => δ * (|f s| * wt s) := by fun_prop
  have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) huv
    (f := fun s => f s * D s) (g := fun s => δ * (|f s| * wt s))
    (Filter.Eventually.of_forall fun s hs => by
      rw [Real.norm_eq_abs, abs_mul]
      have := mul_le_mul_of_nonneg_left (hb s hs.1.le hs.2) (abs_nonneg (f s))
      linarith) (hc.intervalIntegrable _ _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at this
  exact this

/-- **Size of the remainder right of the window for a cubic test function** when the
difference is bounded by `δ wt` there. -/
theorem greenRem_cubic_abs_le {k kp b p q δ : ℝ} {ψ ψ2 D wt : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ2 : Continuous ψ2) (hD : Continuous D) (hwt : Continuous wt)
    (hcub : ∀ s, ψ (s + 1) - 2 * ψ s + ψ (s - 1) = ψ2 s)
    (hk : 0 ≤ k) (hkb : b ≤ k) (hkp : 0 ≤ kp) (hpq : p + 1 ≤ q)
    (hb : ∀ s, p ≤ s → s ≤ q + 1 → |D s| ≤ δ * wt s) :
    |greenRem k kp b p q ψ ψ2 D|
      ≤ δ * ((k - b) * (∫ s in p..q, |ψ2 s| * wt s) + k * (∫ s in p..(p + 1), |ψ (s - 1)| * wt s)
        + k * (∫ s in (q - 1)..q, |ψ (s + 1)| * wt s)
        + k * (∫ s in q..(q + 1), |ψ (s - 1)| * wt s) + kp * ∫ s in p..q, |ψ s| * wt s) := by
  rw [greenRem_cubic hψ hψ2 hD hcub]
  have hpq' : p ≤ q := by linarith
  have e1 := abs_integral_mul_le hpq' hψ2 hD hwt (fun s h1 h2 => hb s h1 (by linarith))
  have e1' : ∫ s in p..q, D s * ψ2 s = ∫ s in p..q, ψ2 s * D s :=
    intervalIntegral.integral_congr fun s _ => mul_comm _ _
  have e2 := abs_integral_mul_le (f := fun s => ψ (s - 1)) (by linarith : p ≤ p + 1)
    (by fun_prop) hD hwt (fun s h1 h2 => hb s h1 (by linarith))
  have e3 := abs_integral_mul_le (f := fun s => ψ (s + 1)) (by linarith : q - 1 ≤ q)
    (by fun_prop) hD hwt (fun s h1 h2 => hb s (by linarith) (by linarith))
  have e4 := abs_integral_mul_le (f := fun s => ψ (s - 1)) (by linarith : q ≤ q + 1)
    (by fun_prop) hD hwt (fun s h1 h2 => hb s (by linarith) h2)
  have hc5 : Continuous fun s => kp * (δ * (|ψ s| * wt s)) := by fun_prop
  have e5 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hpq'
    (f := fun s => ψ s * (if s ∈ Ioi (0 : ℝ) then kp * D s else 0))
    (g := fun s => kp * (δ * (|ψ s| * wt s)))
    (Filter.Eventually.of_forall fun s hs => by
      have hDs := hb s hs.1.le (by linarith [hs.2])
      have h0 : 0 ≤ δ * wt s := (abs_nonneg _).trans hDs
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hpos : s ∈ Ioi (0 : ℝ)
      · rw [if_pos hpos, abs_mul, abs_of_nonneg hkp]
        have := mul_le_mul_of_nonneg_left hDs (mul_nonneg (abs_nonneg (ψ s)) hkp)
        nlinarith
      · rw [if_neg hpos, abs_zero, mul_zero]
        have := mul_nonneg hkp (mul_nonneg (abs_nonneg (ψ s)) h0)
        nlinarith) (hc5.intervalIntegrable _ _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e5
  rw [e1']
  have hkb' : 0 ≤ k - b := by linarith
  have t1 := mul_le_mul_of_nonneg_left e1 hkb'
  have t2 := mul_le_mul_of_nonneg_left e2 hk
  have t3 := mul_le_mul_of_nonneg_left e3 hk
  have t4 := mul_le_mul_of_nonneg_left e4 hk
  generalize (∫ s in p..q, ψ2 s * D s) = I1 at t1 ⊢
  generalize (∫ s in p..(p + 1), ψ (s - 1) * D s) = I2 at t2 ⊢
  generalize (∫ s in (q - 1)..q, ψ (s + 1) * D s) = I3 at t3 ⊢
  generalize (∫ s in q..(q + 1), ψ (s - 1) * D s) = I4 at t4 ⊢
  generalize (∫ s in p..q, ψ s * (if s ∈ Ioi (0 : ℝ) then kp * D s else 0)) = I5 at e5 ⊢
  generalize (∫ s in p..q, |ψ2 s| * wt s) = J1 at t1 ⊢
  generalize (∫ s in p..(p + 1), |ψ (s - 1)| * wt s) = J2 at t2 ⊢
  generalize (∫ s in (q - 1)..q, |ψ (s + 1)| * wt s) = J3 at t3 ⊢
  generalize (∫ s in q..(q + 1), |ψ (s - 1)| * wt s) = J4 at t4 ⊢
  generalize (∫ s in p..q, |ψ s| * wt s) = J5 at e5 ⊢
  have a1 := abs_le.mp e5
  have b1 := neg_abs_le I1
  have b1' := le_abs_self I1
  have b2 := neg_abs_le I2
  have b2' := le_abs_self I2
  have b3 := neg_abs_le I3
  have b3' := le_abs_self I3
  have b4 := neg_abs_le I4
  have b4' := le_abs_self I4
  have c1 := mul_le_mul_of_nonneg_left b1 hkb'
  have c1' := mul_le_mul_of_nonneg_left b1' hkb'
  have c2 := mul_le_mul_of_nonneg_left b2 hk
  have c2' := mul_le_mul_of_nonneg_left b2' hk
  have c3 := mul_le_mul_of_nonneg_left b3 hk
  have c3' := mul_le_mul_of_nonneg_left b3' hk
  have c4 := mul_le_mul_of_nonneg_left b4 hk
  have c4' := mul_le_mul_of_nonneg_left b4' hk
  rw [abs_le]
  constructor <;> nlinarith

end LatticeFracture

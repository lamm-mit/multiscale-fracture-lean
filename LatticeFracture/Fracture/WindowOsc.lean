/-
# The window as one oscillator

On the window `[ηs, ηs + 1]` the equation of motion reads
`b U'' + k U = k U(s + 1) - k₁ e(s - 1) - (k - k₁) d`: the atom in the window is an
oscillator of frequency `ω = √(k/b)` driven by the stiff bond ahead and the softened bond
behind.  Lagrange's identity with `sin (ω (s - ηs))` gives the displacement at the switch
bond exactly, with a kernel that is positive as long as `ω ≤ π`.
-/
import LatticeFracture.Fracture.WindowBack

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

/-- Lagrange's identity for `D'' + ω² D` against `sin (ω (s - a))`, backwards over one
spacing. -/
theorem osc_back {D D1 g : ℝ → ℝ} {E : Set ℝ} {a ω : ℝ} (hD : ∀ x, HasDerivAt D (D1 x) x)
    (hD1 : Continuous D1) (hE : E.Countable)
    (hD2 : ∀ x, x ∉ E → a < x → x < a + 1 → HasDerivAt D1 (g x) x)
    (hg : IntervalIntegrable g volume a (a + 1)) :
    ω * D a = ω * D (a + 1) * cos ω - D1 (a + 1) * sin ω
      + ∫ s in a..(a + 1), sin (ω * (s - a)) * (g s + ω ^ 2 * D s) := by
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hsin : Continuous fun s : ℝ => sin (ω * (s - a)) := by fun_prop
  have hcos : Continuous fun s : ℝ => cos (ω * (s - a)) := by fun_prop
  have hint : IntervalIntegrable (fun s => sin (ω * (s - a)) * (g s + ω ^ 2 * D s)) volume
      a (a + 1) := by
    have h1 : IntervalIntegrable (fun s => g s + ω ^ 2 * D s) volume a (a + 1) :=
      hg.add ((continuous_const.mul hc).intervalIntegrable _ _)
    exact h1.continuousOn_mul hsin.continuousOn
  have key := integral_eq_of_hasDerivAt_off_countable
    (fun s => D1 s * sin (ω * (s - a)) - D s * (ω * cos (ω * (s - a))))
    (fun s => sin (ω * (s - a)) * (g s + ω ^ 2 * D s)) (a := a) (b := a + 1) hE
    ((hD1.mul hsin).sub (hc.mul (continuous_const.mul hcos))).continuousOn
    (fun t ht => by
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
      have h0 : HasDerivAt (fun s : ℝ => ω * (s - a)) ω t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul ω
      have hs : HasDerivAt (fun s : ℝ => sin (ω * (s - a))) (cos (ω * (t - a)) * ω) t :=
        (hasDerivAt_sin _).comp t h0
      have hco : HasDerivAt (fun s : ℝ => cos (ω * (s - a))) (-sin (ω * (t - a)) * ω) t :=
        (hasDerivAt_cos _).comp t h0
      have h2 := ((hD2 t ht.2 ht.1.1 ht.1.2).mul hs).sub ((hD t).mul (hco.const_mul ω))
      convert h2 using 1
      ring) hint
  simp only [sub_self, mul_zero, sin_zero, cos_zero, mul_one, zero_sub, add_sub_cancel_left]
    at key
  linarith

/-- **The displacement at the switch bond from the window oscillator.** -/
theorem AffSol.crossing_osc {k k₁ kp b ηs d ε ω : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) (hω : ω ^ 2 * b = k) (hηs : ηs ≤ -1) :
    ω * U ηs = ω * U (ηs + 1) * cos ω - U1 (ηs + 1) * sin ω
      + (∫ s in ηs..(ηs + 1), sin (ω * (s - ηs))
          * (k * U (s + 1) - k₁ * (U s - U (s - 1)) - (k - k₁) * d)) / b := by
  have hc := h.cont
  have hg : IntervalIntegrable
      (fun s => (k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d) / b)
      volume ηs (ηs + 1) := by
    have : Continuous fun s : ℝ =>
        (k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d) / b := by fun_prop
    exact this.intervalIntegrable _ _
  have key := osc_back (a := ηs) (ω := ω) h.deriv h.cont1 h.count
    (fun x hx h1 h2 => by
      have e := h.deriv2 x hx
      have : rhsA k k₁ kp ηs d U x
          = k * (U (x + 1) - U x) - k₁ * (U x - U (x - 1)) - (k - k₁) * d := by
        unfold rhsA rhsS kapS
        simp only [if_pos h1.le, if_neg (by linarith : ¬ ηs ≤ x - 1),
          if_neg (by linarith : ¬ (0 : ℝ) < x)]
        ring
      rwa [this] at e) hg
  have e2 : ∫ s in ηs..(ηs + 1), sin (ω * (s - ηs))
        * ((k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d) / b + ω ^ 2 * U s)
      = (∫ s in ηs..(ηs + 1), sin (ω * (s - ηs))
        * (k * U (s + 1) - k₁ * (U s - U (s - 1)) - (k - k₁) * d)) / b := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show _ = _
    rw [← hω]
    field_simp
    ring
  rw [e2] at key
  exact key

/-- **The window oscillator, compared with a multiple of a solution of the stiff chain.**
For `D = U - c H` the drive is the difference ahead, the excess of the softened bond behind
over `d`, and the deficit `d - c e_H` of the reference strain behind. -/
theorem AffSol.crossing_osc_cmp {k k₁ kp b ηs d ε ω : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) (hω : ω ^ 2 * b = k) (hηs : ηs ≤ -1)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → x < ηs + 1 → HasDerivAt H1 (stiffRhs k kp H x / b) x) :
    ω * (U ηs - c * H ηs) = ω * (U (ηs + 1) - c * H (ηs + 1)) * cos ω
      - (U1 (ηs + 1) - c * H1 (ηs + 1)) * sin ω
      + (∫ s in ηs..(ηs + 1), sin (ω * (s - ηs))
          * (k * (U (s + 1) - c * H (s + 1)) - k₁ * (U s - U (s - 1) - d)
              - k * (d - c * (H s - H (s - 1))))) / b := by
  have hc := h.cont
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  have hg : IntervalIntegrable
      (fun s => (k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d) / b
        - c * (k * (H (s + 1) - 2 * H s + H (s - 1)) / b))
      volume ηs (ηs + 1) := by
    have : Continuous fun s : ℝ =>
        (k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d) / b
          - c * (k * (H (s + 1) - 2 * H s + H (s - 1)) / b) := by fun_prop
    exact this.intervalIntegrable _ _
  have key := osc_back (a := ηs) (ω := ω) (D := fun y => U y - c * H y)
    (D1 := fun y => U1 y - c * H1 y) (E := E ∪ EH)
    (fun x => (h.deriv x).sub ((hH x).const_mul c))
    (h.cont1.sub (continuous_const.mul hH1)) (h.count.union hEH)
    (fun x hx h1 h2 => by
      have e := h.deriv2 x (fun hh => hx (Or.inl hh))
      have : rhsA k k₁ kp ηs d U x
          = k * (U (x + 1) - U x) - k₁ * (U x - U (x - 1)) - (k - k₁) * d := by
        unfold rhsA rhsS kapS
        simp only [if_pos h1.le, if_neg (by linarith : ¬ ηs ≤ x - 1),
          if_neg (by linarith : ¬ (0 : ℝ) < x)]
        ring
      rw [this] at e
      have e2 := (hH2 x (fun hh => hx (Or.inr hh)) h1 h2).const_mul c
      have : stiffRhs k kp H x = k * (H (x + 1) - 2 * H x + H (x - 1)) := by
        unfold stiffRhs
        rw [if_neg (by simp only [mem_Ioi, not_lt]; linarith)]
        ring
      rw [this] at e2
      exact e.sub e2) hg
  have e2 : ∫ s in ηs..(ηs + 1), sin (ω * (s - ηs))
        * ((k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d) / b
            - c * (k * (H (s + 1) - 2 * H s + H (s - 1)) / b) + ω ^ 2 * (U s - c * H s))
      = (∫ s in ηs..(ηs + 1), sin (ω * (s - ηs))
          * (k * (U (s + 1) - c * H (s + 1)) - k₁ * (U s - U (s - 1) - d)
              - k * (d - c * (H s - H (s - 1))))) / b := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show _ = _
    rw [← hω]
    field_simp
    ring
  rw [e2] at key
  exact key

theorem integral_sin_window {a ω : ℝ} (hω : ω ≠ 0) :
    ∫ s in a..(a + 1), sin (ω * (s - a)) = (1 - cos ω) / ω := by
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => -cos (ω * (s - a)) / ω) (f' := fun s : ℝ => sin (ω * (s - a)))
    (a := a) (b := a + 1)
    (fun t _ => by
      have h0 : HasDerivAt (fun s : ℝ => ω * (s - a)) ω t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul ω
      have hco : HasDerivAt (fun s : ℝ => cos (ω * (s - a))) (-sin (ω * (t - a)) * ω) t :=
        (hasDerivAt_cos _).comp t h0
      convert (hco.neg.div_const ω) using 1
      field_simp)
    ((by fun_prop : Continuous fun s : ℝ => sin (ω * (s - a))).intervalIntegrable _ _)
  rw [key]
  simp only [add_sub_cancel_left, mul_one, sub_self, mul_zero, cos_zero]
  ring

/-- **One-sided form of the window oscillator.**  If the softened bond behind is stretched to
at least `d - γ` and the difference to the reference solution one spacing ahead is at most
`δ`, the difference at the switch bond is bounded above by the boundary data and an explicit
integral of the reference strain. -/
theorem AffSol.crossing_osc_le {k k₁ kp b ηs d ε ω : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : 0 < b) (hk : 0 ≤ k) (hk₁ : 0 ≤ k₁)
    (hω : ω ^ 2 * b = k) (hω0 : 0 < ω) (hωπ : ω ≤ π) (hηs : ηs ≤ -1)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c γ δ : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → x < ηs + 1 → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    (hwake : ∀ s, ηs ≤ s → s ≤ ηs + 1 → d - γ ≤ U s - U (s - 1))
    (hahead : ∀ s, ηs ≤ s → s ≤ ηs + 1 → U (s + 1) - c * H (s + 1) ≤ δ) :
    ω * (U ηs - c * H ηs) ≤ ω * (U (ηs + 1) - c * H (ηs + 1)) * cos ω
      - (U1 (ηs + 1) - c * H1 (ηs + 1)) * sin ω
      + ((k * δ + k₁ * γ) * ((1 - cos ω) / ω)
          - k * ∫ s in ηs..(ηs + 1), sin (ω * (s - ηs)) * (d - c * (H s - H (s - 1)))) / b := by
  have hc := h.cont
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  rw [h.crossing_osc_cmp hb.ne' hω hηs hH hH1 hEH hH2]
  have hsin : Continuous fun s : ℝ => sin (ω * (s - ηs)) := by fun_prop
  have c1 : Continuous fun s : ℝ => sin (ω * (s - ηs))
      * (k * (U (s + 1) - c * H (s + 1)) - k₁ * (U s - U (s - 1) - d)
          - k * (d - c * (H s - H (s - 1)))) := by fun_prop
  have c2 : Continuous fun s : ℝ => sin (ω * (s - ηs))
      * ((k * δ + k₁ * γ) - k * (d - c * (H s - H (s - 1)))) := by fun_prop
  have mono := intervalIntegral.integral_mono_on (μ := volume) (a := ηs) (b := ηs + 1) (by linarith)
    (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)
    (fun s hs => by
      have hs0 : 0 ≤ sin (ω * (s - ηs)) := by
        refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω0.le (by linarith [hs.1])) ?_
        calc ω * (s - ηs) ≤ ω * 1 := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hω0.le
          _ ≤ π := by linarith
      refine mul_le_mul_of_nonneg_left ?_ hs0
      have w1 := mul_le_mul_of_nonneg_left (hwake s hs.1 hs.2) hk₁
      have w2 := mul_le_mul_of_nonneg_left (hahead s hs.1 hs.2) hk
      linarith)
  have split : ∫ s in ηs..(ηs + 1), sin (ω * (s - ηs))
        * ((k * δ + k₁ * γ) - k * (d - c * (H s - H (s - 1))))
      = (k * δ + k₁ * γ) * ((1 - cos ω) / ω)
        - k * ∫ s in ηs..(ηs + 1), sin (ω * (s - ηs)) * (d - c * (H s - H (s - 1))) := by
    rw [← integral_sin_window (a := ηs) hω0.ne', ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun s _ => ?_
      show _ = _
      ring
    · have : Continuous fun s : ℝ => (k * δ + k₁ * γ) * sin (ω * (s - ηs)) := by fun_prop
      exact this.intervalIntegrable (μ := volume) _ _
    · have : Continuous fun s : ℝ => k * (sin (ω * (s - ηs)) * (d - c * (H s - H (s - 1)))) := by
        fun_prop
      exact this.intervalIntegrable (μ := volume) _ _
  rw [split] at mono
  have := div_le_div_of_nonneg_right mono hb.le
  linarith

/-- **Green's identity over an interval** for a twice differentiable test function `v`:
`∫ (D v'' - v D'') = [D v' - D' v]`.  On the window, with `v'' + ω² v` a polynomial weight and
`v(a) = v'(a) = 0`, it gives weighted moments of `D` from the data one spacing ahead and the
drive; right of the window, with a polynomial `v` vanishing to second order at the far end,
it gives the data at the near end from moments of `D`. -/
theorem green_interval {D D1 g v v1 v2 : ℝ → ℝ} {E : Set ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hD : ∀ x, HasDerivAt D (D1 x) x) (hD1 : Continuous D1) (hE : E.Countable)
    (hD2 : ∀ x, x ∉ E → p < x → x < q → HasDerivAt D1 (g x) x)
    (hg : IntervalIntegrable g volume p q)
    (hv : ∀ x, HasDerivAt v (v1 x) x) (hv1 : ∀ x, HasDerivAt v1 (v2 x) x)
    (hv2 : Continuous v2) :
    ∫ s in p..q, (D s * v2 s - v s * g s)
      = (D q * v1 q - D1 q * v q) - (D p * v1 p - D1 p * v p) := by
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hv1c : Continuous v1 := continuous_iff_continuousAt.mpr fun x => (hv1 x).continuousAt
  have hint : IntervalIntegrable (fun s => D s * v2 s - v s * g s) volume p q :=
    ((hc.mul hv2).intervalIntegrable _ _).sub (hg.continuousOn_mul hvc.continuousOn)
  exact integral_eq_of_hasDerivAt_off_countable (fun s => D s * v1 s - D1 s * v s)
    (fun s => D s * v2 s - v s * g s) (a := p) (b := q) hE
    ((hc.mul hv1c).sub (hD1.mul hvc)).continuousOn
    (fun t ht => by
      rw [min_eq_left hpq, max_eq_right hpq] at ht
      have h2 := ((hD t).mul (hv1 t)).sub ((hD2 t ht.2 ht.1.1 ht.1.2).mul (hv t))
      convert h2 using 1
      ring) hint

end LatticeFracture

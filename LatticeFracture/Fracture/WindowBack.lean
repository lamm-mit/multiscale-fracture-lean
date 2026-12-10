/-
# The strain of the switch bond from the window equation, read backwards

On the window `[ηs, ηs + 1]` the equation of motion is an ordinary differential equation for
the displacement whose data at the right end `ηs + 1` lie in the stiff region.  Taylor's
formula with integral remainder gives the strain of the switch bond exactly:

  `e(ηs) = U'(ηs + 1) - (1/b) ∫ (s - ηs) (k e(s) - k₁ e(s - 1) - (k - k₁) d) ds`.
-/
import LatticeFracture.Fracture.StiffSlope

namespace LatticeFracture

open Set Filter Topology MeasureTheory

/-- Taylor's formula with integral remainder, backwards over one spacing. -/
theorem taylor_back {D D1 g : ℝ → ℝ} {E : Set ℝ} {a : ℝ} (hD : ∀ x, HasDerivAt D (D1 x) x)
    (hD1 : Continuous D1) (hE : E.Countable)
    (hD2 : ∀ x, x ∉ E → a < x → x < a + 1 → HasDerivAt D1 (g x) x)
    (hg : IntervalIntegrable g volume a (a + 1)) :
    D a = D (a + 1) - D1 (a + 1) + ∫ s in a..(a + 1), (s - a) * g s := by
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hint : IntervalIntegrable (fun s => -((s - a) * g s)) volume a (a + 1) :=
    (hg.continuousOn_mul (by fun_prop : ContinuousOn (fun s : ℝ => s - a) _)).neg
  have key := integral_eq_of_hasDerivAt_off_countable (fun s => D s - (s - a) * D1 s)
    (fun s => -((s - a) * g s)) (a := a) (b := a + 1) hE
    (hc.sub ((continuous_id.sub continuous_const).mul hD1)).continuousOn
    (fun t ht => by
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
      have h1 : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
      have h2 := (hD t).sub (h1.mul (hD2 t ht.2 ht.1.1 ht.1.2))
      convert h2 using 1
      ring) hint
  rw [intervalIntegral.integral_neg] at key
  simp only [sub_self, zero_mul, sub_zero, add_sub_cancel_left, one_mul] at key
  linarith

/-- **The strain of the switch bond from the window equation.** -/
theorem AffSol.crossing_strain {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) (hηs : ηs ≤ -1) :
    U (ηs + 1) - U ηs = U1 (ηs + 1)
      - (∫ s in ηs..(ηs + 1), (s - ηs)
          * (k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d)) / b := by
  have hc := h.cont
  have hg : IntervalIntegrable
      (fun s => (k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d) / b)
      volume ηs (ηs + 1) := by
    have : Continuous fun s : ℝ =>
        (k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d) / b := by fun_prop
    exact this.intervalIntegrable _ _
  have key := taylor_back (a := ηs) h.deriv h.cont1 h.count
    (fun x hx h1 h2 => by
      have e := h.deriv2 x hx
      have : rhsA k k₁ kp ηs d U x
          = k * (U (x + 1) - U x) - k₁ * (U x - U (x - 1)) - (k - k₁) * d := by
        unfold rhsA rhsS kapS
        simp only [if_pos h1.le, if_neg (by linarith : ¬ ηs ≤ x - 1),
          if_neg (by linarith : ¬ (0 : ℝ) < x)]
        ring
      rwa [this] at e) hg
  have e2 : ∫ s in ηs..(ηs + 1), (s - ηs)
        * ((k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d) / b)
      = (∫ s in ηs..(ηs + 1), (s - ηs)
        * (k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d)) / b := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show _ = _
    ring
  rw [e2] at key
  linarith

end LatticeFracture

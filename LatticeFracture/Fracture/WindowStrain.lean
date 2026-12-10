/-
# The displacement at every point of the window

`osc_back` and `AffSol.crossing_osc_cmp` start the backward oscillator integral at the switch
bond.  Here the same identity is taken from an arbitrary point `s` of the window to its right
end `p = ηs + 1`: the difference `D = U - c H` at `s` is given by its value and slope at `p`
and the drive on `[s, p]`.  With the slope eliminated by `AffSol.window_pair` this gives the
strain of every window bond.
-/
import LatticeFracture.Fracture.WindowElim

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

/-- Lagrange's identity for `D'' + ω² D` against `sin (ω (t - s))` on `[s, p]`. -/
theorem osc_back_gen {D D1 g : ℝ → ℝ} {E : Set ℝ} {s p ω : ℝ} (hsp : s ≤ p)
    (hD : ∀ x, HasDerivAt D (D1 x) x)
    (hD1 : Continuous D1) (hE : E.Countable)
    (hD2 : ∀ x, x ∉ E → s < x → x < p → HasDerivAt D1 (g x) x)
    (hg : IntervalIntegrable g volume s p) :
    ω * D s = ω * D p * cos (ω * (p - s)) - D1 p * sin (ω * (p - s))
      + ∫ t in s..p, sin (ω * (t - s)) * (g t + ω ^ 2 * D t) := by
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hsin : Continuous fun t : ℝ => sin (ω * (t - s)) := by fun_prop
  have hcos : Continuous fun t : ℝ => cos (ω * (t - s)) := by fun_prop
  have hint : IntervalIntegrable (fun t => sin (ω * (t - s)) * (g t + ω ^ 2 * D t)) volume
      s p := by
    have h1 : IntervalIntegrable (fun t => g t + ω ^ 2 * D t) volume s p :=
      hg.add ((continuous_const.mul hc).intervalIntegrable _ _)
    exact h1.continuousOn_mul hsin.continuousOn
  have key := integral_eq_of_hasDerivAt_off_countable
    (fun t => D1 t * sin (ω * (t - s)) - D t * (ω * cos (ω * (t - s))))
    (fun t => sin (ω * (t - s)) * (g t + ω ^ 2 * D t)) (a := s) (b := p) hE
    ((hD1.mul hsin).sub (hc.mul (continuous_const.mul hcos))).continuousOn
    (fun t ht => by
      rw [min_eq_left hsp, max_eq_right hsp] at ht
      have h0 : HasDerivAt (fun u : ℝ => ω * (u - s)) ω t := by
        simpa using ((hasDerivAt_id t).sub_const s).const_mul ω
      have hs : HasDerivAt (fun u : ℝ => sin (ω * (u - s))) (cos (ω * (t - s)) * ω) t :=
        (hasDerivAt_sin _).comp t h0
      have hco : HasDerivAt (fun u : ℝ => cos (ω * (u - s))) (-sin (ω * (t - s)) * ω) t :=
        (hasDerivAt_cos _).comp t h0
      have h2 := ((hD2 t ht.2 ht.1.1 ht.1.2).mul hs).sub ((hD t).mul (hco.const_mul ω))
      convert h2 using 1
      ring) hint
  simp only [sub_self, mul_zero, sin_zero, cos_zero, mul_one, zero_sub] at key
  linarith

/-- **The difference `U - c H` at a point `s` of the window** from its value and slope at the
right end and the drive on `[s, ηs + 1]`. -/
theorem AffSol.window_osc {k k₁ kp b ηs d ε ω : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) (hω : ω ^ 2 * b = k) (hηs : ηs ≤ -1)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → x < ηs + 1 → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {s : ℝ} (hs1 : ηs ≤ s) (hs2 : s ≤ ηs + 1) :
    ω * (U s - c * H s) = ω * (U (ηs + 1) - c * H (ηs + 1)) * cos (ω * (ηs + 1 - s))
      - (U1 (ηs + 1) - c * H1 (ηs + 1)) * sin (ω * (ηs + 1 - s))
      + (∫ t in s..(ηs + 1), sin (ω * (t - s)) * winDrive k k₁ d c U H t) / b := by
  have hc := h.cont
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  have hg : IntervalIntegrable
      (fun t => (k * (U (t + 1) - U t) - k₁ * (U t - U (t - 1)) - (k - k₁) * d) / b
        - c * (k * (H (t + 1) - 2 * H t + H (t - 1)) / b))
      volume s (ηs + 1) := by
    have : Continuous fun t : ℝ =>
        (k * (U (t + 1) - U t) - k₁ * (U t - U (t - 1)) - (k - k₁) * d) / b
          - c * (k * (H (t + 1) - 2 * H t + H (t - 1)) / b) := by fun_prop
    exact this.intervalIntegrable _ _
  have key := osc_back_gen (s := s) (p := ηs + 1) (ω := ω) (D := fun y => U y - c * H y)
    (D1 := fun y => U1 y - c * H1 y) (E := E ∪ EH) hs2
    (fun x => (h.deriv x).sub ((hH x).const_mul c))
    (h.cont1.sub (continuous_const.mul hH1)) (h.count.union hEH)
    (fun x hx h1 h2 => by
      have e := h.deriv2 x (fun hh => hx (Or.inl hh))
      have : rhsA k k₁ kp ηs d U x
          = k * (U (x + 1) - U x) - k₁ * (U x - U (x - 1)) - (k - k₁) * d := by
        unfold rhsA rhsS kapS
        simp only [if_pos (by linarith : ηs ≤ x), if_neg (by linarith : ¬ ηs ≤ x - 1),
          if_neg (by linarith : ¬ (0 : ℝ) < x)]
        ring
      rw [this] at e
      have e2 := (hH2 x (fun hh => hx (Or.inr hh)) (by linarith) h2).const_mul c
      have : stiffRhs k kp H x = k * (H (x + 1) - 2 * H x + H (x - 1)) := by
        unfold stiffRhs
        rw [if_neg (by simp only [mem_Ioi, not_lt]; linarith)]
        ring
      rw [this] at e2
      exact e.sub e2) hg
  have e2 : ∫ t in s..(ηs + 1), sin (ω * (t - s))
        * ((k * (U (t + 1) - U t) - k₁ * (U t - U (t - 1)) - (k - k₁) * d) / b
            - c * (k * (H (t + 1) - 2 * H t + H (t - 1)) / b) + ω ^ 2 * (U t - c * H t))
      = (∫ t in s..(ηs + 1), sin (ω * (t - s)) * winDrive k k₁ d c U H t) / b := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show _ = _
    unfold winDrive
    rw [← hω]
    field_simp
    ring
  rw [e2] at key
  exact key

/-- **The difference at a point of the window with the slope at the right end eliminated**
by a test function `ψ` right of the window and its companion `v`: only the value at the right
end, the drive on the window and the remainder right of the window are left. -/
theorem AffSol.window_strain {k k₁ kp b ηs d ε ω : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) (hω : ω ^ 2 * b = k) (hηs : ηs ≤ -1)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {ψ ψ1 ψ2 : ℝ → ℝ} {q : ℝ} (hq0 : ηs + 1 ≤ q)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : Continuous ψ2) (hq : ψ q = 0) (hq1 : ψ1 q = 0)
    {v v1 v2 : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v1 x) x) (hv1 : ∀ x, HasDerivAt v1 (v2 x) x)
    (hv2 : Continuous v2) (hv0 : v ηs = 0) (hv10 : v1 ηs = 0)
    (hode : ∀ s, ηs ≤ s → s ≤ ηs + 1 → b * v2 s + k * v s = b * ψ (s + 1))
    {s : ℝ} (hs1 : ηs ≤ s) (hs2 : s ≤ ηs + 1) :
    b * (k * v (ηs + 1) - b * ψ (ηs + 1)) * (ω * (U s - c * H s))
      = (U (ηs + 1) - c * H (ηs + 1))
          * (b * (k * v (ηs + 1) - b * ψ (ηs + 1)) * ω * cos (ω * (ηs + 1 - s))
            - b * (k * v1 (ηs + 1) - b * ψ1 (ηs + 1)) * sin (ω * (ηs + 1 - s)))
        - (k * (∫ t in ηs..(ηs + 1), v t * winDrive k k₁ d c U H t)
            - b * greenRem k kp b (ηs + 1) q ψ ψ2 (fun y => U y - c * H y))
          * sin (ω * (ηs + 1 - s))
        + (k * v (ηs + 1) - b * ψ (ηs + 1))
          * ∫ t in s..(ηs + 1), sin (ω * (t - s)) * winDrive k k₁ d c U H t := by
  have hosc := h.window_osc hb hω hηs (c := c) hH hH1 hEH
    (fun x hx h1 _ => hH2 x hx h1) hs1 hs2
  have hpair := h.window_pair hb hηs (c := c) hH hH1 hEH hH2 hq0 hψ hψ1 hψ2 hq hq1 hv hv1 hv2
    hv0 hv10 hode
  have hosc' : b * (ω * (U s - c * H s))
      = b * (ω * (U (ηs + 1) - c * H (ηs + 1)) * cos (ω * (ηs + 1 - s))
          - (U1 (ηs + 1) - c * H1 (ηs + 1)) * sin (ω * (ηs + 1 - s)))
        + ∫ t in s..(ηs + 1), sin (ω * (t - s)) * winDrive k k₁ d c U H t := by
    rw [hosc]; field_simp
  have hpair' : b * (b * ((U (ηs + 1) - c * H (ηs + 1)) * ψ1 (ηs + 1)
              - (U1 (ηs + 1) - c * H1 (ηs + 1)) * ψ (ηs + 1))
          + greenRem k kp b (ηs + 1) q ψ ψ2 (fun y => U y - c * H y))
      = k * (b * ((U (ηs + 1) - c * H (ηs + 1)) * v1 (ηs + 1)
              - (U1 (ηs + 1) - c * H1 (ηs + 1)) * v (ηs + 1))
          + ∫ t in ηs..(ηs + 1), v t * winDrive k k₁ d c U H t) := hpair
  linear_combination (k * v (ηs + 1) - b * ψ (ηs + 1)) * hosc'
    - sin (ω * (ηs + 1 - s)) * hpair'

end LatticeFracture

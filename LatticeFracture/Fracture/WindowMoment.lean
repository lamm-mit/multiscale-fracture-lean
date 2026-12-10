/-
# Weighted moments of the difference over the window

Green's identity on the window `[ηs, ηs + 1]` for `D = U - c H` and any twice differentiable
test function `v`: the moment of `D` against `b v'' + k v` equals boundary data plus the drive
(the difference ahead, the excess of the softened bond over `d`, and the deficit `d - c e_H` of
the reference strain behind) against `v`.
-/
import LatticeFracture.Fracture.StiffGreen

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

/-- **Window moment identity.** -/
theorem AffSol.window_moment {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) (hηs : ηs ≤ -1)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → x < ηs + 1 → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {v v1 v2 : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v1 x) x) (hv1 : ∀ x, HasDerivAt v1 (v2 x) x)
    (hv2 : Continuous v2) :
    ∫ s in ηs..(ηs + 1), (U s - c * H s) * (b * v2 s + k * v s)
      = b * ((U (ηs + 1) - c * H (ηs + 1)) * v1 (ηs + 1)
              - (U1 (ηs + 1) - c * H1 (ηs + 1)) * v (ηs + 1))
        - b * ((U ηs - c * H ηs) * v1 ηs - (U1 ηs - c * H1 ηs) * v ηs)
        + ∫ s in ηs..(ηs + 1), v s
            * (k * (U (s + 1) - c * H (s + 1)) - k₁ * (U s - U (s - 1) - d)
                - k * (d - c * (H s - H (s - 1)))) := by
  have hc := h.cont
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hgc : Continuous fun s : ℝ =>
      (k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d) / b
        - c * (k * (H (s + 1) - 2 * H s + H (s - 1)) / b) := by fun_prop
  have key := green_interval (p := ηs) (q := ηs + 1) (by linarith)
    (D := fun y => U y - c * H y)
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
      exact e.sub e2) (hgc.intervalIntegrable _ _) hv hv1 hv2
  have i1 : IntervalIntegrable (fun s => (U s - c * H s) * (b * v2 s + k * v s)) volume
      ηs (ηs + 1) := by
    have : Continuous fun s => (U s - c * H s) * (b * v2 s + k * v s) := by fun_prop
    exact this.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => v s
            * (k * (U (s + 1) - c * H (s + 1)) - k₁ * (U s - U (s - 1) - d)
                - k * (d - c * (H s - H (s - 1))))) volume ηs (ηs + 1) := by
    have : Continuous fun s => v s
            * (k * (U (s + 1) - c * H (s + 1)) - k₁ * (U s - U (s - 1) - d)
                - k * (d - c * (H s - H (s - 1)))) := by fun_prop
    exact this.intervalIntegrable _ _
  have e3 : b * ∫ s in ηs..(ηs + 1), ((U s - c * H s) * v2 s - v s
        * ((k * (U (s + 1) - U s) - k₁ * (U s - U (s - 1)) - (k - k₁) * d) / b
            - c * (k * (H (s + 1) - 2 * H s + H (s - 1)) / b)))
      = (∫ s in ηs..(ηs + 1), (U s - c * H s) * (b * v2 s + k * v s))
        - ∫ s in ηs..(ηs + 1), v s
            * (k * (U (s + 1) - c * H (s + 1)) - k₁ * (U s - U (s - 1) - d)
                - k * (d - c * (H s - H (s - 1)))) := by
    rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show _ = _
    field_simp
    ring
  rw [key] at e3
  linarith

/-- The right-side remainder of Green's identity for the stiff chain on `[p, q]`: integrals of
`D` over `[p, q + 1]` against the test function and its shifts. -/
noncomputable def greenRem (k kp b p q : ℝ) (ψ ψ2 D : ℝ → ℝ) : ℝ :=
  (b * ∫ s in p..q, D s * ψ2 s) - (k * ∫ s in (p + 1)..(q + 1), ψ (s - 1) * D s)
    + (2 * k * ∫ s in p..q, ψ s * D s) - (k * ∫ s in p..(q - 1), ψ (s + 1) * D s)
    + ∫ s in p..q, ψ s * (if s ∈ Ioi (0 : ℝ) then kp * D s else 0)

/-- **Green's identity right of the window** for the difference between a solution and a
multiple of a reference solution of the stiff chain: the moment of the difference over the
window with weight `ψ(s + 1)` is given by the data at the right end of the window and the
remainder. -/
theorem AffSol.stiff_green {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs + 1 < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {ψ ψ1 ψ2 : ℝ → ℝ} {q : ℝ} (hq0 : ηs + 1 ≤ q)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : Continuous ψ2) (hq : ψ q = 0) (hq1 : ψ1 q = 0) :
    k * ∫ s in ηs..(ηs + 1), ψ (s + 1) * (U s - c * H s)
      = b * ((U (ηs + 1) - c * H (ηs + 1)) * ψ1 (ηs + 1)
              - (U1 (ηs + 1) - c * H1 (ηs + 1)) * ψ (ηs + 1))
        + greenRem k kp b (ηs + 1) q ψ ψ2 (fun y => U y - c * H y) := by
  have key := LatticeFracture.stiff_green (D := fun y => U y - c * H y)
    (D1 := fun y => U1 y - c * H1 y) (E := E ∪ EH) (k := k) (kp := kp) hq0 hb
    (fun x => (h.deriv x).sub ((hH x).const_mul c))
    (h.cont1.sub (continuous_const.mul hH1)) (h.count.union hEH)
    (fun x hx hax => by
      rw [stiffRhs_sub_mul]
      have e1 := h.deriv2 x (fun hh => hx (Or.inl hh))
      rw [rhsA_eq_stiffRhs k k₁ kp ηs d U hax] at e1
      have e2 := (hH2 x (fun hh => hx (Or.inr hh)) hax).const_mul c
      convert e1.sub e2 using 1
      ring) hψ hψ1 hψ2 hq hq1
  rw [add_sub_cancel_right] at key
  exact key

/-- **One line of the pair of window relations.**  A test function `ψ` right of the window
(vanishing to second order at `q`) and its window companion `v` (`b v'' + k v = b ψ(· + 1)` on
the window, `v = v' = 0` at the switch bond) tie the data `A = D(ηs + 1)`, `B = D'(ηs + 1)` of
the difference to the drive on the window and the remainder right of it. -/
theorem AffSol.window_pair {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) (hηs : ηs ≤ -1)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {ψ ψ1 ψ2 : ℝ → ℝ} {q : ℝ} (hq0 : ηs + 1 ≤ q)
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : Continuous ψ2) (hq : ψ q = 0) (hq1 : ψ1 q = 0)
    {v v1 v2 : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v1 x) x) (hv1 : ∀ x, HasDerivAt v1 (v2 x) x)
    (hv2 : Continuous v2) (hv0 : v ηs = 0) (hv10 : v1 ηs = 0)
    (hode : ∀ s, ηs ≤ s → s ≤ ηs + 1 → b * v2 s + k * v s = b * ψ (s + 1)) :
    b * (b * ((U (ηs + 1) - c * H (ηs + 1)) * ψ1 (ηs + 1)
              - (U1 (ηs + 1) - c * H1 (ηs + 1)) * ψ (ηs + 1))
          + greenRem k kp b (ηs + 1) q ψ ψ2 (fun y => U y - c * H y))
      = k * (b * ((U (ηs + 1) - c * H (ηs + 1)) * v1 (ηs + 1)
              - (U1 (ηs + 1) - c * H1 (ηs + 1)) * v (ηs + 1))
          + ∫ s in ηs..(ηs + 1), v s
            * (k * (U (s + 1) - c * H (s + 1)) - k₁ * (U s - U (s - 1) - d)
                - k * (d - c * (H s - H (s - 1))))) := by
  have e1 := h.stiff_green hb (c := c) hH hH1 hEH (fun x hx hax => hH2 x hx (by linarith))
    hq0 hψ hψ1 hψ2 hq hq1
  have e2 := h.window_moment hb hηs (c := c) hH hH1 hEH (fun x hx hax _ => hH2 x hx hax)
    hv hv1 hv2
  rw [hv0, hv10] at e2
  have e3 : ∫ s in ηs..(ηs + 1), (U s - c * H s) * (b * v2 s + k * v s)
      = b * ∫ s in ηs..(ηs + 1), ψ (s + 1) * (U s - c * H s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    show _ = _
    rw [hode s hs.1 hs.2]
    ring
  rw [e3] at e2
  simp only [mul_zero, sub_zero] at e2
  rw [← e1, ← e2]
  ring

end LatticeFracture

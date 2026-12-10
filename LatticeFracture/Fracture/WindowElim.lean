/-
# The second window relation: elimination of the slope at the right end of the window

Two test functions right of the window, with their window companions, give two linear
relations between the value `A` and the slope `B` of the difference `D = U - c H` at the right
end of the window, the drive on the window and remainders right of the window.  Eliminating
`B` leaves one relation in which the drive is weighted by a fixed kernel: it ties the multiple
`c` (the tip stretch) to the wake strain behind the switch bond.
-/
import LatticeFracture.Fracture.WindowCompanion

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

/-- The drive of the difference on the window. -/
noncomputable def winDrive (k k₁ d c : ℝ) (U H : ℝ → ℝ) (s : ℝ) : ℝ :=
  k * (U (s + 1) - c * H (s + 1)) - k₁ * (U s - U (s - 1) - d)
    - k * (d - c * (H s - H (s - 1)))

/-- **Second window relation.**  With `β i = k v i (ηs + 1) - b ψ i (ηs + 1)`, the kernel
`β₁ v₀ - β₀ v₁` weighs the drive; the right side contains only the value of the difference at
the right end of the window and the two remainders. -/
theorem AffSol.window_elim {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) (hηs : ηs ≤ -1)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {q : ℝ} (hq0 : ηs + 1 ≤ q)
    {ψ ψ1 ψ2 : ℝ → ℝ}
    (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x) (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ2 : Continuous ψ2) (hq : ψ q = 0) (hq1 : ψ1 q = 0)
    {v v1 v2 : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v1 x) x) (hv1 : ∀ x, HasDerivAt v1 (v2 x) x)
    (hv2 : Continuous v2) (hv0 : v ηs = 0) (hv10 : v1 ηs = 0)
    (hode : ∀ s, ηs ≤ s → s ≤ ηs + 1 → b * v2 s + k * v s = b * ψ (s + 1))
    {χ χ1 χ2 : ℝ → ℝ}
    (hχ : ∀ x, HasDerivAt χ (χ1 x) x) (hχ1 : ∀ x, HasDerivAt χ1 (χ2 x) x)
    (hχ2 : Continuous χ2) (hqχ : χ q = 0) (hq1χ : χ1 q = 0)
    {u u1 u2 : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u1 x) x) (hu1 : ∀ x, HasDerivAt u1 (u2 x) x)
    (hu2 : Continuous u2) (hu0 : u ηs = 0) (hu10 : u1 ηs = 0)
    (hodeu : ∀ s, ηs ≤ s → s ≤ ηs + 1 → b * u2 s + k * u s = b * χ (s + 1)) :
    k * ∫ s in ηs..(ηs + 1),
        ((k * u (ηs + 1) - b * χ (ηs + 1)) * v s - (k * v (ηs + 1) - b * ψ (ηs + 1)) * u s)
          * winDrive k k₁ d c U H s
      = (k * u (ηs + 1) - b * χ (ηs + 1))
          * (b * (U (ηs + 1) - c * H (ηs + 1)) * (b * ψ1 (ηs + 1) - k * v1 (ηs + 1))
              + b * greenRem k kp b (ηs + 1) q ψ ψ2 (fun y => U y - c * H y))
        - (k * v (ηs + 1) - b * ψ (ηs + 1))
          * (b * (U (ηs + 1) - c * H (ηs + 1)) * (b * χ1 (ηs + 1) - k * u1 (ηs + 1))
              + b * greenRem k kp b (ηs + 1) q χ χ2 (fun y => U y - c * H y)) := by
  have e0 := h.window_pair hb hηs (c := c) hH hH1 hEH hH2 hq0 hψ hψ1 hψ2 hq hq1 hv hv1 hv2
    hv0 hv10 hode
  have e1 := h.window_pair hb hηs (c := c) hH hH1 hEH hH2 hq0 hχ hχ1 hχ2 hqχ hq1χ hu hu1 hu2
    hu0 hu10 hodeu
  have hc := h.cont
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hT : Continuous (winDrive k k₁ d c U H) := by unfold winDrive; fun_prop
  have iv : IntervalIntegrable (fun s => v s * winDrive k k₁ d c U H s) volume ηs (ηs + 1) :=
    (hvc.mul hT).intervalIntegrable _ _
  have iu : IntervalIntegrable (fun s => u s * winDrive k k₁ d c U H s) volume ηs (ηs + 1) :=
    (huc.mul hT).intervalIntegrable _ _
  have split : ∫ s in ηs..(ηs + 1),
        ((k * u (ηs + 1) - b * χ (ηs + 1)) * v s - (k * v (ηs + 1) - b * ψ (ηs + 1)) * u s)
          * winDrive k k₁ d c U H s
      = (k * u (ηs + 1) - b * χ (ηs + 1)) * (∫ s in ηs..(ηs + 1), v s * winDrive k k₁ d c U H s)
        - (k * v (ηs + 1) - b * ψ (ηs + 1))
          * ∫ s in ηs..(ηs + 1), u s * winDrive k k₁ d c U H s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (iv.const_mul _) (iu.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show _ = _
    ring
  rw [split]
  unfold winDrive
  linear_combination (-(k * u (ηs + 1) - b * χ (ηs + 1))) * e0
    + (k * v (ηs + 1) - b * ψ (ηs + 1)) * e1

end LatticeFracture

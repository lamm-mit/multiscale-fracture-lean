/-
# Cubic test functions right of the window

`cubT L α β p t = (1 - y/L)² (α + β y)`, `y = t - p`: a cubic with a double zero at `p + L`.
`α = 1, β = 0` is the test function that eliminates the slope at the right end of the window
(`AffSol.window_strain_cubic`); the "matched" cubic, whose window companion satisfies
`k v(p) = b ψ(p)`, gives the tip multiple (`AffSol.window_single_cubic`).  The companion is
`compV`, and the second difference of a cubic is its second derivative (`cubT_second_diff`),
as `greenRem_cubic` requires.
-/
import LatticeFracture.Fracture.WindowStrain
import LatticeFracture.Fracture.GreenRemBound

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

/-- Cubic test function with a double zero at `p + L`. -/
noncomputable def cubT (L α β p t : ℝ) : ℝ := (1 - (t - p) / L) ^ 2 * (α + β * (t - p))

/-- Its derivative. -/
noncomputable def cubT1 (L α β p t : ℝ) : ℝ :=
  -(2 / L) * (1 - (t - p) / L) * (α + β * (t - p)) + β * (1 - (t - p) / L) ^ 2

/-- Its second derivative. -/
noncomputable def cubT2 (L α β p t : ℝ) : ℝ :=
  2 / L ^ 2 * (α + β * (t - p)) - 4 * β / L * (1 - (t - p) / L)

/-- Its third derivative (a constant). -/
noncomputable def cubT3 (L β : ℝ) (_ : ℝ) : ℝ := 6 * β / L ^ 2

section
variable {L α β p : ℝ}

theorem cubT_hasDerivAt (t : ℝ) : HasDerivAt (cubT L α β p) (cubT1 L α β p t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - (t - p) / L) (-(1 / L)) t := by
    simpa using (((hasDerivAt_id t).sub_const p).div_const L).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => α + β * (t - p)) β t := by
    simpa using (((hasDerivAt_id t).sub_const p).const_mul β).const_add α
  have := (h1.pow 2).mul h2
  convert this using 1
  · rfl
  · unfold cubT1
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

theorem cubT1_hasDerivAt (t : ℝ) : HasDerivAt (cubT1 L α β p) (cubT2 L α β p t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - (t - p) / L) (-(1 / L)) t := by
    simpa using (((hasDerivAt_id t).sub_const p).div_const L).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => α + β * (t - p)) β t := by
    simpa using (((hasDerivAt_id t).sub_const p).const_mul β).const_add α
  have := ((h1.const_mul (-(2 / L))).mul h2).add ((h1.pow 2).const_mul β)
  convert this using 1
  · rfl
  · unfold cubT2
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

theorem cubT2_hasDerivAt (t : ℝ) : HasDerivAt (cubT2 L α β p) (cubT3 L β t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - (t - p) / L) (-(1 / L)) t := by
    simpa using (((hasDerivAt_id t).sub_const p).div_const L).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => α + β * (t - p)) β t := by
    simpa using (((hasDerivAt_id t).sub_const p).const_mul β).const_add α
  have := (h2.const_mul (2 / L ^ 2)).sub (h1.const_mul (4 * β / L))
  convert this using 1
  · rfl
  · unfold cubT3
    ring

theorem cubT3_hasDerivAt (t : ℝ) : HasDerivAt (cubT3 L β) 0 t := by
  unfold cubT3; exact hasDerivAt_const t _

theorem cubT_continuous : Continuous (cubT L α β p) := by unfold cubT; fun_prop
theorem cubT2_continuous : Continuous (cubT2 L α β p) := by unfold cubT2; fun_prop

theorem cubT_end (hL : L ≠ 0) : cubT L α β p (p + L) = 0 := by
  unfold cubT; field_simp; ring

theorem cubT1_end (hL : L ≠ 0) : cubT1 L α β p (p + L) = 0 := by
  unfold cubT1; field_simp; ring

theorem cubT_start : cubT L α β p p = α := by unfold cubT; simp

theorem cubT1_start : cubT1 L α β p p = β - 2 * α / L := by unfold cubT1; simp; ring

/-- The central second difference of a cubic is its second derivative. -/
theorem cubT_second_diff (hL : L ≠ 0) (s : ℝ) :
    cubT L α β p (s + 1) - 2 * cubT L α β p s + cubT L α β p (s - 1) = cubT2 L α β p s := by
  unfold cubT cubT2; field_simp; ring

end

/-- **The difference to the harmonic crack at a point of the window**, slope eliminated with
a cubic test function on `[ηs + 1, ηs + 1 + L]` and its explicit companion. -/
theorem AffSol.window_strain_cubic {k k₁ kp b ηs d ε ω L α β : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : k ≠ 0) (hω0 : ω ≠ 0) (hω : ω ^ 2 * b = k)
    (hηs : ηs ≤ -1) (hL : 0 < L)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {s : ℝ} (hs1 : ηs ≤ s) (hs2 : s ≤ ηs + 1) :
    let ψ := cubT L α β (ηs + 1)
    let ψ1 := cubT1 L α β (ηs + 1)
    let ψ2 := cubT2 L α β (ηs + 1)
    let v := compV k b ω ηs ψ ψ1 ψ2 (cubT3 L β)
    let v1 := compV1 k b ω ηs ψ ψ1 ψ2 (cubT3 L β)
    b * (k * v (ηs + 1) - b * ψ (ηs + 1)) * (ω * (U s - c * H s))
      = (U (ηs + 1) - c * H (ηs + 1))
          * (b * (k * v (ηs + 1) - b * ψ (ηs + 1)) * ω * cos (ω * (ηs + 1 - s))
            - b * (k * v1 (ηs + 1) - b * ψ1 (ηs + 1)) * sin (ω * (ηs + 1 - s)))
        - (k * (∫ t in ηs..(ηs + 1), v t * winDrive k k₁ d c U H t)
            - b * greenRem k kp b (ηs + 1) (ηs + 1 + L) ψ ψ2 (fun y => U y - c * H y))
          * sin (ω * (ηs + 1 - s))
        + (k * v (ηs + 1) - b * ψ (ηs + 1))
          * ∫ t in s..(ηs + 1), sin (ω * (t - s)) * winDrive k k₁ d c U H t := by
  intro ψ ψ1 ψ2 v v1
  have hb : b ≠ 0 := by rintro rfl; exact hk (by rw [← hω]; ring)
  exact h.window_strain hb hω hηs hH hH1 hEH hH2 (q := ηs + 1 + L) (by linarith)
    cubT_hasDerivAt cubT1_hasDerivAt cubT2_continuous (cubT_end hL.ne') (cubT1_end hL.ne')
    (compV_hasDerivAt hω0 cubT_hasDerivAt cubT2_hasDerivAt)
    (compV1_hasDerivAt cubT1_hasDerivAt cubT3_hasDerivAt)
    (compV2_continuous cubT2_continuous) compV_start compV1_start
    (fun t _ _ => compV_ode hk hω0 hω t) hs1 hs2

/-- **The matched one-function relation for a cubic test function.** -/
theorem AffSol.window_single_cubic {k k₁ kp b ηs d ε ω L α β : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : k ≠ 0) (hω0 : ω ≠ 0) (hω : ω ^ 2 * b = k)
    (hηs : ηs ≤ -1) (hL : 0 < L)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    (hmatch : k * compV k b ω ηs (cubT L α β (ηs + 1)) (cubT1 L α β (ηs + 1))
        (cubT2 L α β (ηs + 1)) (cubT3 L β) (ηs + 1) = b * α) :
    let ψ := cubT L α β (ηs + 1)
    let ψ1 := cubT1 L α β (ηs + 1)
    let ψ2 := cubT2 L α β (ηs + 1)
    let v := compV k b ω ηs ψ ψ1 ψ2 (cubT3 L β)
    let v1 := compV1 k b ω ηs ψ ψ1 ψ2 (cubT3 L β)
    k * ∫ s in ηs..(ηs + 1), v s * winDrive k k₁ d c U H s
      = b * (U (ηs + 1) - c * H (ηs + 1)) * (b * (β - 2 * α / L) - k * v1 (ηs + 1))
        + b * greenRem k kp b (ηs + 1) (ηs + 1 + L) ψ ψ2 (fun y => U y - c * H y) := by
  intro ψ ψ1 ψ2 v v1
  have hb : b ≠ 0 := by rintro rfl; exact hk (by rw [← hω]; ring)
  have := h.window_single hb hηs (c := c) hH hH1 hEH hH2 (q := ηs + 1 + L) (by linarith)
    (ψ := ψ) (ψ1 := ψ1) (ψ2 := ψ2)
    cubT_hasDerivAt cubT1_hasDerivAt cubT2_continuous (cubT_end hL.ne') (cubT1_end hL.ne')
    (compV_hasDerivAt hω0 cubT_hasDerivAt cubT2_hasDerivAt)
    (compV1_hasDerivAt cubT1_hasDerivAt cubT3_hasDerivAt)
    (compV2_continuous cubT2_continuous) compV_start compV1_start
    (fun t _ _ => compV_ode hk hω0 hω t) (by rw [show ψ (ηs + 1) = α from cubT_start]; exact hmatch)
  rw [show ψ1 (ηs + 1) = β - 2 * α / L from cubT1_start] at this
  exact this

end LatticeFracture

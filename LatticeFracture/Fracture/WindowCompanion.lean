/-
# The window companion of a cubic test function

For a test function `ψ` with vanishing fourth derivative, the solution of
`b v'' + k v = b ψ(· + 1)` with `v = v' = 0` at the switch bond is explicit: a polynomial part
plus a free oscillation of frequency `ω`, `ω² b = k`.
-/
import LatticeFracture.Fracture.WindowMoment

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

/-- Polynomial part of the companion. -/
noncomputable def compP (k b : ℝ) (ψ ψ2 : ℝ → ℝ) (s : ℝ) : ℝ :=
  b / k * ψ (s + 1) - (b / k) ^ 2 * ψ2 (s + 1)

/-- The window companion of `ψ`. -/
noncomputable def compV (k b ω a : ℝ) (ψ ψ1 ψ2 ψ3 : ℝ → ℝ) (s : ℝ) : ℝ :=
  compP k b ψ ψ2 s - compP k b ψ ψ2 a * cos (ω * (s - a))
    - compP k b ψ1 ψ3 a * (sin (ω * (s - a)) / ω)

/-- Its derivative. -/
noncomputable def compV1 (k b ω a : ℝ) (ψ ψ1 ψ2 ψ3 : ℝ → ℝ) (s : ℝ) : ℝ :=
  compP k b ψ1 ψ3 s + compP k b ψ ψ2 a * (ω * sin (ω * (s - a)))
    - compP k b ψ1 ψ3 a * cos (ω * (s - a))

/-- Its second derivative. -/
noncomputable def compV2 (k b ω a : ℝ) (ψ ψ1 ψ2 ψ3 : ℝ → ℝ) (s : ℝ) : ℝ :=
  b / k * ψ2 (s + 1) + compP k b ψ ψ2 a * (ω ^ 2 * cos (ω * (s - a)))
    + compP k b ψ1 ψ3 a * (ω * sin (ω * (s - a)))

section
variable {k b ω a : ℝ} {ψ ψ1 ψ2 ψ3 : ℝ → ℝ}

private theorem shift_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (s : ℝ) :
    HasDerivAt (fun t => f (t + 1)) (f' (s + 1)) s := by
  exact (hf (s + 1)).comp_add_const s 1

private theorem arg_deriv (ω a s : ℝ) : HasDerivAt (fun t : ℝ => ω * (t - a)) ω s := by
  simpa using ((hasDerivAt_id s).sub_const a).const_mul ω

theorem compV_hasDerivAt (hω : ω ≠ 0) (hψ : ∀ x, HasDerivAt ψ (ψ1 x) x)
    (hψ2 : ∀ x, HasDerivAt ψ2 (ψ3 x) x) (s : ℝ) :
    HasDerivAt (compV k b ω a ψ ψ1 ψ2 ψ3) (compV1 k b ω a ψ ψ1 ψ2 ψ3 s) s := by
  have hP : HasDerivAt (compP k b ψ ψ2) (compP k b ψ1 ψ3 s) s :=
    ((shift_deriv hψ s).const_mul (b / k)).sub ((shift_deriv hψ2 s).const_mul ((b / k) ^ 2))
  have hc : HasDerivAt (fun t : ℝ => cos (ω * (t - a))) (-sin (ω * (s - a)) * ω) s :=
    (hasDerivAt_cos _).comp s (arg_deriv ω a s)
  have hs : HasDerivAt (fun t : ℝ => sin (ω * (t - a)) / ω) (cos (ω * (s - a)) * ω / ω) s :=
    ((hasDerivAt_sin _).comp s (arg_deriv ω a s)).div_const ω
  have := (hP.sub (hc.const_mul (compP k b ψ ψ2 a))).sub (hs.const_mul (compP k b ψ1 ψ3 a))
  convert this using 1
  · rfl
  · unfold compV1
    field_simp
    ring

theorem compV1_hasDerivAt (hψ1 : ∀ x, HasDerivAt ψ1 (ψ2 x) x)
    (hψ3 : ∀ x, HasDerivAt ψ3 0 x) (s : ℝ) :
    HasDerivAt (compV1 k b ω a ψ ψ1 ψ2 ψ3) (compV2 k b ω a ψ ψ1 ψ2 ψ3 s) s := by
  have hP : HasDerivAt (compP k b ψ1 ψ3) (b / k * ψ2 (s + 1) - (b / k) ^ 2 * 0) s :=
    ((shift_deriv hψ1 s).const_mul (b / k)).sub ((shift_deriv hψ3 s).const_mul ((b / k) ^ 2))
  have hc : HasDerivAt (fun t : ℝ => cos (ω * (t - a))) (-sin (ω * (s - a)) * ω) s :=
    (hasDerivAt_cos _).comp s (arg_deriv ω a s)
  have hs : HasDerivAt (fun t : ℝ => ω * sin (ω * (t - a))) (ω * (cos (ω * (s - a)) * ω)) s :=
    ((hasDerivAt_sin _).comp s (arg_deriv ω a s)).const_mul ω
  have := (hP.add (hs.const_mul (compP k b ψ ψ2 a))).sub (hc.const_mul (compP k b ψ1 ψ3 a))
  convert this using 1
  · rfl
  · unfold compV2
    ring

theorem compV2_continuous (hψ2 : Continuous ψ2) : Continuous (compV2 k b ω a ψ ψ1 ψ2 ψ3) := by
  unfold compV2
  fun_prop

theorem compV_start : compV k b ω a ψ ψ1 ψ2 ψ3 a = 0 := by
  unfold compV; simp

theorem compV1_start : compV1 k b ω a ψ ψ1 ψ2 ψ3 a = 0 := by
  unfold compV1; simp

theorem compV_ode (hk : k ≠ 0) (hω : ω ≠ 0) (hωb : ω ^ 2 * b = k) (s : ℝ) :
    b * compV2 k b ω a ψ ψ1 ψ2 ψ3 s + k * compV k b ω a ψ ψ1 ψ2 ψ3 s = b * ψ (s + 1) := by
  unfold compV2 compV compP
  have hb : b ≠ 0 := by rintro rfl; exact hk (by rw [← hωb]; ring)
  subst hωb
  field_simp
  ring

end

end LatticeFracture

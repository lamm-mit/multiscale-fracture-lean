/-
# The strain of a steady crack as a double integral of the bond force

For a steady crack `u_n(t) = U(n - w t)` in a lattice with pair potential `P`, behind the tip
(`η < 0`, no substrate springs) the equation of motion
`m w² U''(η) = f(η) - f(η - 1)`, with the bond force `f(s) = P.force (U(s+1) - U(s))`, can be
integrated exactly:

* `SteadyNonlinearCrack.momentum_integral`: there is a constant `c` with
  `m w² U'(η) = ∫_{η-1}^{η} f + c` for all `η < 0`;
* `SteadyNonlinearCrack.strain_integral`: with the same constant,
  `m w² (U(η+1) - U(η)) = ∫_{η}^{η+1} (∫_{x-1}^{x} f) dx + c` for all `η < -1`.

The double integral is the convolution of `f` with the tent function on `[-1, 1]`, which is
nonnegative and has integral `1`.  Hence, where all bonds are on a branch of stiffness `k₁`
with `k₁ < m w²` (a crack faster than the sound speed of that branch), the strain is the fixed
point of a sup-norm contraction with factor `k₁ / (m w²)`: this is the structure behind the
flat wake of the supersonic crack.
-/
import LatticeFracture.Fracture.BiharmonicLattice

namespace LatticeFracture

open Set

variable {P : PairPotential} {m kp w : ℝ} {U U1 U2 : ℝ → ℝ}

/-- Force of the bond that joins the atoms at `s` and `s + 1`. -/
def bondForce (P : PairPotential) (U : ℝ → ℝ) (s : ℝ) : ℝ := P.force (U (s + 1) - U s)

theorem bondForce_continuous (hf : Continuous P.force) (hU : Continuous U) :
    Continuous (bondForce P U) :=
  hf.comp ((hU.comp (continuous_id.add continuous_const)).sub hU)

/-- **Momentum integral behind the tip.** -/
theorem SteadyNonlinearCrack.momentum_integral (h : SteadyNonlinearCrack P m kp w U U1 U2)
    (hf : Continuous P.force) :
    ∃ c : ℝ, ∀ η, η < 0 → m * w ^ 2 * U1 η = (∫ s in (η - 1)..η, bondForce P U s) + c := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
  have hφ := bondForce_continuous hf hUc
  set G : ℝ → ℝ := fun η => m * w ^ 2 * U1 η - ∫ s in (η - 1)..η, bondForce P U s with hG
  have hGd : ∀ η, η < 0 → HasDerivAt G 0 η := by
    intro η hη
    have h1 := (h.deriv2 η hη.ne).const_mul (m * w ^ 2)
    have h2 := cellIntegral_hasDerivAt hφ η
    refine (h1.sub h2).congr_deriv ?_
    have e := h.free η hη
    simp only [bondForce]
    have : η - 1 + 1 = η := by ring
    rw [this]
    linarith
  have hconst : ∀ x ∈ Iio (0 : ℝ), ∀ y ∈ Iio (0 : ℝ), G x = G y := by
    intro x hx y hy
    refine IsOpen.is_const_of_deriv_eq_zero isOpen_Iio isPreconnected_Iio ?_ ?_ hx hy
    · intro z hz; exact (hGd z hz).differentiableAt.differentiableWithinAt
    · intro z hz; exact (hGd z hz).deriv
  refine ⟨G (-1), fun η hη => ?_⟩
  have := hconst η hη (-1) (by simp)
  simp only [hG] at this ⊢
  linarith

/-- **The strain behind the tip as a double integral of the bond force.** -/
theorem SteadyNonlinearCrack.strain_integral (h : SteadyNonlinearCrack P m kp w U U1 U2)
    (hf : Continuous P.force) :
    ∃ c : ℝ, ∀ η, η < -1 →
      m * w ^ 2 * (U (η + 1) - U η)
        = (∫ x in η..(η + 1), ∫ s in (x - 1)..x, bondForce P U s) + c := by
  obtain ⟨c, hc⟩ := h.momentum_integral hf
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
  have hφ := bondForce_continuous hf hUc
  have hΦ := cellIntegral_continuous hφ
  refine ⟨c, fun η hη => ?_⟩
  have e1 : U (η + 1) - U η = ∫ x in η..(η + 1), U1 x :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.deriv x)
      (h.cont1.intervalIntegrable _ _)).symm
  have e2 : (∫ x in η..(η + 1), m * w ^ 2 * U1 x)
      = ∫ x in η..(η + 1), ((∫ s in (x - 1)..x, bondForce P U s) + c) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    exact hc x (by linarith [hx.2])
  rw [e1, ← intervalIntegral.integral_const_mul, e2,
    intervalIntegral.integral_add (hΦ.intervalIntegrable _ _) intervalIntegrable_const]
  simp

end LatticeFracture

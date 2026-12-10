/-
# The solution of the affine problem as a harmonic crack plus the response to the deficit force

The affine problem with crossing bond `ηs ≤ -1` is the harmonic chain with the deficit force
of the soft bonds (`AffForced`).  The force decays exponentially behind the tip, so its
transform is of the class the stiff solver accepts (`ForceTransform`), and the solver profile
`V` solves the harmonic chain with exactly this force.  The difference `U - V` is then a
steady crack of the harmonic chain without force, and by uniqueness it is a multiple of the
harmonic crack: `U = c H + V`.
-/
import LatticeFracture.WienerHopf.ForceTransform
import LatticeFracture.WienerHopf.UndWake
import LatticeFracture.WienerHopf.AffForced
import LatticeFracture.WienerHopf.Existence
import LatticeFracture.WienerHopf.Unique

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The strip of the factorization data can be made narrower. -/
theorem WHData.mono {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
    {σ' : ℝ} (h0 : 0 < σ') (h1 : σ' ≤ σ) : WHData k b kp ξ₁ ζ₁ σ' B Lp Lm where
  kd := W.kd
  hσ := h0
  hσh := h1.trans W.hσh
  Lp_diff ξ h := W.Lp_diff ξ (by linarith)
  Lm_diff ξ h := W.Lm_diff ξ (by linarith)
  Lp_bdd ξ h := W.Lp_bdd ξ (by linarith)
  Lm_bdd ξ h := W.Lm_bdd ξ (by linarith)
  fac ξ h := W.fac ξ (by linarith)

/-- A continuous function that has the continuous derivative `g` off a countable set has it
everywhere. -/
theorem hasDerivAt_of_off_countable {f g : ℝ → ℝ} {E : Set ℝ} {l u x : ℝ} (hE : E.Countable)
    (hf : Continuous f) (hg : Continuous g) (hl : l < x) (hu : x < u)
    (hd : ∀ t, l < t → t < u → t ∉ E → HasDerivAt f (g t) t) : HasDerivAt f (g x) x := by
  have hint : ∀ y ∈ Ioo l u, f y = f x + ∫ t in x..y, g t := by
    intro y hy
    have := integral_eq_of_hasDerivAt_off_countable f g (a := x) (b := y) hE hf.continuousOn
      (fun t ht => hd t ((lt_min hl hy.1).trans ht.1.1) (ht.1.2.trans (max_lt hu hy.2)) ht.2)
      (hg.intervalIntegrable _ _)
    linarith
  have := ((hg.integral_hasStrictDerivAt x x).hasDerivAt).const_add (f x)
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hl hu] with y hy
  exact hint y hy

section

variable {k m kp w : ℝ}


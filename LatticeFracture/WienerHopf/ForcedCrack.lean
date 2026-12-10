/-
# The Wiener–Hopf equation of a steady lattice crack with a force behind the tip

A steady crack whose lattice equation behind the tip carries a force `S` (the deficit of the
bond forces of a softening lattice, written as a source on the harmonic lattice).  The force
may jump on a countable set `E`.  With the transforms of the two halves of the profile,

  `h(ξ) G(ξ) + (k_p + h(ξ)) F₊(-ξ) = Ŝ(ξ)`,   `Ŝ(ξ) = lap (S ∘ neg) ξ`,

on the common strip.  Without force this is `LatticeCrackSolution.wienerHopf_equation`.
-/
import LatticeFracture.WienerHopf.Equation
import LatticeFracture.WienerHopf.Forced

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- A steady crack on the harmonic lattice with glue ahead of the tip and a force `S` behind
the tip; twice differentiable off the tip and off the set `E`. -/
structure ForcedCrack (k m kp w : ℝ) (E : Set ℝ) (U U1 U2 S : ℝ → ℝ) : Prop where
  deriv : ∀ η, HasDerivAt U (U1 η) η
  deriv2 : ∀ η, η ≠ 0 → η ∉ E → HasDerivAt U1 (U2 η) η
  cont1 : Continuous U1
  free : ∀ η, η < 0 → η ∉ E →
    m * w ^ 2 * U2 η = k * (U (η + 1) - 2 * U η + U (η - 1)) + S η
  bonded : ∀ η, 0 < η →
    m * w ^ 2 * U2 η = k * (U (η + 1) - 2 * U η + U (η - 1)) - kp * U η

section

variable {k m kp w : ℝ} {E : Set ℝ} {U U1 U2 S : ℝ → ℝ}

/-- A steady lattice crack is a forced crack without force. -/
theorem SteadyLatticeCrack.forcedCrack (h : SteadyLatticeCrack k m kp w U U1 U2) :
    ForcedCrack k m kp w ∅ U U1 U2 (fun _ => 0) :=
  ⟨h.deriv, fun η h0 _ => h.deriv2 η h0, h.cont1,
    fun η h0 _ => by rw [h.free η h0]; ring, h.bonded⟩

theorem ForcedCrack.fwd_solution (h : ForcedCrack k m kp w E U U1 U2 S)
    (hE : ∀ η ∈ E, η < 0) :
    HalfLineSolution k m w kp (fwd U) (fwd U1) (fwd U2) where
  deriv s := (h.deriv s).ofReal_comp
  deriv2 s hs := (h.deriv2 s hs.ne' (fun hm => by linarith [hE s hm])).ofReal_comp
  cont1 := Complex.continuous_ofReal.comp h.cont1
  eq s hs := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (h.bonded s hs)
    simp only [fwd]
    push_cast at this
    linear_combination this

theorem ForcedCrack.bwd_solution (h : ForcedCrack k m kp w E U U1 U2 S) :
    ForcedHalfLineOff k m w 0 (Neg.neg ⁻¹' E) (bwd U) (bwd1 U1) (bwd U2) (bwd S) where
  deriv s := by
    have h1 : HasDerivAt (fun s : ℝ => U (-s)) (-U1 (-s)) s := by
      have := HasDerivAt.comp s (h.deriv (-s)) (hasDerivAt_neg s)
      exact this.congr_deriv (by ring)
    have h2 := h1.ofReal_comp
    simp only [bwd1]
    push_cast at h2
    exact h2
  deriv2 s hs hsE := by
    have h1 : HasDerivAt (fun s : ℝ => -U1 (-s)) (U2 (-s)) s := by
      have := (HasDerivAt.comp s (h.deriv2 (-s) (by linarith [neg_neg_of_pos hs] : -s ≠ 0)
        hsE) (hasDerivAt_neg s)).neg
      exact this.congr_deriv (by ring)
    have h2 := h1.ofReal_comp
    have e : (fun s : ℝ => ((-U1 (-s) : ℝ) : ℂ)) = bwd1 U1 := by
      funext s; simp [bwd1]
    rw [e] at h2
    exact h2
  cont1 := by
    unfold bwd1
    exact (Complex.continuous_ofReal.comp (h.cont1.comp continuous_neg)).neg
  eq s hs hsE := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (h.free (-s) (by linarith) hsE)
    have e1 : -(s + 1) = -s - 1 := by ring
    have e2 : -(s - 1) = -s + 1 := by ring
    simp only [bwd, e1, e2]
    push_cast at this
    push_cast
    linear_combination this

/-- **The Wiener–Hopf equation with a force behind the tip.**  `δ` is the decay rate ahead,
`a` the growth rate behind. -/
theorem ForcedCrack.wienerHopf_equation (h : ForcedCrack k m kp w E U U1 U2 S)
    (hE : ∀ η ∈ E, η < 0) (hEc : E.Countable) {C δ a : ℝ}
    (hf : ExpBdd (fwd U) C (-δ)) (hf1 : ExpBdd (fwd U1) C (-δ))
    (hb : ExpBdd (bwd U) C a) (hb1 : ExpBdd (bwd1 U1) C a) {ξ : ℂ} (h0 : a < ξ.im)
    (h1 : ξ.im < δ)
    (hS : IntegrableOn (fun s : ℝ => bwd S s * cexp (I * ξ * s)) (Ioi 0)) :
    hsym k m w ξ * lap (bwd U) ξ + (kp + hsym k m w ξ) * lap (fwd U) (-ξ)
      = lap (bwd S) ξ := by
  have hneg : -δ < (-ξ).im := by rw [Complex.neg_im]; linarith
  have hfw := lap_symbol (h.fwd_solution hE) hf hf1 hneg
  have hEc' : (Neg.neg ⁻¹' E).Countable :=
    hEc.preimage_of_injOn (neg_injective.injOn)
  have hbw := lap_symbol_forcedOff hEc' h.bwd_solution hb hb1 h0 hS
  rw [tipData_bwd, ← hfw, hsym_neg] at hbw
  simp only [Complex.ofReal_zero, zero_add] at hbw
  linear_combination hbw

end

end LatticeFracture

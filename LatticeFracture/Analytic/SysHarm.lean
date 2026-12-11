/-
# The bound system: regularity of the harmonic crack supplied

The real part of the constructed harmonic crack is differentiable with continuous
derivative `Re U1cF` and satisfies the stiff equation off the tip (`WHData.harm_regular`);
with it and `WHData.momFlux_harm` the regularity and momentum hypotheses of
`SupKData.boundSys` are discharged (`SupKData.boundSys_harm`).
-/
import LatticeFracture.Analytic.SysInstance
import LatticeFracture.WienerHopf.HarmMomentum

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Regularity of the real harmonic crack. -/
theorem WHData.harm_regular {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) :
    (∀ x, HasDerivAt (fun t => (UcF k b kp σ Lp t).re) ((U1cF k b kp σ Lp x).re) x)
    ∧ Continuous (fun t => (U1cF k b kp σ Lp t).re)
    ∧ ∀ x, x ∉ ({0} : Set ℝ) → HasDerivAt (fun t => (U1cF k b kp σ Lp t).re)
        (stiffRhs k kp (fun t => (UcF k b kp σ Lp t).re) x / b) x := by
  have e : b * (1 : ℝ) ^ 2 = b := by ring
  have W' : WHData k (b * (1 : ℝ) ^ 2) kp ξ₁ ζ₁ σ B Lp Lm := by rw [e]; exact W
  obtain ⟨c₀, A, φ, C, U1, U2, sol⟩ := W'.solution_re
  have hb : b ≠ 0 := W.kd.hb.ne'
  simp only [e] at sol
  have h1 : U1 = fun η => (U1cF k b kp σ Lp η).re := funext fun η =>
    (sol.crack.deriv η).unique (hasDerivAt_re (W.UcF_hasDerivAt η))
  subst h1
  refine ⟨fun x => sol.crack.deriv x, sol.crack.cont1, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := fun h0 => hx (by simp [h0])
  refine (sol.crack.deriv2 x hx0).congr_deriv ?_
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have e1 := sol.crack.free x hneg
    have hm : x ∉ Ioi (0 : ℝ) := by simp [hneg.le]
    simp only [stiffRhs, if_neg hm, sub_zero]
    rw [← e1, e, mul_div_cancel_left₀ _ hb]
  · have e1 := sol.crack.bonded x hpos
    have hm : x ∈ Ioi (0 : ℝ) := hpos
    simp only [stiffRhs, if_pos hm]
    rw [← e1, e, mul_div_cancel_left₀ _ hb]

/-- **The bound system of a trial position**, regularity of the harmonic crack supplied. -/
theorem SupKData.boundSys_harm {k k₁ kp b ηs d ε γ M ξ₁ ζ₁ β σ B c : ℝ} {E : Set ℝ}
    {U U1 : ℝ → ℝ} {Lm : ℂ → ℂ} (S : SupKData k b kp ξ₁ ζ₁ β)
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hσβ : σ ≤ β)
    (h : AffSol k k₁ kp b ηs d ε E U U1)
    (hk : 0 < k) (hk₁ : 0 ≤ k₁) (hkk : k₁ ≤ k) (hk₁b : k₁ < b) (hkb : b < k) (hkp : 0 < kp)
    {ω : ℝ} (hω0 : 0 < ω) (hωπ : ω ≤ Real.pi) (hω : ω ^ 2 * b = k)
    {ν cc : ℝ} (hν : 0 < ν) (hπ : ν ≤ Real.pi / 2) (hνb : ν ^ 2 * b = 2 * k)
    (hc : 2 * Real.sin (ν / 2) ≤ (1 + cc) * Real.sin ν) (hcc : 0 ≤ cc)
    (hηs : ηs ≤ -2) {L αm : ℝ} (hL : 1 ≤ L) (hαm : 0 ≤ αm)
    (hmatch : sysN k b ω ηs L αm 1 = 0) (hN : 0 < sysN k b ω ηs L 1 0)
    (hS : StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U) (affG2' k k₁ U1))
    (hdec : ∀ η, ηs + 1 ≤ η → U η = c * (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re
        + (invT (fun ξ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ξ / hC k b ξ)
            (-(σ / 2 / 4)) η).re
        + (cTip k b ξ₁ ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))
            * UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η).re
        + (I / cN (LpS k b kp ξ₁ ζ₁ β) * ∫ s in Ioi (0 : ℝ),
            tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) ζ
              * RMq (qU k b ξ₁) Lm ζ) (-3)) s
              * U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (η - s)).re)
    {ψ : ℝ} (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    {emn emx e1 H0p : ℝ}
    (hE : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 →
      emn * (kp / (k - b)) ≤ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
      ∧ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re) ≤ emx * (kp / (k - b)))
    (he1 : e1 * (kp / (k - b)) = -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (ηs + 2)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (ηs + 1)).re))
    (hH0 : H0p * (kp / (k - b)) = (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re) :
    BoundSys k k₁ kp b d (wkL U ηs d) (wkU U ηs d) (wnL U ηs d) (wnU U ηs d)
      (restP U (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re)
        (c + (cTip k b ξ₁ ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm
          (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))).re) ηs)
      (-(c + (cTip k b ξ₁ ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm
          (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))).re) * (kp / (k - b)))
      (U (ηs + 1) - U ηs - d) ε (U 0)
      (sysAh k b ω ηs L 1 0 (waveRho k b kp ξ₁ ζ₁ β) ψ ξ₁) (sysCh k b ω ηs L 1 0)
      (sysGm k b ω ηs L 1 0 k₁) (sysRx k kp b ω ηs L 1 0 β) (sysSm k kp b ω ηs L 1 0)
      (sysSmu k kp b ω ηs L 1 0)
      (sysEv k b ω ηs L αm 1 (waveRho k b kp ξ₁ ζ₁ β) ψ ξ₁) (sMv k b ω ηs L αm 1)
      (sysRv k kp b ω ηs L αm 1 β) (sysAm k kp b ω ηs L αm 1) (sysAmu k kp b ω ηs L αm 1)
      emn emx e1 0 (1 + Real.exp (-(7 / 2))) cc (Real.exp (7 / 2 * (ηs + 2)))
      (2 * b + 2 * k + kp / 2) H0p (Real.exp (7 / 2 * (ηs + 1)))
      (cFree1 k k₁) (cFree2 k k₁) (cConv1 k k₁ b kp ηs ξ₁ ζ₁ β σ B)
      (cConv2n k k₁ b kp ηs ξ₁ ζ₁ β σ B / k) := by
  obtain ⟨r1, r2, r3⟩ := W.harm_regular
  exact S.boundSys W hσβ h hk hk₁ hkk hk₁b hkb hkp hω0 hωπ hω hν hπ hνb hc hcc hηs hL hαm
    hmatch hN r1 r2 (countable_singleton (0 : ℝ)) (fun x hx _ => r3 x hx)
    (fun x hx _ => W.momFlux_harm hx) hS hdec hψ hE he1 hH0

end LatticeFracture

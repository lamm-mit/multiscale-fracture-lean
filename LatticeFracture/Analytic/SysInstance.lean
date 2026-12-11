/-
# The bound system of a trial position, assembled

For a solution of the affine problem with its decomposition into a multiple of the harmonic
crack and the force response, the relations of `BoundSys` hold with the named coefficients
of `SysCross`, `SysRest` and `SysFields`.  The crossing relation uses the cubic test
function `(α, β') = (1, 0)`, the multiple relation the matched cubic `(αm, 1)`.
-/
import LatticeFracture.Analytic.SysCross
import LatticeFracture.Analytic.SysRest
import LatticeFracture.Analytic.Normalize

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- **The bound system of a trial position.** -/
theorem SupKData.boundSys {k k₁ kp b ηs d ε γ M ξ₁ ζ₁ β σ B c : ℝ} {E : Set ℝ}
    {U U1 : ℝ → ℝ} {Lm : ℂ → ℂ} (S : SupKData k b kp ξ₁ ζ₁ β)
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hσβ : σ ≤ β)
    (h : AffSol k k₁ kp b ηs d ε E U U1)
    (hk : 0 < k) (hk₁ : 0 ≤ k₁) (hkk : k₁ ≤ k) (hk₁b : k₁ < b) (hkb : b < k) (hkp : 0 < kp)
    {ω : ℝ} (hω0 : 0 < ω) (hωπ : ω ≤ Real.pi) (hω : ω ^ 2 * b = k)
    {ν cc : ℝ} (hν : 0 < ν) (hπ : ν ≤ Real.pi / 2) (hνb : ν ^ 2 * b = 2 * k)
    (hc : 2 * Real.sin (ν / 2) ≤ (1 + cc) * Real.sin ν) (hcc : 0 ≤ cc)
    (hηs : ηs ≤ -2) {L αm : ℝ} (hL : 1 ≤ L) (hαm : 0 ≤ αm)
    (hmatch : sysN k b ω ηs L αm 1 = 0) (hN : 0 < sysN k b ω ηs L 1 0)
    {H1 : ℝ → ℝ} {EH : Set ℝ}
    (hH : ∀ x, HasDerivAt (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1
      (stiffRhs k kp (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) x / b) x)
    (hμ : ∀ x, 0 ≤ x → x ≤ 1 →
      momFlux k kp b (fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) H1 x = kp)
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
  have hb : 0 < b := by linarith
  have hηs1 : ηs ≤ -1 := by linarith
  have hp : kp / (k - b) * (k - b) = kp := div_mul_cancel₀ _ (by linarith : k - b ≠ 0)
  exact {
    cross := fun gL gU F dc h1 h2 h3 =>
      S.sys_cross W h hk hk₁ hkb hkp hω0 hωπ hω hηs1 hL zero_le_one le_rfl rfl hH hH1 hEH hH2
        hN hψ h1 h2 h3
    mult := fun gL gU F dc h1 h2 h3 =>
      S.sys_mult W h hk hk₁ hkb hkp hω0 hωπ hω hηs1 hL hαm zero_le_one rfl hH hH1 hEH hH2
        hmatch hψ h1 h2 h3
    winU := fun gL F dc f1 qL ρ e1U M h1 h2 c1 c2 c3 c4 c5 c6 c7 c8 c9 =>
      h.sys_winU hηs hb hk hk₁ hν hπ hνb hc hcc hE he1 h1 h2 c1 c2 c3 c4 c5 c6 c7 c8 c9
    winL := fun gU F dc f1 qU ρ e1L m h1 h2 c1 c2 c3 c4 c5 c6 c7 c8 c9 =>
      h.sys_winL hηs hb hk hk₁ hν hπ hνb hc hcc hE he1 h1 h2 c1 c2 c3 c4 c5 c6 c7 c8 c9
    wakeU := fun hU g h1 c1 c2 => h.sys_wakeU hk.le hk₁ hk₁b hηs1 h1 c1 c2
    wakeL := fun hL g h1 c1 c2 => h.sys_wakeL hk.le hk₁ hk₁b hηs1 h1 c1 c2
    mom := fun F dc h1 => h.sys_mom hb hk.le hkp.le hηs hH hH1 hμ hp h1
    ell := h.eps_sq hb.ne'
    tip := fun F dc h1 => sys_tip hηs1 hH0 h1
    rest := fun gL gU hL hU Δ G h1 h2 h3 h4 c1 c2 c3 c4 c5 =>
      h.sys_rest S W hσβ hk hb.ne' hk₁ hkk hηs1 hS hdec h1 h2 h3 h4 c1 c2 c3 c4 c5
    restMono := fun F dc F' dc' h1 c1 c2 => restP_mono h1 c1 c2
    apriori := h.sys_apriori
    wkLmono := fun g g' h1 c s hs => c.trans (h1 s hs)
    wkUmono := fun g g' h1 c s hs => (h1 s hs).trans c
    wnLmono := fun g g' h1 c s hs hs' => c.trans (h1 s hs hs')
    wnUmono := fun g g' h1 c s hs hs' => (h1 s hs hs').trans c
    wkLclosed := fun u L hu h1 => wkL_closed hu h1
    wkUclosed := fun u L hu h1 => wkU_closed hu h1
    wnLclosed := fun u L hu h1 => wnL_closed hu h1
    wnUclosed := fun u L hu h1 => wnU_closed hu h1 }

end LatticeFracture

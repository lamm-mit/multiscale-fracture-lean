/-
# The bound system of a trial position: crossing and multiple relations

`SupKData.crossing_wave` and `SupKData.multiple_wave` with the rest weight
`F e^{-7/2 (η - ηs - 1)} + dc` in the form of the `cross` and `mult` fields of `BoundSys`:
the coefficients are named (`sysAh`, `sysCh`, `sysGm`, `sysRx`, `sysSm`, `sysSmu`, `sysEv`,
`sysRv`, `sysAm`, `sysAmu`), and the rest terms are split into their parts proportional to
the multiple, to `F` and to `dc`.
-/
import LatticeFracture.Analytic.CrossingWave
import LatticeFracture.Analytic.Basis
import LatticeFracture.Analytic.SysFields

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real intervalIntegral

/-- The exponential weight of the rest. -/
noncomputable def expW (ηs s : ℝ) : ℝ := exp (-(7 / 2) * (s - ηs - 1))

theorem expW_continuous {ηs : ℝ} : Continuous (expW ηs) := by unfold expW; fun_prop

theorem restW_eq {ηs F dc s : ℝ} : restW ηs F dc s = F * expW ηs s + dc := rfl

/-- Integral against the rest weight, split. -/
theorem integral_mul_restW {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ηs F dc a b : ℝ) :
    ∫ s in a..b, f s * restW ηs F dc (g s)
      = F * (∫ s in a..b, f s * expW ηs (g s)) + dc * ∫ s in a..b, f s := by
  have e : (fun s => f s * restW ηs F dc (g s))
      = fun s => F * (f s * expW ηs (g s)) + dc * f s := by
    funext s; rw [restW_eq]; ring
  have hw : Continuous fun s => expW ηs (g s) := expW_continuous.comp hg
  have e2 : ∫ s in a..b, F * (f s * expW ηs (g s)) + dc * f s
      = (∫ s in a..b, F * (f s * expW ηs (g s))) + ∫ s in a..b, dc * f s :=
    intervalIntegral.integral_add ((continuous_const.mul (hf.mul hw)).intervalIntegrable _ _)
      ((continuous_const.mul hf).intervalIntegrable _ _)
  rw [e, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- The Green weight functional is linear in the rest weight. -/
theorem greenW_restW {k kp b p q : ℝ} {ψ ψ2 : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ2 : Continuous ψ2) (ηs F dc : ℝ) :
    greenW k kp b p q ψ ψ2 (restW ηs F dc)
      = F * greenW k kp b p q ψ ψ2 (expW ηs) + dc * greenW k kp b p q ψ ψ2 (fun _ => 1) := by
  have e1 : ∫ s in p..q, |ψ2 s| * restW ηs F dc s
      = F * (∫ s in p..q, |ψ2 s| * expW ηs s) + dc * ∫ s in p..q, |ψ2 s| :=
    integral_mul_restW (f := fun s => |ψ2 s|) (g := fun s => s) (by fun_prop) continuous_id
      ηs F dc p q
  have e2 : ∀ a c : ℝ, ∫ s in a..c, |ψ (s - 1)| * restW ηs F dc s
      = F * (∫ s in a..c, |ψ (s - 1)| * expW ηs s) + dc * ∫ s in a..c, |ψ (s - 1)| :=
    fun a c => integral_mul_restW (f := fun s => |ψ (s - 1)|) (g := fun s => s) (by fun_prop)
      continuous_id ηs F dc a c
  have e3 : ∫ s in (q - 1)..q, |ψ (s + 1)| * restW ηs F dc s
      = F * (∫ s in (q - 1)..q, |ψ (s + 1)| * expW ηs s)
        + dc * ∫ s in (q - 1)..q, |ψ (s + 1)| :=
    integral_mul_restW (f := fun s => |ψ (s + 1)|) (g := fun s => s) (by fun_prop)
      continuous_id ηs F dc (q - 1) q
  have e4 : ∫ s in p..q, |ψ s| * restW ηs F dc s
      = F * (∫ s in p..q, |ψ s| * expW ηs s) + dc * ∫ s in p..q, |ψ s| :=
    integral_mul_restW (f := fun s => |ψ s|) (g := fun s => s) (by fun_prop) continuous_id
      ηs F dc p q
  unfold greenW
  rw [e1, e2, e2, e3, e4]
  simp only [mul_one]
  ring

section defs

variable (k kp b ω ηs L α β' : ℝ)

/-- The window companion of the cubic test function. -/
noncomputable def winV : ℝ → ℝ :=
  compV k b ω ηs (cubT L α β' (ηs + 1)) (cubT1 L α β' (ηs + 1)) (cubT2 L α β' (ηs + 1))
    (cubT3 L β')

/-- Its derivative companion. -/
noncomputable def winV1 : ℝ → ℝ :=
  compV1 k b ω ηs (cubT L α β' (ηs + 1)) (cubT1 L α β' (ηs + 1)) (cubT2 L α β' (ηs + 1))
    (cubT3 L β')

/-- The denominator `N = b α - k v(ηs + 1)`. -/
noncomputable def sysN : ℝ := b * α - k * winV k b ω ηs L α β' (ηs + 1)

/-- Mass of the window companion. -/
noncomputable def sMv : ℝ := ∫ t in ηs..(ηs + 1), winV k b ω ηs L α β' t

/-- Wave integral of the window companion. -/
noncomputable def sCv (ψ ξ₁ : ℝ) : ℝ :=
  ∫ t in ηs..(ηs + 1), winV k b ω ηs L α β' t * cos (ψ + ξ₁ * (ηs + 1) - ξ₁ * t)

/-- Integral of the window companion against the exponential rest weight. -/
noncomputable def sWvE : ℝ := ∫ t in ηs..(ηs + 1), winV k b ω ηs L α β' t * expW ηs (t + 1)

/-- Integral of the window companion against the harmonic remainder weight. -/
noncomputable def sRvI : ℝ :=
  ∫ t in ηs..(ηs + 1), |winV k b ω ηs L α β' t| * (exp (3 * t) + exp (3 * (t - 1)))

/-- Green weight functional with the exponential weight. -/
noncomputable def sGRE : ℝ :=
  greenW k kp b (ηs + 1) (ηs + 1 + L) (cubT L α β' (ηs + 1)) (cubT2 L α β' (ηs + 1)) (expW ηs)

/-- Green weight functional with the constant weight. -/
noncomputable def sGR1 : ℝ :=
  greenW k kp b (ηs + 1) (ηs + 1 + L) (cubT L α β' (ηs + 1)) (cubT2 L α β' (ηs + 1))
    (fun _ => 1)

/-- Mass of the oscillator kernel. -/
noncomputable def sMs : ℝ := ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs))

/-- Wave integral of the oscillator kernel. -/
noncomputable def sCs (ψ ξ₁ : ℝ) : ℝ :=
  ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * cos (ψ + ξ₁ * (ηs + 1) - ξ₁ * t)

/-- Integral of the oscillator kernel against the exponential rest weight. -/
noncomputable def sWsE : ℝ := ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * expW ηs (t + 1)

/-- Integral of the oscillator kernel against the harmonic remainder weight. -/
noncomputable def sRsI : ℝ :=
  ∫ t in ηs..(ηs + 1), |sin (ω * (t - ηs))| * (exp (3 * t) + exp (3 * (t - 1)))

/-- The factor `A = ω sin ω k / N`. -/
noncomputable def sysA : ℝ := ω * sin ω * k / sysN k b ω ηs L α β'

/-- The edge coefficient of the crossing relation. -/
noncomputable def sysGam : ℝ :=
  b * sysN k b ω ηs L α β' * ω * (1 - cos ω)
    - b * (k * winV1 k b ω ηs L α β' (ηs + 1) - b * (β' - 2 * α / L)) * sin ω

/-- The edge coefficient of the multiple relation. -/
noncomputable def sysGamM : ℝ := b * (β' - 2 * α / L) - k * winV1 k b ω ηs L α β' (ηs + 1)

/-- Coefficient of the multiple in the crossing strain. -/
noncomputable def sysAh (ρ ψ ξ₁ : ℝ) : ℝ :=
  (1 - ρ * cos ψ)
    - sysA k b ω ηs L α β' * (sMv k b ω ηs L α β' - ρ * sCv k b ω ηs L α β' ψ ξ₁)
    - ω * (sMs ω ηs - ρ * sCs ω ηs ψ ξ₁)

/-- Coefficient of `d` in the crossing strain. -/
noncomputable def sysCh : ℝ :=
  1 - ω * sMs ω ηs - sysA k b ω ηs L α β' * sMv k b ω ηs L α β'

/-- Coefficient of the wake strain in the crossing strain. -/
noncomputable def sysGm (k₁ : ℝ) : ℝ :=
  k₁ / k * (sysA k b ω ηs L α β' * sMv k b ω ηs L α β' + ω * sMs ω ηs)

/-- The remainder constant of the harmonic wake wave. -/
noncomputable def harmR (β : ℝ) : ℝ := kp / k * (β * exp 0.158 / (3 + β)) / 2.592

/-- Rest coefficient of the crossing relation proportional to the multiple. -/
noncomputable def sysRx (β : ℝ) : ℝ :=
  (harmR k kp β * (exp (3 * (ηs + 1)) + exp (3 * ηs))
    + sysA k b ω ηs L α β' * (harmR k kp β * sRvI k b ω ηs L α β')
    + ω * (harmR k kp β * sRsI ω ηs)) / (kp / (k - b))

/-- Rest coefficient of the crossing relation proportional to `F`. -/
noncomputable def sysSm : ℝ :=
  |sysGam k b ω ηs L α β'| / (b * sysN k b ω ηs L α β' * ω)
    + sysA k b ω ηs L α β' * sWvE k b ω ηs L α β'
    + sin ω * sGRE k kp b ηs L α β' / (sysN k b ω ηs L α β' * ω) + ω * sWsE ω ηs

/-- Rest coefficient of the crossing relation proportional to `dc`. -/
noncomputable def sysSmu : ℝ :=
  |sysGam k b ω ηs L α β'| / (b * sysN k b ω ηs L α β' * ω)
    + sysA k b ω ηs L α β' * sMv k b ω ηs L α β'
    + sin ω * sGR1 k kp b ηs L α β' / (sysN k b ω ηs L α β' * ω) + ω * sMs ω ηs

/-- Coefficient of the multiple in the multiple relation. -/
noncomputable def sysEv (ρ ψ ξ₁ : ℝ) : ℝ :=
  sMv k b ω ηs L α β' - ρ * sCv k b ω ηs L α β' ψ ξ₁

/-- Rest coefficient of the multiple relation proportional to the multiple. -/
noncomputable def sysRv (β : ℝ) : ℝ :=
  harmR k kp β * sRvI k b ω ηs L α β' / (kp / (k - b))

/-- Rest coefficient of the multiple relation proportional to `F`. -/
noncomputable def sysAm : ℝ :=
  sWvE k b ω ηs L α β'
    + b * (|sysGamM k b ω ηs L α β'| + sGRE k kp b ηs L α β') / k ^ 2

/-- Rest coefficient of the multiple relation proportional to `dc`. -/
noncomputable def sysAmu : ℝ :=
  sMv k b ω ηs L α β'
    + b * (|sysGamM k b ω ηs L α β'| + sGR1 k kp b ηs L α β') / k ^ 2

end defs

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- **Crossing relation of the bound system.** -/
theorem SupKData.sys_cross (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm)
    {k₁ ηs d ε ω L α β' : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 < k) (hk₁ : 0 ≤ k₁) (hkb : b < k)
    (hkp : 0 < kp) (hω0 : 0 < ω) (hωπ : ω ≤ π) (hω : ω ^ 2 * b = k)
    (hηs : ηs ≤ -1) (hL : 1 ≤ L) (hα : 0 ≤ α) (hβ' : 0 ≤ β')
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {cT : ℝ}
    (hHd : H = fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re)
    (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    (hN : 0 < sysN k b ω ηs L α β')
    {ψ : ℝ} (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    {gL gU F dc : ℝ} (hg1 : wkL U ηs d gL) (hg2 : wkU U ηs d gU)
    (hR : restP U H cT ηs F dc) :
    -cT * (kp / (k - b)) * sysAh k b ω ηs L α β' (waveRho k b kp ξ₁ ζ₁ β) ψ ξ₁
        - d * sysCh k b ω ηs L α β' + gL * sysGm k b ω ηs L α β' k₁
        - (|(-cT * (kp / (k - b)))| * sysRx k kp b ω ηs L α β' β
          + sysSm k kp b ω ηs L α β' * F + sysSmu k kp b ω ηs L α β' * dc)
      ≤ U (ηs + 1) - U ηs - d
    ∧ U (ηs + 1) - U ηs - d
      ≤ -cT * (kp / (k - b)) * sysAh k b ω ηs L α β' (waveRho k b kp ξ₁ ζ₁ β) ψ ξ₁
        - d * sysCh k b ω ηs L α β' + gU * sysGm k b ω ηs L α β' k₁
        + (|(-cT * (kp / (k - b)))| * sysRx k kp b ω ηs L α β' β
          + sysSm k kp b ω ηs L α β' * F + sysSmu k kp b ω ηs L α β' * dc) := by
  have hp : 0 < kp / (k - b) := div_pos hkp (by linarith)
  have hvc : Continuous (winV k b ω ηs L α β') :=
    compV_continuous' hω0.ne' cubT_hasDerivAt cubT2_hasDerivAt
  have key := S.crossing_wave W h hk hk₁ hkb.le hkp.le hω0 hωπ hω hηs hL hHd hH hH1 hEH hH2
    (wt := restW ηs F dc) restW_continuous (glo := gL) (ghi := gU)
    (fun t ht1 ht2 => by
      have a1 := hg1 (t - 1) (by linarith)
      have a2 := hg2 (t - 1) (by linarith)
      rw [sub_add_cancel] at a1 a2
      exact ⟨a1, a2⟩) hR.2
    (fun t ht1 ht2 => compV_cubic_nonneg hk.ne' hω0 hωπ hω hα hβ' ht1 ht2) hN hψ
  have key0 : -cT * (kp / (k - b)) * ((1 - waveRho k b kp ξ₁ ζ₁ β * cos ψ) - sysA k b ω ηs L α β' * (sMv k b ω ηs L α β' - waveRho k b kp ξ₁ ζ₁ β * sCv k b ω ηs L α β' ψ ξ₁)
          - ω * (sMs ω ηs - waveRho k b kp ξ₁ ζ₁ β * sCs ω ηs ψ ξ₁)) - d * (1 - ω * sMs ω ηs - sysA k b ω ηs L α β' * sMv k b ω ηs L α β')
        + gL * (k₁ / k) * (sysA k b ω ηs L α β' * sMv k b ω ηs L α β' + ω * sMs ω ηs)
        - (|cT| * (harmR k kp β * (exp (3 * (ηs + 1)) + exp (3 * ηs)))
          + sysA k b ω ηs L α β' * (|cT| * (harmR k kp β * sRvI k b ω ηs L α β'))
          + ω * (|cT| * (harmR k kp β * sRsI ω ηs))
          + |sysGam k b ω ηs L α β'| * restW ηs F dc (ηs + 1) / (b * sysN k b ω ηs L α β' * ω)
          + sysA k b ω ηs L α β' * (∫ t in ηs..(ηs + 1), winV k b ω ηs L α β' t * restW ηs F dc (t + 1))
          + sin ω * greenW k kp b (ηs + 1) (ηs + 1 + L) (cubT L α β' (ηs + 1))
              (cubT2 L α β' (ηs + 1)) (restW ηs F dc) / (sysN k b ω ηs L α β' * ω)
          + ω * ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * restW ηs F dc (t + 1))
      ≤ U (ηs + 1) - U ηs - d
    ∧ U (ηs + 1) - U ηs - d
      ≤ -cT * (kp / (k - b)) * ((1 - waveRho k b kp ξ₁ ζ₁ β * cos ψ) - sysA k b ω ηs L α β' * (sMv k b ω ηs L α β' - waveRho k b kp ξ₁ ζ₁ β * sCv k b ω ηs L α β' ψ ξ₁)
          - ω * (sMs ω ηs - waveRho k b kp ξ₁ ζ₁ β * sCs ω ηs ψ ξ₁)) - d * (1 - ω * sMs ω ηs - sysA k b ω ηs L α β' * sMv k b ω ηs L α β')
        + gU * (k₁ / k) * (sysA k b ω ηs L α β' * sMv k b ω ηs L α β' + ω * sMs ω ηs)
        + (|cT| * (harmR k kp β * (exp (3 * (ηs + 1)) + exp (3 * ηs)))
          + sysA k b ω ηs L α β' * (|cT| * (harmR k kp β * sRvI k b ω ηs L α β'))
          + ω * (|cT| * (harmR k kp β * sRsI ω ηs))
          + |sysGam k b ω ηs L α β'| * restW ηs F dc (ηs + 1) / (b * sysN k b ω ηs L α β' * ω)
          + sysA k b ω ηs L α β' * (∫ t in ηs..(ηs + 1), winV k b ω ηs L α β' t * restW ηs F dc (t + 1))
          + sin ω * greenW k kp b (ηs + 1) (ηs + 1 + L) (cubT L α β' (ηs + 1))
              (cubT2 L α β' (ηs + 1)) (restW ηs F dc) / (sysN k b ω ηs L α β' * ω)
          + ω * ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * restW ηs F dc (t + 1)) := key
  have eWv : ∫ t in ηs..(ηs + 1), winV k b ω ηs L α β' t * restW ηs F dc (t + 1)
      = F * sWvE k b ω ηs L α β' + dc * sMv k b ω ηs L α β' :=
    integral_mul_restW hvc (by fun_prop) ηs F dc ηs (ηs + 1)
  have eWs : ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * restW ηs F dc (t + 1)
      = F * sWsE ω ηs + dc * sMs ω ηs :=
    integral_mul_restW (f := fun t => sin (ω * (t - ηs))) (by fun_prop) (by fun_prop)
      ηs F dc ηs (ηs + 1)
  have eGR : greenW k kp b (ηs + 1) (ηs + 1 + L) (cubT L α β' (ηs + 1))
      (cubT2 L α β' (ηs + 1)) (restW ηs F dc)
      = F * sGRE k kp b ηs L α β' + dc * sGR1 k kp b ηs L α β' :=
    greenW_restW (cubT_continuous (L := L) (α := α) (β := β') (p := ηs + 1))
      (cubT2_continuous (L := L) (α := α) (β := β') (p := ηs + 1)) ηs F dc
  have ewt : restW ηs F dc (ηs + 1) = F + dc := by
    unfold restW; simp
  have eabs : |(-cT * (kp / (k - b)))| = |cT| * (kp / (k - b)) := by
    rw [abs_mul, abs_neg, abs_of_pos hp]
  rw [eWv, eWs, eGR, ewt] at key0
  have erest : |(-cT * (kp / (k - b)))| * sysRx k kp b ω ηs L α β' β
      + sysSm k kp b ω ηs L α β' * F + sysSmu k kp b ω ηs L α β' * dc
      = |cT| * (harmR k kp β * (exp (3 * (ηs + 1)) + exp (3 * ηs)))
        + sysA k b ω ηs L α β' * (|cT| * (harmR k kp β * sRvI k b ω ηs L α β'))
        + ω * (|cT| * (harmR k kp β * sRsI ω ηs))
        + |sysGam k b ω ηs L α β'| * (F + dc) / (b * sysN k b ω ηs L α β' * ω)
        + sysA k b ω ηs L α β' * (F * sWvE k b ω ηs L α β' + dc * sMv k b ω ηs L α β')
        + sin ω * (F * sGRE k kp b ηs L α β' + dc * sGR1 k kp b ηs L α β') / (sysN k b ω ηs L α β' * ω)
        + ω * (F * sWsE ω ηs + dc * sMs ω ηs) := by
    rw [eabs]
    unfold sysRx sysSm sysSmu
    have hp' := hp.ne'
    field_simp
    ring
  rw [erest]
  unfold sysAh sysCh sysGm
  constructor
  · refine le_trans (le_of_eq ?_) key0.1
    ring
  · refine le_trans key0.2 (le_of_eq ?_)
    ring

/-- **Multiple relation of the bound system** (matched cubic). -/
theorem SupKData.sys_mult (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm)
    {k₁ ηs d ε ω L α β' : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 < k) (hk₁ : 0 ≤ k₁) (hkb : b < k)
    (hkp : 0 < kp) (hω0 : 0 < ω) (hωπ : ω ≤ π) (hω : ω ^ 2 * b = k)
    (hηs : ηs ≤ -1) (hL : 1 ≤ L) (hα : 0 ≤ α) (hβ' : 0 ≤ β')
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {cT : ℝ}
    (hHd : H = fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re)
    (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    (hmatch : sysN k b ω ηs L α β' = 0)
    {ψ : ℝ} (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    {gL gU F dc : ℝ} (hg1 : wkL U ηs d gL) (hg2 : wkU U ηs d gU)
    (hR : restP U H cT ηs F dc) :
    -cT * (kp / (k - b)) * sysEv k b ω ηs L α β' (waveRho k b kp ξ₁ ζ₁ β) ψ ξ₁
      ≤ (d + k₁ / k * gU) * sMv k b ω ηs L α β'
        + (|(-cT * (kp / (k - b)))| * sysRv k kp b ω ηs L α β' β
          + sysAm k kp b ω ηs L α β' * F + sysAmu k kp b ω ηs L α β' * dc)
    ∧ (d + k₁ / k * gL) * sMv k b ω ηs L α β'
        - (|(-cT * (kp / (k - b)))| * sysRv k kp b ω ηs L α β' β
          + sysAm k kp b ω ηs L α β' * F + sysAmu k kp b ω ηs L α β' * dc)
      ≤ -cT * (kp / (k - b)) * sysEv k b ω ηs L α β' (waveRho k b kp ξ₁ ζ₁ β) ψ ξ₁ := by
  have hp : 0 < kp / (k - b) := div_pos hkp (by linarith)
  have hvc : Continuous (winV k b ω ηs L α β') :=
    compV_continuous' hω0.ne' cubT_hasDerivAt cubT2_hasDerivAt
  have key := S.multiple_wave W h hk hk₁ hkb.le hkp.le hω0 hω hηs hL hHd hH hH1 hEH hH2
    (wt := restW ηs F dc) restW_continuous (glo := gL) (ghi := gU)
    (fun t ht1 ht2 => by
      have a1 := hg1 (t - 1) (by linarith)
      have a2 := hg2 (t - 1) (by linarith)
      rw [sub_add_cancel] at a1 a2
      exact ⟨a1, a2⟩) hR.2
    (fun t ht1 ht2 => compV_cubic_nonneg hk.ne' hω0 hωπ hω hα hβ' ht1 ht2)
    (by unfold sysN winV at hmatch; linarith) hψ
  have key0 : -cT * (kp / (k - b)) * (sMv k b ω ηs L α β' - waveRho k b kp ξ₁ ζ₁ β * sCv k b ω ηs L α β' ψ ξ₁)
      ≤ (d + k₁ / k * gU) * sMv k b ω ηs L α β'
        + (|cT| * (harmR k kp β * sRvI k b ω ηs L α β')
          + (∫ t in ηs..(ηs + 1), winV k b ω ηs L α β' t * restW ηs F dc (t + 1))
          + b * (|sysGamM k b ω ηs L α β'| * restW ηs F dc (ηs + 1)
            + greenW k kp b (ηs + 1) (ηs + 1 + L) (cubT L α β' (ηs + 1))
              (cubT2 L α β' (ηs + 1)) (restW ηs F dc)) / k ^ 2)
    ∧ (d + k₁ / k * gL) * sMv k b ω ηs L α β'
        - (|cT| * (harmR k kp β * sRvI k b ω ηs L α β')
          + (∫ t in ηs..(ηs + 1), winV k b ω ηs L α β' t * restW ηs F dc (t + 1))
          + b * (|sysGamM k b ω ηs L α β'| * restW ηs F dc (ηs + 1)
            + greenW k kp b (ηs + 1) (ηs + 1 + L) (cubT L α β' (ηs + 1))
              (cubT2 L α β' (ηs + 1)) (restW ηs F dc)) / k ^ 2)
      ≤ -cT * (kp / (k - b)) * (sMv k b ω ηs L α β' - waveRho k b kp ξ₁ ζ₁ β * sCv k b ω ηs L α β' ψ ξ₁) := key
  have eWv : ∫ t in ηs..(ηs + 1), winV k b ω ηs L α β' t * restW ηs F dc (t + 1)
      = F * sWvE k b ω ηs L α β' + dc * sMv k b ω ηs L α β' :=
    integral_mul_restW hvc (by fun_prop) ηs F dc ηs (ηs + 1)
  have eGR : greenW k kp b (ηs + 1) (ηs + 1 + L) (cubT L α β' (ηs + 1))
      (cubT2 L α β' (ηs + 1)) (restW ηs F dc)
      = F * sGRE k kp b ηs L α β' + dc * sGR1 k kp b ηs L α β' :=
    greenW_restW (cubT_continuous (L := L) (α := α) (β := β') (p := ηs + 1))
      (cubT2_continuous (L := L) (α := α) (β := β') (p := ηs + 1)) ηs F dc
  have ewt : restW ηs F dc (ηs + 1) = F + dc := by
    unfold restW; simp
  have eabs : |(-cT * (kp / (k - b)))| = |cT| * (kp / (k - b)) := by
    rw [abs_mul, abs_neg, abs_of_pos hp]
  rw [eWv, eGR, ewt] at key0
  have erest : |(-cT * (kp / (k - b)))| * sysRv k kp b ω ηs L α β' β
      + sysAm k kp b ω ηs L α β' * F + sysAmu k kp b ω ηs L α β' * dc
      = |cT| * (harmR k kp β * sRvI k b ω ηs L α β')
        + (F * sWvE k b ω ηs L α β' + dc * sMv k b ω ηs L α β')
        + b * (|sysGamM k b ω ηs L α β'| * (F + dc)
          + (F * sGRE k kp b ηs L α β' + dc * sGR1 k kp b ηs L α β')) / k ^ 2 := by
    rw [eabs]
    unfold sysRv sysAm sysAmu
    have hp' := hp.ne'
    field_simp
    ring
  rw [erest]
  unfold sysEv
  exact key0

end LatticeFracture

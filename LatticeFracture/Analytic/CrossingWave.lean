/-
# The crossing strain and the multiple in terms of the wave coefficients

`AffSol.crossing_bounds` and `AffSol.multiple_bounds_wt` with the strain integrals of the
harmonic crack replaced by their wave form (`SupKData.kernel_strain_wave`), in the normal form
of `Analytic/Normal`.  The trial phase is `ψ = χ - ξ₁ (ηs + 1/2)`; the unknown is
`rh = -c · kp/(k - b)`.
-/
import LatticeFracture.Analytic.WaveKernel
import LatticeFracture.Analytic.Normal
import LatticeFracture.Fracture.CrossingBounds

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real intervalIntegral

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- Wave form of `c ∫ K (H t - H (t - 1))` on the window, with the trial phase. -/
theorem SupKData.kernel_wave_phase (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {H : ℝ → ℝ}
    (hHd : H = fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re) (hH : Continuous H)
    {K : ℝ → ℝ} (hK : Continuous K) {a ψ : ℝ} (ha : a + 1 ≤ 0)
    (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (a + 1 / 2)) (c : ℝ) :
    |c * (∫ t in a..(a + 1), K t * (H t - H (t - 1)))
        - (-c * (kp / (k - b))) * ((∫ t in a..(a + 1), K t) - waveRho k b kp ξ₁ ζ₁ β
            * ∫ t in a..(a + 1), K t * cos (ψ + ξ₁ * (a + 1) - ξ₁ * t))|
      ≤ |c| * (kp / k * (β * exp 0.158 / (3 + β)) / 2.592
          * ∫ t in a..(a + 1), |K t| * (exp (3 * t) + exp (3 * (t - 1)))) := by
  have key := S.kernel_strain_wave W hHd hH hK ha
  have e : (fun t => K t * cos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (t - 1 + 1 / 2)))
      = fun t => K t * cos (ψ + ξ₁ * (a + 1) - ξ₁ * t) := by
    funext t
    rw [hψ]
    congr 2
    ring
  rw [e] at key
  have e2 : c * (∫ t in a..(a + 1), K t * (H t - H (t - 1)))
        - (-c * (kp / (k - b))) * ((∫ t in a..(a + 1), K t) - waveRho k b kp ξ₁ ζ₁ β
            * ∫ t in a..(a + 1), K t * cos (ψ + ξ₁ * (a + 1) - ξ₁ * t))
      = c * ((∫ t in a..(a + 1), K t * (H t - H (t - 1)))
        - (-(kp / (k - b))) * ((∫ t in a..(a + 1), K t) - waveRho k b kp ξ₁ ζ₁ β
            * ∫ t in a..(a + 1), K t * cos (ψ + ξ₁ * (a + 1) - ξ₁ * t))) := by ring
  rw [e2, abs_mul]
  exact mul_le_mul_of_nonneg_left key (abs_nonneg c)

/-- Wave form of the multiple of the harmonic strain of the crossing bond. -/
theorem SupKData.crossing_bond_wave (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {H : ℝ → ℝ}
    (hHd : H = fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re)
    {a ψ : ℝ} (ha : a + 1 ≤ 0)
    (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (a + 1 / 2)) (c : ℝ) :
    |c * (H (a + 1) - H a)
        - (-c * (kp / (k - b))) * (1 - waveRho k b kp ξ₁ ζ₁ β * cos ψ)|
      ≤ |c| * (kp / k * (β * exp 0.158 / (3 + β)) / 2.592
          * (exp (3 * (a + 1)) + exp (3 * a))) := by
  have key := S.strain_wave_cos W ha
  rw [← hψ] at key
  have e2 : c * (H (a + 1) - H a)
        - (-c * (kp / (k - b))) * (1 - waveRho k b kp ξ₁ ζ₁ β * cos ψ)
      = c * ((H (a + 1) - H a)
        - (-(kp / (k - b)) * (1 - waveRho k b kp ξ₁ ζ₁ β * cos ψ))) := by ring
  rw [e2, abs_mul, hHd]
  exact mul_le_mul_of_nonneg_left key (abs_nonneg c)

/-- **The crossing strain in normal form.**  `Mv`, `Cv`, `Ms`, `Cs` are the masses and wave
integrals of the two window kernels, `Rv`, `Rs`, `R0` the evanescent rests. -/
theorem SupKData.crossing_wave (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm)
    {k₁ ηs d ε ω L α β' : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 < k) (hk₁ : 0 ≤ k₁) (hkb : b ≤ k)
    (hkp : 0 ≤ kp) (hω0 : 0 < ω) (hωπ : ω ≤ π) (hω : ω ^ 2 * b = k)
    (hηs : ηs ≤ -1) (hL : 1 ≤ L)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ}
    (hHd : H = fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re)
    (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {wt : ℝ → ℝ} (hwt : Continuous wt) {glo ghi : ℝ}
    (hwake : ∀ t, ηs ≤ t → t ≤ ηs + 1 → glo ≤ U t - U (t - 1) - d ∧ U t - U (t - 1) - d ≤ ghi)
    (hD : ∀ s, ηs + 1 ≤ s → |U s - c * H s| ≤ wt s)
    (hvpos : ∀ t, ηs ≤ t → t ≤ ηs + 1 → 0 ≤ compV k b ω ηs (cubT L α β' (ηs + 1))
      (cubT1 L α β' (ηs + 1)) (cubT2 L α β' (ηs + 1)) (cubT3 L β') t)
    (hN : 0 < b * α - k * compV k b ω ηs (cubT L α β' (ηs + 1))
      (cubT1 L α β' (ηs + 1)) (cubT2 L α β' (ηs + 1)) (cubT3 L β') (ηs + 1))
    {ψ : ℝ} (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) :
    let ψc := cubT L α β' (ηs + 1)
    let ψ1 := cubT1 L α β' (ηs + 1)
    let ψ2 := cubT2 L α β' (ηs + 1)
    let v := compV k b ω ηs ψc ψ1 ψ2 (cubT3 L β')
    let v1 := compV1 k b ω ηs ψc ψ1 ψ2 (cubT3 L β')
    let N := b * α - k * v (ηs + 1)
    let Γ := b * N * ω * (1 - cos ω) - b * (k * v1 (ηs + 1) - b * (β' - 2 * α / L)) * sin ω
    let Mv := ∫ t in ηs..(ηs + 1), v t
    let Cv := ∫ t in ηs..(ηs + 1), v t * cos (ψ + ξ₁ * (ηs + 1) - ξ₁ * t)
    let Wv := ∫ t in ηs..(ηs + 1), v t * wt (t + 1)
    let Ms := ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs))
    let Cs := ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * cos (ψ + ξ₁ * (ηs + 1) - ξ₁ * t)
    let Ws := ∫ t in ηs..(ηs + 1), sin (ω * (t - ηs)) * wt (t + 1)
    let GR := greenW k kp b (ηs + 1) (ηs + 1 + L) ψc ψ2 wt
    let R := kp / k * (β * exp 0.158 / (3 + β)) / 2.592
    let R0 := |c| * (R * (exp (3 * (ηs + 1)) + exp (3 * ηs)))
    let Rv := |c| * (R * ∫ t in ηs..(ηs + 1), |v t| * (exp (3 * t) + exp (3 * (t - 1))))
    let Rs := |c| * (R * ∫ t in ηs..(ηs + 1),
      |sin (ω * (t - ηs))| * (exp (3 * t) + exp (3 * (t - 1))))
    let ρ := waveRho k b kp ξ₁ ζ₁ β
    let rh := -c * (kp / (k - b))
    let A := ω * sin ω * k / N
    let rest := R0 + A * Rv + ω * Rs + |Γ| * wt (ηs + 1) / (b * N * ω) + A * Wv
      + sin ω * GR / (N * ω) + ω * Ws
    rh * ((1 - ρ * cos ψ) - A * (Mv - ρ * Cv) - ω * (Ms - ρ * Cs)) - d * (1 - ω * Ms - A * Mv)
        + glo * (k₁ / k) * (A * Mv + ω * Ms) - rest ≤ U (ηs + 1) - U ηs - d
    ∧ U (ηs + 1) - U ηs - d
      ≤ rh * ((1 - ρ * cos ψ) - A * (Mv - ρ * Cv) - ω * (Ms - ρ * Cs))
        - d * (1 - ω * Ms - A * Mv) + ghi * (k₁ / k) * (A * Mv + ω * Ms) + rest := by
  intro ψc ψ1 ψ2 v v1 N Γ Mv Cv Wv Ms Cs Ws GR R R0 Rv Rs ρ rh A rest
  have key := h.crossing_bounds hk hk₁ hkb hkp hω0 hωπ hω hηs hL hH hH1 hEH hH2 hwt hwake hD
    hvpos hN.le
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t =>
    (compV_hasDerivAt hω0.ne' cubT_hasDerivAt cubT2_hasDerivAt t).continuousAt
  have hb : 0 < b := by
    have : 0 < ω ^ 2 * b := by rw [hω]; exact hk
    by_contra hneg
    have h1 : b ≤ 0 := not_lt.mp hneg
    nlinarith [sq_nonneg ω]
  have ha : ηs + 1 ≤ 0 := by linarith
  have h0 := S.crossing_bond_wave W hHd ha hψ c
  have hv := S.kernel_wave_phase W hHd hcH hvc ha hψ c
  have hs := S.kernel_wave_phase W hHd hcH (K := fun t => sin (ω * (t - ηs))) (by fun_prop)
    ha hψ c
  have hsin : 0 ≤ sin ω := sin_nonneg_of_nonneg_of_le_pi hω0.le hωπ
  have hκ : k₁ / k * k = k₁ := by field_simp
  exact ⟨crossing_normal_lo hb hN hω0 hsin hω hκ h0 hv hs key.1,
    crossing_normal_hi hb hN hω0 hsin hω hκ h0 hv hs key.2⟩

/-- **The multiple relation in normal form** (matched kernel `k v(ηs + 1) = b α`). -/
theorem SupKData.multiple_wave (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm)
    {k₁ ηs d ε ω L α β' : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}
    (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 < k) (hk₁ : 0 ≤ k₁) (hkb : b ≤ k)
    (hkp : 0 ≤ kp) (hω0 : 0 < ω) (hω : ω ^ 2 * b = k)
    (hηs : ηs ≤ -1) (hL : 1 ≤ L)
    {H H1 : ℝ → ℝ} {EH : Set ℝ} {c : ℝ}
    (hHd : H = fun t => (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) t).re)
    (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hEH : EH.Countable)
    (hH2 : ∀ x, x ∉ EH → ηs < x → HasDerivAt H1 (stiffRhs k kp H x / b) x)
    {wt : ℝ → ℝ} (hwt : Continuous wt) {glo ghi : ℝ}
    (hwake : ∀ t, ηs ≤ t → t ≤ ηs + 1 → glo ≤ U t - U (t - 1) - d ∧ U t - U (t - 1) - d ≤ ghi)
    (hD : ∀ s, ηs + 1 ≤ s → |U s - c * H s| ≤ wt s)
    (hvpos : ∀ t, ηs ≤ t → t ≤ ηs + 1 → 0 ≤ compV k b ω ηs (cubT L α β' (ηs + 1))
      (cubT1 L α β' (ηs + 1)) (cubT2 L α β' (ηs + 1)) (cubT3 L β') t)
    (hmatch : k * compV k b ω ηs (cubT L α β' (ηs + 1)) (cubT1 L α β' (ηs + 1))
        (cubT2 L α β' (ηs + 1)) (cubT3 L β') (ηs + 1) = b * α)
    {ψ : ℝ} (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) :
    let ψc := cubT L α β' (ηs + 1)
    let ψ1 := cubT1 L α β' (ηs + 1)
    let ψ2 := cubT2 L α β' (ηs + 1)
    let v := compV k b ω ηs ψc ψ1 ψ2 (cubT3 L β')
    let v1 := compV1 k b ω ηs ψc ψ1 ψ2 (cubT3 L β')
    let Γ := b * (β' - 2 * α / L) - k * v1 (ηs + 1)
    let Mv := ∫ t in ηs..(ηs + 1), v t
    let Cv := ∫ t in ηs..(ηs + 1), v t * cos (ψ + ξ₁ * (ηs + 1) - ξ₁ * t)
    let Wv := ∫ t in ηs..(ηs + 1), v t * wt (t + 1)
    let GR := greenW k kp b (ηs + 1) (ηs + 1 + L) ψc ψ2 wt
    let R := kp / k * (β * exp 0.158 / (3 + β)) / 2.592
    let Rv := |c| * (R * ∫ t in ηs..(ηs + 1), |v t| * (exp (3 * t) + exp (3 * (t - 1))))
    let ρ := waveRho k b kp ξ₁ ζ₁ β
    let rh := -c * (kp / (k - b))
    let rest := Rv + Wv + b * (|Γ| * wt (ηs + 1) + GR) / k ^ 2
    rh * (Mv - ρ * Cv) ≤ (d + k₁ / k * ghi) * Mv + rest
    ∧ (d + k₁ / k * glo) * Mv - rest ≤ rh * (Mv - ρ * Cv) := by
  intro ψc ψ1 ψ2 v v1 Γ Mv Cv Wv GR R Rv ρ rh rest
  have key := h.multiple_bounds_wt hk hk₁ hkb hkp hω0 hω hηs hL hH hH1 hEH hH2 hwt hwake hD
    hvpos hmatch
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t =>
    (compV_hasDerivAt hω0.ne' cubT_hasDerivAt cubT2_hasDerivAt t).continuousAt
  have ha : ηs + 1 ≤ 0 := by linarith
  have hv := S.kernel_wave_phase W hHd hcH hvc ha hψ c
  have hκ : k₁ / k * k = k₁ := by field_simp
  exact multiple_normal hk hκ hv key.1 key.2

end LatticeFracture

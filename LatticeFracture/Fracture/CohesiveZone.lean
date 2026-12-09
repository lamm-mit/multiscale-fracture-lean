/-
# The fracture resistance R(v), derived from the bond-snapping rule

Until here the crack tip criterion was an energy statement: the energy release rate `G`
equals the fracture energy `Γ`.  In the atomistic model there is no such rule.  The rule
is local and mechanical: the substrate bond of an atom (a pinning spring of stiffness
`k_p`) snaps when its stretch reaches `r`.

This file derives the energy criterion from the snapping rule, and with it the fracture
resistance `R(v)`.  The bonded part of the chain is described by its Cauchy–Born
continuum on an elastic foundation of stiffness `κ = k_p / a` per unit length:

  `ρ u_tt = σ(u_x)_x - κ u`   (ahead of the tip),

and the crack runs steadily, `u(x,t) = U(x - v t)`, so that the profile `U` in the bonded
part (`ξ = x - v t > 0`), with strain `ε = U'`, satisfies

  `d/dξ [σ(ε) - ρ v² ε] = κ U`,   `U, ε → 0` as `ξ → ∞`.

* `cohesive_energy_criterion`: **for any material** (any `W` with `W' = σ`), every such
  profile satisfies at the tip

    `σ(ε_t) ε_t - W(ε_t) - ρ v² ε_t² / 2 = κ U(0)² / 2`,

  i.e. `G(v) = κ U(0)²/2`.  When the tip bond is at its snapping stretch, `|U(0)| = r`,
  this is `G(v) = κ r²/2 = Γ`: the energy flux into the tip equals the energy of the
  substrate bonds, *at every speed*.  Hence `R(v) = Γ`, independent of `v`.
* `cohesive_energy_criterion_front`: the same balance when the bonded part is at rest
  beyond a front ahead of the tip; a shock front adds its dissipation to `R(v)`.
* `tip_strain_continuous`: the tip strain of the free part is that of the bonded part.
* `travellingProfile_pde`: the travelling profile solves the partial differential
  equation above.
* `harmonicProfile_*`: for the harmonic chain the profile exists and is explicit,
  `U(ξ) = -r exp(-μ ξ)` with `μ² (E - ρ v²) = κ`; the width of the cohesive zone is
  `1/μ = √((E - ρ v²)/κ)`, which shrinks to zero as `v → c`.
* `snapping_crack_speed`: the crack speed follows from the snapping stretch alone:
  the far-field relation `ε_t = ε₀ c/(c+v)` and the tip relation
  `ε_t = r √(κ/(E - ρ v²))` hold together iff `Γ ≤ G₀` and `v = c (G₀ - Γ)/(G₀ + Γ)`.
-/
import LatticeFracture.Fracture.Harmonic
import LatticeFracture.Atomistic.Potential

namespace LatticeFracture

open Filter Topology Set

section General

variable {ρ v κ : ℝ} {W σ U ε ε' S' : ℝ → ℝ}

/-- The first integral of the steady cohesive-zone equation. -/
noncomputable def cohesiveIntegral (ρ v κ : ℝ) (W σ U ε : ℝ → ℝ) (x : ℝ) : ℝ :=
  σ (ε x) * ε x - W (ε x) - ρ / 2 * v ^ 2 * (ε x * ε x) - κ / 2 * (U x * U x)

/-- Along a steady profile the first integral has zero (right) derivative.  Right
derivatives are used so that profiles with a kink (where the strain crosses the onset
strain of a bilinear material) are covered. -/
theorem cohesiveIntegral_hasDerivWithinAt {ξ : ℝ} (hW : ∀ e, HasDerivAt W (σ e) e)
    (hU : HasDerivWithinAt U (ε ξ) (Ici ξ) ξ) (hε : HasDerivWithinAt ε (ε' ξ) (Ici ξ) ξ)
    (hS : HasDerivWithinAt (fun x => σ (ε x)) (S' ξ) (Ici ξ) ξ)
    (hode : S' ξ - ρ * v ^ 2 * ε' ξ = κ * U ξ) :
    HasDerivWithinAt (cohesiveIntegral ρ v κ W σ U ε) 0 (Ici ξ) ξ := by
  have h1 : HasDerivWithinAt (fun x => σ (ε x) * ε x) (S' ξ * ε ξ + σ (ε ξ) * ε' ξ) (Ici ξ) ξ :=
    hS.mul hε
  have h2 : HasDerivWithinAt (fun x => W (ε x)) (σ (ε ξ) * ε' ξ) (Ici ξ) ξ :=
    (hW (ε ξ)).comp_hasDerivWithinAt ξ hε
  have h3 : HasDerivWithinAt (fun x => ε x * ε x) (ε' ξ * ε ξ + ε ξ * ε' ξ) (Ici ξ) ξ :=
    hε.mul hε
  have h4 : HasDerivWithinAt (fun x => U x * U x) (ε ξ * U ξ + U ξ * ε ξ) (Ici ξ) ξ :=
    hU.mul hU
  have h := ((h1.sub h2).sub (h3.const_mul (ρ / 2 * v ^ 2))).sub (h4.const_mul (κ / 2))
  refine h.congr_deriv ?_
  linear_combination (ε ξ) * hode

theorem cohesiveIntegral_continuousOn {s : Set ℝ} (hW : ∀ e, HasDerivAt W (σ e) e)
    (hσ : Continuous σ) (hUc : ContinuousOn U s) (hεc : ContinuousOn ε s) :
    ContinuousOn (cohesiveIntegral ρ v κ W σ U ε) s := by
  have hWc : Continuous W := continuous_iff_continuousAt.mpr fun e => (hW e).continuousAt
  unfold cohesiveIntegral
  have hσε : ContinuousOn (fun x => σ (ε x)) s := hσ.comp_continuousOn hεc
  have hWε : ContinuousOn (fun x => W (ε x)) s := hWc.comp_continuousOn hεc
  exact (((hσε.mul hεc).sub hWε).sub (continuousOn_const.mul (hεc.mul hεc))).sub
    (continuousOn_const.mul (hUc.mul hUc))

/-- The first integral is constant along any stretch `[0, ℓ]` of a steady profile. -/
theorem cohesiveIntegral_eq_tip {ℓ : ℝ} (hW : ∀ e, HasDerivAt W (σ e) e)
    (hσ : Continuous σ) (hUc : ContinuousOn U (Icc 0 ℓ)) (hεc : ContinuousOn ε (Icc 0 ℓ))
    (hU : ∀ ξ ∈ Ico 0 ℓ, HasDerivWithinAt U (ε ξ) (Ici ξ) ξ)
    (hε : ∀ ξ ∈ Ico 0 ℓ, HasDerivWithinAt ε (ε' ξ) (Ici ξ) ξ)
    (hS : ∀ ξ ∈ Ico 0 ℓ, HasDerivWithinAt (fun x => σ (ε x)) (S' ξ) (Ici ξ) ξ)
    (hode : ∀ ξ ∈ Ico 0 ℓ, S' ξ - ρ * v ^ 2 * ε' ξ = κ * U ξ) :
    ∀ x ∈ Icc 0 ℓ, cohesiveIntegral ρ v κ W σ U ε x = cohesiveIntegral ρ v κ W σ U ε 0 :=
  constant_of_has_deriv_right_zero (cohesiveIntegral_continuousOn hW hσ hUc hεc)
    (fun ξ hξ => cohesiveIntegral_hasDerivWithinAt hW (hU ξ hξ) (hε ξ hξ) (hS ξ hξ) (hode ξ hξ))

/-- **The energy criterion, derived.**  For any material and any steady profile of the
bonded part that decays ahead of the tip, the dynamic energy release rate at the tip
equals the energy stored in the tip's substrate bond per unit length. -/
theorem cohesive_energy_criterion (hW : ∀ e, HasDerivAt W (σ e) e) (hW0 : W 0 = 0)
    (hσ : Continuous σ) (hUc : ContinuousOn U (Ici 0)) (hεc : ContinuousOn ε (Ici 0))
    (hU : ∀ ξ, 0 ≤ ξ → HasDerivWithinAt U (ε ξ) (Ici ξ) ξ)
    (hε : ∀ ξ, 0 ≤ ξ → HasDerivWithinAt ε (ε' ξ) (Ici ξ) ξ)
    (hS : ∀ ξ, 0 ≤ ξ → HasDerivWithinAt (fun x => σ (ε x)) (S' ξ) (Ici ξ) ξ)
    (hode : ∀ ξ, 0 ≤ ξ → S' ξ - ρ * v ^ 2 * ε' ξ = κ * U ξ)
    (hUlim : Tendsto U atTop (𝓝 0)) (hεlim : Tendsto ε atTop (𝓝 0)) :
    tipEnergyRelease ρ W σ v (ε 0) = κ / 2 * U 0 ^ 2 := by
  have hWc : Continuous W := continuous_iff_continuousAt.mpr fun e => (hW e).continuousAt
  -- constant on the bonded part
  have hconst : ∀ x, 0 ≤ x →
      cohesiveIntegral ρ v κ W σ U ε x = cohesiveIntegral ρ v κ W σ U ε 0 := by
    intro x hx
    exact cohesiveIntegral_eq_tip (ℓ := x) hW hσ (hUc.mono Icc_subset_Ici_self)
      (hεc.mono Icc_subset_Ici_self) (fun ξ hξ => hU ξ hξ.1) (fun ξ hξ => hε ξ hξ.1)
      (fun ξ hξ => hS ξ hξ.1) (fun ξ hξ => hode ξ hξ.1) x ⟨hx, le_rfl⟩
  -- it tends to zero far ahead of the tip
  have hlim : Tendsto (cohesiveIntegral ρ v κ W σ U ε) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => σ (ε x)) atTop (𝓝 (σ 0)) := (hσ.tendsto 0).comp hεlim
    have h2 : Tendsto (fun x => W (ε x)) atTop (𝓝 (W 0)) := (hWc.tendsto 0).comp hεlim
    have h := (((h1.mul hεlim).sub h2).sub ((hεlim.mul hεlim).const_mul (ρ / 2 * v ^ 2))).sub
      ((hUlim.mul hUlim).const_mul (κ / 2))
    have e : σ 0 * 0 - W 0 - ρ / 2 * v ^ 2 * (0 * 0) - κ / 2 * (0 * 0) = 0 := by
      rw [hW0]; ring
    rw [e] at h
    exact h
  have h0 : cohesiveIntegral ρ v κ W σ U ε 0 = 0 := by
    have hev : (fun _ : ℝ => cohesiveIntegral ρ v κ W σ U ε 0)
        =ᶠ[atTop] cohesiveIntegral ρ v κ W σ U ε := by
      filter_upwards [eventually_ge_atTop 0] with y hy
      exact (hconst y hy).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
  unfold cohesiveIntegral at h0
  unfold tipEnergyRelease
  linear_combination h0

/-- **Energy criterion with a front ahead of the tip.**  If the bonded part is disturbed
only up to a front at distance `ℓ` ahead of the tip (where the displacement is still
zero), the energy release rate at the tip is the bond energy **plus** the energy flux
`G` evaluated at the state `ε(ℓ)` just behind the front.  For a shock front this second
term is the energy dissipated in the shock (`shock_flux_eq`), so the fracture resistance
seen from the far field is `R(v) = Γ + D(v)`. -/
theorem cohesive_energy_criterion_front {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hW : ∀ e, HasDerivAt W (σ e) e)
    (hσ : Continuous σ) (hUc : ContinuousOn U (Icc 0 ℓ)) (hεc : ContinuousOn ε (Icc 0 ℓ))
    (hU : ∀ ξ ∈ Ico 0 ℓ, HasDerivWithinAt U (ε ξ) (Ici ξ) ξ)
    (hε : ∀ ξ ∈ Ico 0 ℓ, HasDerivWithinAt ε (ε' ξ) (Ici ξ) ξ)
    (hS : ∀ ξ ∈ Ico 0 ℓ, HasDerivWithinAt (fun x => σ (ε x)) (S' ξ) (Ici ξ) ξ)
    (hode : ∀ ξ ∈ Ico 0 ℓ, S' ξ - ρ * v ^ 2 * ε' ξ = κ * U ξ)
    (hfront : U ℓ = 0) :
    tipEnergyRelease ρ W σ v (ε 0) = κ / 2 * U 0 ^ 2 + tipEnergyRelease ρ W σ v (ε ℓ) := by
  have h := cohesiveIntegral_eq_tip hW hσ hUc hεc hU hε hS hode ℓ ⟨hℓ, le_rfl⟩
  unfold cohesiveIntegral at h
  rw [hfront] at h
  unfold tipEnergyRelease
  linear_combination -h

/-- Across a shock that runs with the tip speed `v` into material at rest, the momentum
jump condition is `σ(ε_s) = ρ v² ε_s`, and the flux `G` behind it is the area between
the Rayleigh line and the stress–strain curve: `G(ε_s) = ρ v² ε_s²/2 - W(ε_s)`. -/
theorem shock_flux_eq {εs : ℝ} (hR : σ εs = ρ * v ^ 2 * εs) :
    tipEnergyRelease ρ W σ v εs = ρ / 2 * v ^ 2 * εs ^ 2 - W εs := by
  unfold tipEnergyRelease
  rw [hR]; ring

/-- **Strain is continuous at the tip.**  The tip carries no point force, so the momentum
flux `σ(ε) - ρ v² ε` is continuous there; where this flux is strictly monotone in the
strain (crack slower than the local wave speeds) the strain itself is continuous.  Hence
the tip strain of the free part equals the tip strain of the bonded part, and
`cohesive_energy_criterion` is the criterion `G = Γ` used for the free part. -/
theorem tip_strain_continuous {s : Set ℝ}
    (hmono : StrictMonoOn (fun e => σ e - ρ * v ^ 2 * e) s) {e₁ e₂ : ℝ} (h₁ : e₁ ∈ s)
    (h₂ : e₂ ∈ s) (h : σ e₁ - ρ * v ^ 2 * e₁ = σ e₂ - ρ * v ^ 2 * e₂) : e₁ = e₂ :=
  hmono.injOn h₁ h₂ h

/-- The travelling profile solves the equation of motion of the bonded part,
`ρ u_tt = σ(u_x)_x - κ u`, with `u(x,t) = U(x - v t)`: here `u_t = -v ε(x - v t)`,
`u_x = ε(x - v t)`. -/
theorem travellingProfile_pde {x t : ℝ} (hU : HasDerivAt U (ε (x - v * t)) (x - v * t))
    (hε : HasDerivAt ε (ε' (x - v * t)) (x - v * t))
    (hS : HasDerivAt (fun y => σ (ε y)) (S' (x - v * t)) (x - v * t))
    (hode : S' (x - v * t) - ρ * v ^ 2 * ε' (x - v * t) = κ * U (x - v * t)) :
    HasDerivAt (fun s => U (x - v * s)) (-v * ε (x - v * t)) t ∧
    HasDerivAt (fun y => U (y - v * t)) (ε (x - v * t)) x ∧
    HasDerivAt (fun s => -v * ε (x - v * s)) (v ^ 2 * ε' (x - v * t)) t ∧
    HasDerivAt (fun y => σ (ε (y - v * t))) (S' (x - v * t)) x ∧
    ρ * (v ^ 2 * ε' (x - v * t)) = S' (x - v * t) - κ * U (x - v * t) := by
  have hx : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' (x - v * t) →
      HasDerivAt (fun y => f (y - v * t)) f' x := by
    intro f f' hf
    have h1 : HasDerivAt (fun y => f (y + -(v * t))) f' x :=
      hasDerivAt_comp_add_const' (by rw [← sub_eq_add_neg]; exact hf)
    simpa only [← sub_eq_add_neg] using h1
  refine ⟨hasDerivAt_comp_sub_mul hU, hx hU, ?_, hx hS, ?_⟩
  · have h := (hasDerivAt_comp_sub_mul hε).const_mul (-v)
    exact h.congr_deriv (by ring)
  · linear_combination (-1 : ℝ) * hode

end General

/-! ## Harmonic chain: the explicit cohesive zone -/

section Harmonic

variable {E ρ κ r v c : ℝ}

/-- Decay rate of the cohesive zone, `μ = √(κ / (E - ρ v²))`. -/
noncomputable def zoneDecay (E ρ κ v : ℝ) : ℝ := √(κ / (E - ρ * v ^ 2))

theorem zoneDecay_sq (hκ : 0 ≤ κ) (hsub : 0 < E - ρ * v ^ 2) :
    zoneDecay E ρ κ v ^ 2 * (E - ρ * v ^ 2) = κ := by
  unfold zoneDecay
  rw [Real.sq_sqrt (div_nonneg hκ hsub.le)]
  field_ring

theorem zoneDecay_pos (hκ : 0 < κ) (hsub : 0 < E - ρ * v ^ 2) : 0 < zoneDecay E ρ κ v :=
  Real.sqrt_pos.mpr (div_pos hκ hsub)

/-- Displacement profile of the bonded part ahead of a steadily moving tip whose
substrate bond is at the snapping stretch `r`. -/
noncomputable def harmonicProfile (E ρ κ r v : ℝ) (ξ : ℝ) : ℝ :=
  -r * Real.exp (-(zoneDecay E ρ κ v * ξ))

/-- Its strain. -/
noncomputable def harmonicProfileStrain (E ρ κ r v : ℝ) (ξ : ℝ) : ℝ :=
  zoneDecay E ρ κ v * r * Real.exp (-(zoneDecay E ρ κ v * ξ))

private theorem hasDerivAt_expDecay (μ ξ : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(μ * x))) (-μ * Real.exp (-(μ * ξ))) ξ := by
  have h1 : HasDerivAt (fun x : ℝ => -(μ * x)) (-μ) ξ := by
    have h := ((hasDerivAt_id ξ).const_mul μ).neg
    exact h.congr_deriv (by ring)
  have h2 := h1.exp
  exact h2.congr_deriv (by ring)

theorem harmonicProfile_hasDerivAt (E ρ κ r v ξ : ℝ) :
    HasDerivAt (harmonicProfile E ρ κ r v) (harmonicProfileStrain E ρ κ r v ξ) ξ := by
  have h := (hasDerivAt_expDecay (zoneDecay E ρ κ v) ξ).const_mul (-r)
  exact h.congr_deriv (by unfold harmonicProfileStrain; ring)

theorem harmonicProfileStrain_hasDerivAt (E ρ κ r v ξ : ℝ) :
    HasDerivAt (harmonicProfileStrain E ρ κ r v)
      (-(zoneDecay E ρ κ v ^ 2 * r * Real.exp (-(zoneDecay E ρ κ v * ξ)))) ξ := by
  have h := (hasDerivAt_expDecay (zoneDecay E ρ κ v) ξ).const_mul (zoneDecay E ρ κ v * r)
  exact h.congr_deriv (by ring)

/-- The profile satisfies the steady equation of the bonded part,
`(E - ρ v²) ε' = κ U`. -/
theorem harmonicProfile_ode (hκ : 0 ≤ κ) (hsub : 0 < E - ρ * v ^ 2) (r ξ : ℝ) :
    E * -(zoneDecay E ρ κ v ^ 2 * r * Real.exp (-(zoneDecay E ρ κ v * ξ)))
        - ρ * v ^ 2 * -(zoneDecay E ρ κ v ^ 2 * r * Real.exp (-(zoneDecay E ρ κ v * ξ)))
      = κ * harmonicProfile E ρ κ r v ξ := by
  have h := zoneDecay_sq (E := E) (ρ := ρ) (v := v) hκ hsub
  unfold harmonicProfile
  linear_combination (-(r * Real.exp (-(zoneDecay E ρ κ v * ξ)))) * h

theorem tendsto_expDecay {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun ξ : ℝ => Real.exp (-(μ * ξ))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)

theorem harmonicProfile_tendsto (hκ : 0 < κ) (hsub : 0 < E - ρ * v ^ 2) (r : ℝ) :
    Tendsto (harmonicProfile E ρ κ r v) atTop (𝓝 0) := by
  have h := (tendsto_expDecay (zoneDecay_pos hκ hsub)).const_mul (-r)
  rw [mul_zero] at h
  exact h

theorem harmonicProfileStrain_tendsto (hκ : 0 < κ) (hsub : 0 < E - ρ * v ^ 2) (r : ℝ) :
    Tendsto (harmonicProfileStrain E ρ κ r v) atTop (𝓝 0) := by
  have h := (tendsto_expDecay (zoneDecay_pos hκ hsub)).const_mul (zoneDecay E ρ κ v * r)
  rw [mul_zero] at h
  exact h

/-- **Harmonic chain: `G(v) = Γ` at every subsonic speed, from the snapping rule.**
Obtained by applying `cohesive_energy_criterion` to the explicit profile: with the tip
bond at its snapping stretch `r`, the tip strain is `μ r` and the energy release rate is
`κ r² / 2`. -/
theorem harmonic_snapping_energy (hκ : 0 < κ) (hsub : 0 < E - ρ * v ^ 2) (r : ℝ) :
    tipEnergyRelease ρ (fun e => E / 2 * e ^ 2) (fun e => E * e) v (zoneDecay E ρ κ v * r)
      = κ / 2 * r ^ 2 := by
  have hW : ∀ e : ℝ, HasDerivAt (fun e : ℝ => E / 2 * e ^ 2) (E * e) e := fun e =>
    (harmonic E).hasDerivAt e
  have key := cohesive_energy_criterion (ρ := ρ) (v := v) (κ := κ)
    (W := fun e => E / 2 * e ^ 2) (σ := fun e => E * e)
    (U := harmonicProfile E ρ κ r v) (ε := harmonicProfileStrain E ρ κ r v)
    (ε' := fun ξ => -(zoneDecay E ρ κ v ^ 2 * r * Real.exp (-(zoneDecay E ρ κ v * ξ))))
    (S' := fun ξ => E * -(zoneDecay E ρ κ v ^ 2 * r * Real.exp (-(zoneDecay E ρ κ v * ξ))))
    hW (by simp) (by fun_prop)
    (continuous_iff_continuousAt.mpr fun ξ =>
      (harmonicProfile_hasDerivAt E ρ κ r v ξ).continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun ξ =>
      (harmonicProfileStrain_hasDerivAt E ρ κ r v ξ).continuousAt).continuousOn
    (fun ξ _ => (harmonicProfile_hasDerivAt E ρ κ r v ξ).hasDerivWithinAt)
    (fun ξ _ => (harmonicProfileStrain_hasDerivAt E ρ κ r v ξ).hasDerivWithinAt)
    (fun ξ _ => ((harmonicProfileStrain_hasDerivAt E ρ κ r v ξ).const_mul E).hasDerivWithinAt)
    (fun ξ _ => harmonicProfile_ode hκ.le hsub r ξ)
    (harmonicProfile_tendsto hκ hsub r) (harmonicProfileStrain_tendsto hκ hsub r)
  have e1 : harmonicProfileStrain E ρ κ r v 0 = zoneDecay E ρ κ v * r := by
    simp [harmonicProfileStrain]
  have e2 : harmonicProfile E ρ κ r v 0 = -r := by simp [harmonicProfile]
  rw [e1, e2] at key
  rw [key]
  ring

/-- **Crack speed from the snapping stretch alone** (harmonic chain).  The far-field
solution requires the tip strain `ε₀ c/(c+v)`; the cohesive zone with the tip bond at its
snapping stretch requires the tip strain `r √(κ/(E - ρ v²))`.  Both hold for a speed
`0 ≤ v < c` iff `Γ ≤ G₀` and `v = c (G₀ - Γ)/(G₀ + Γ)`, where `Γ = κ r²/2` and
`G₀ = E ε₀²/2`.  No energy criterion is assumed. -/
theorem snapping_crack_speed {ε₀ : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hE : E = ρ * c ^ 2)
    (hκ : 0 < κ) (hr : 0 < r) (hε : 0 < ε₀) :
    (0 ≤ v ∧ v < c ∧ tipStrain ε₀ c v = zoneDecay E ρ κ v * r)
      ↔ (κ / 2 * r ^ 2 ≤ E / 2 * ε₀ ^ 2 ∧
          v = c * (E / 2 * ε₀ ^ 2 - κ / 2 * r ^ 2) / (E / 2 * ε₀ ^ 2 + κ / 2 * r ^ 2)) := by
  have hEpos : 0 < E := by rw [hE]; positivity
  have hG : 0 < E / 2 * ε₀ ^ 2 := by positivity
  have hΓ : 0 < κ / 2 * r ^ 2 := by positivity
  have hsub : ∀ w : ℝ, 0 ≤ w → w < c → 0 < E - ρ * w ^ 2 := by
    intro w hw0 hw1
    rw [hE]
    have : w ^ 2 < c ^ 2 := by nlinarith
    nlinarith
  -- for an admissible speed, the tip-strain match is equivalent to `G = Γ`
  have key : ∀ w : ℝ, 0 ≤ w → w < c →
      (tipStrain ε₀ c w = zoneDecay E ρ κ w * r ↔
        tipEnergyRelease ρ (fun e => E / 2 * e ^ 2) (fun e => E * e) w (tipStrain ε₀ c w)
          = κ / 2 * r ^ 2) := by
    intro w hw0 hw1
    have hs := hsub w hw0 hw1
    have hμ := zoneDecay_sq (E := E) (ρ := ρ) (v := w) hκ.le hs
    have hμpos := zoneDecay_pos hκ hs
    have ht : 0 < tipStrain ε₀ c w := by
      unfold tipStrain
      have : 0 < c + w := by linarith
      positivity
    have hG' : tipEnergyRelease ρ (fun e => E / 2 * e ^ 2) (fun e => E * e) w (tipStrain ε₀ c w)
        = tipStrain ε₀ c w ^ 2 * (E - ρ * w ^ 2) / 2 := by
      unfold tipEnergyRelease; ring
    rw [hG']
    constructor
    · intro h
      rw [h]
      linear_combination (r ^ 2 / 2) * hμ
    · intro h
      have hsq : tipStrain ε₀ c w ^ 2 = (zoneDecay E ρ κ w * r) ^ 2 := by
        have h1 : tipStrain ε₀ c w ^ 2 * (E - ρ * w ^ 2)
            = (zoneDecay E ρ κ w * r) ^ 2 * (E - ρ * w ^ 2) := by
          linear_combination (2 : ℝ) * h - r ^ 2 * hμ
        exact mul_right_cancel₀ hs.ne' h1
      have hpos : 0 ≤ zoneDecay E ρ κ w * r := by positivity
      exact (sq_eq_sq₀ ht.le hpos).mp hsq
  rw [← harmonic_crack_speed hc hE hG hΓ]
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, (key v h0 h1).mp h⟩
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, (key v h0 h1).mpr h⟩

end Harmonic

end LatticeFracture

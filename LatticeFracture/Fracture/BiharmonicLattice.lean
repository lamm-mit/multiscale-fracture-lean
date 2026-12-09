/-
# The steady crack in a lattice with a nonlinear pair potential

Newtonian lattice, any pair potential `P` (force `P.force`, energy `P.energy`), substrate
springs `k_p` ahead of the tip.  Steady motion `u_n(t) = U(n - w t)`:

  `m w² U''(η) = P.force(U(η+1) - U(η)) - P.force(U(η) - U(η-1)) - k_p U(η) · [η > 0]`.

* `nlFlux`: `J(η) = m w² U'²/2 - ∫_{η-1}^{η} P.force(U(s+1) - U(s)) U'(s) ds
  + P.energy(U(η) - U(η-1))`.
* `SteadyNonlinearCrack.flux_eq`: **exact first integral**, `J(η) = -k_p U(0)²/2` for
  `η ≤ 0`, for any pair potential with continuous force.
* `biharmonic_lattice_energy_balance`: for the biharmonic lattice whose wake lies on the
  large-stretch branch,

    `(k₁ - m w²) ε²/2 - (k₁ - k₀) dₒₙ²/2 = k_p r²/2 + (k₁ A²/2)(2(1 - cos ξ) - ξ sin ξ)`.

  The left side is `σ(ε) ε - W(ε) - m w² ε²/2` for the bilinear law: the energy release
  per bond.  So `R(v) = Γ + radiated energy ≥ Γ` in the biharmonic lattice
  (`biharmonic_lattice_resistance_ge`).
* `SteadyNonlinearCrack.harmonic_of_le`: if no bond is stretched beyond the onset, the
  profile is a steady crack of the harmonic lattice with `k₀`, so the exact `R(v)` of
  `WienerHopf/Resistance` applies.
-/
import LatticeFracture.Atomistic.LatticeCrack
import LatticeFracture.Fracture.CohesiveBiharmonic

namespace LatticeFracture

open Filter Topology Set

/-- Profile of a steady crack in a lattice with pair potential `P`. -/
structure SteadyNonlinearCrack (P : PairPotential) (m kp w : ℝ) (U U1 U2 : ℝ → ℝ) : Prop where
  deriv : ∀ η, HasDerivAt U (U1 η) η
  deriv2 : ∀ η, η ≠ 0 → HasDerivAt U1 (U2 η) η
  cont1 : Continuous U1
  free : ∀ η, η < 0 →
    m * w ^ 2 * U2 η = P.force (U (η + 1) - U η) - P.force (U η - U (η - 1))
  bonded : ∀ η, 0 < η →
    m * w ^ 2 * U2 η = P.force (U (η + 1) - U η) - P.force (U η - U (η - 1)) - kp * U η

section

variable {P : PairPotential} {m kp w : ℝ} {U U1 U2 : ℝ → ℝ}

theorem PairPotential.energy_continuous (P : PairPotential) : Continuous P.energy :=
  continuous_iff_continuousAt.mpr fun d => (P.hasDerivAt d).continuousAt

/-- Power of a bond on the atom behind it. -/
def forcePower (P : PairPotential) (U U1 : ℝ → ℝ) (s : ℝ) : ℝ :=
  P.force (U (s + 1) - U s) * U1 s

/-- Energy flux of the nonlinear lattice through the moving frame. -/
noncomputable def nlFlux (P : PairPotential) (m w : ℝ) (U U1 : ℝ → ℝ) (η : ℝ) : ℝ :=
  m * w ^ 2 / 2 * (U1 η * U1 η) - (∫ s in (η - 1)..η, forcePower P U U1 s)
    + P.energy (U η - U (η - 1))

theorem forcePower_continuous (hf : Continuous P.force) (hU : Continuous U)
    (hU1 : Continuous U1) : Continuous (forcePower P U U1) :=
  (hf.comp ((hU.comp (continuous_id.add continuous_const)).sub hU)).mul hU1

theorem nlFlux_continuous (hf : Continuous P.force) (hU : Continuous U) (hU1 : Continuous U1) :
    Continuous (nlFlux P m w U U1) := by
  have hI := cellIntegral_continuous (forcePower_continuous hf hU hU1)
  have hs : Continuous (fun x => U (x - 1)) := hU.comp (continuous_id.sub continuous_const)
  exact ((continuous_const.mul (hU1.mul hU1)).sub hI).add
    (P.energy_continuous.comp (hU.sub hs))

theorem nlFlux_hasDerivAt {u2 η : ℝ} (hf : Continuous P.force)
    (hU : ∀ x, HasDerivAt U (U1 x) x) (hc : Continuous U1) (h2 : HasDerivAt U1 u2 η) :
    HasDerivAt (nlFlux P m w U U1)
      (U1 η * (m * w ^ 2 * u2 - (P.force (U (η + 1) - U η) - P.force (U η - U (η - 1))))) η := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  have hI := cellIntegral_hasDerivAt (forcePower_continuous hf hUc hc) η
  have hB : HasDerivAt (fun x => U x - U (x - 1)) (U1 η - U1 (η - 1)) η :=
    (hU η).sub (HasDerivAt.comp_sub_const η 1 (hU (η - 1)))
  have hE : HasDerivAt (fun x => P.energy (U x - U (x - 1)))
      (P.force (U η - U (η - 1)) * (U1 η - U1 (η - 1))) η :=
    (P.hasDerivAt (U η - U (η - 1))).comp η hB
  have h : HasDerivAt (nlFlux P m w U U1) _ η :=
    (((h2.mul h2).const_mul (m * w ^ 2 / 2)).sub hI).add hE
  refine h.congr_deriv ?_
  simp only [forcePower, sub_add_cancel]
  ring

/-- **Exact first integral of the nonlinear lattice.** -/
theorem SteadyNonlinearCrack.flux_eq (h : SteadyNonlinearCrack P m kp w U U1 U2)
    (hf : Continuous P.force) (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) :
    ∀ η, η ≤ 0 → nlFlux P m w U U1 η = -(kp / 2 * (U 0 * U 0)) := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
  have hJc : Continuous (nlFlux P m w U U1) := nlFlux_continuous hf hUc h.cont1
  set G : ℝ → ℝ := fun η => nlFlux P m w U U1 η + kp / 2 * (U η * U η) with hG
  have hGc : Continuous G := hJc.add (continuous_const.mul (hUc.mul hUc))
  have hGd : ∀ η, 0 < η → HasDerivAt G 0 η := by
    intro η hη
    have h1 := nlFlux_hasDerivAt (m := m) (w := w) hf h.deriv h.cont1 (h.deriv2 η hη.ne')
    have h2 := ((h.deriv η).mul (h.deriv η)).const_mul (kp / 2)
    refine (h1.add h2).congr_deriv ?_
    linear_combination (U1 η) * h.bonded η hη
  have hGconst : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), G x = G y := by
    intro x hx y hy
    refine IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi ?_ ?_ hx hy
    · intro z hz; exact (hGd z hz).differentiableAt.differentiableWithinAt
    · intro z hz; exact (hGd z hz).deriv
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have hst : Tendsto (fun x => U (x + 1) - U x) atTop (𝓝 0) := by
      have := (tendsto_shift_atTop 1 hU0).sub hU0
      simpa using this
    have hfo : Tendsto (fun x => P.force (U (x + 1) - U x)) atTop (𝓝 (P.force 0)) :=
      (hf.tendsto 0).comp hst
    have hp : Tendsto (forcePower P U U1) atTop (𝓝 0) := by
      have := hfo.mul hU1
      rw [mul_zero] at this
      exact this
    have hI := tendsto_cellIntegral_atTop hp
    have hs : Tendsto (fun x => U (x - 1)) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using tendsto_shift_atTop (-1) hU0
    have hd : Tendsto (fun x => U x - U (x - 1)) atTop (𝓝 0) := by
      have := hU0.sub hs
      simpa using this
    have hen : Tendsto (fun x => P.energy (U x - U (x - 1))) atTop (𝓝 0) := by
      have := (P.energy_continuous.tendsto 0).comp hd
      rw [P.energy_zero] at this
      exact this
    have := ((((hU1.mul hU1).const_mul (m * w ^ 2 / 2)).sub hI).add hen).add
      ((hU0.mul hU0).const_mul (kp / 2))
    simpa [G, nlFlux] using this
  have hGzero : ∀ x ∈ Ioi (0 : ℝ), G x = 0 := by
    intro x hx
    have hev : (fun _ : ℝ => G x) =ᶠ[atTop] G := by
      filter_upwards [eventually_gt_atTop 0] with y hy
      exact hGconst x hx y hy
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hGlim
  have hG0 : G 0 = 0 := by
    have ht : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hGc.continuousAt.mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hGzero x hx).symm
    exact tendsto_nhds_unique ht ht0
  have hJ0 : nlFlux P m w U U1 0 = -(kp / 2 * (U 0 * U 0)) := by
    have : nlFlux P m w U U1 0 + kp / 2 * (U 0 * U 0) = 0 := hG0
    linarith
  have hJd : ∀ η, η < 0 → HasDerivAt (nlFlux P m w U U1) 0 η := by
    intro η hη
    have h1 := nlFlux_hasDerivAt (m := m) (w := w) hf h.deriv h.cont1 (h.deriv2 η hη.ne)
    refine h1.congr_deriv ?_
    linear_combination (U1 η) * h.free η hη
  have hJconst : ∀ x ∈ Iio (0 : ℝ), ∀ y ∈ Iio (0 : ℝ),
      nlFlux P m w U U1 x = nlFlux P m w U U1 y := by
    intro x hx y hy
    refine IsOpen.is_const_of_deriv_eq_zero isOpen_Iio isPreconnected_Iio ?_ ?_ hx hy
    · intro z hz; exact (hJd z hz).differentiableAt.differentiableWithinAt
    · intro z hz; exact (hJd z hz).deriv
  intro η hη
  rcases hη.eq_or_lt with rfl | hlt
  · exact hJ0
  · have ht : Tendsto (nlFlux P m w U U1) (𝓝[<] 0) (𝓝 (nlFlux P m w U U1 0)) :=
      hJc.continuousAt.mono_left nhdsWithin_le_nhds
    have htc : Tendsto (nlFlux P m w U U1) (𝓝[<] 0) (𝓝 (nlFlux P m w U U1 η)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hJconst η hlt x hx
    rw [tendsto_nhds_unique htc ht, hJ0]

end

/-! ## The biharmonic lattice -/

theorem biharmonicForce_upper {k₀ k₁ don s : ℝ} (h : don ≤ s) :
    biharmonicForce k₀ k₁ don s = k₁ * s + (k₀ - k₁) * don := by
  unfold biharmonicForce
  split_ifs with h'
  · have : s = don := le_antisymm h' h
    subst this; ring
  · ring

theorem biharmonicEnergy_upper {k₀ k₁ don s : ℝ} (h : don ≤ s) :
    biharmonicEnergy k₀ k₁ don s
      = k₁ / 2 * s ^ 2 + (k₀ - k₁) * don * s + (k₁ - k₀) / 2 * don ^ 2 := by
  unfold biharmonicEnergy
  split_ifs with h'
  · have : s = don := le_antisymm h' h
    subst this; ring
  · ring

theorem biharmonicForce_lower {k₀ k₁ don s : ℝ} (h : s ≤ don) :
    biharmonicForce k₀ k₁ don s = k₀ * s := by
  unfold biharmonicForce
  rw [if_pos h]

section

variable {k₀ k₁ don m kp w : ℝ} {U U1 U2 : ℝ → ℝ}

/-- Where all bonds in the cell behind `η` are on the large-stretch branch, the flux of the
biharmonic lattice is the flux of the harmonic lattice with `k₁`, plus a constant. -/
theorem nlFlux_upper (hdon : 0 ≤ don) (hU : ∀ x, HasDerivAt U (U1 x) x) (hc : Continuous U1)
    {η : ℝ} (hup : ∀ s, η - 1 ≤ s → s ≤ η → don ≤ U (s + 1) - U s) :
    nlFlux (biharmonic k₀ k₁ don hdon) m w U U1 η
      = latticeFlux k₁ m w U U1 η + (k₁ - k₀) / 2 * don ^ 2 := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  have hbp := bondPower_continuous hUc hc
  have e1 : (∫ s in (η - 1)..η, forcePower (biharmonic k₀ k₁ don hdon) U U1 s)
      = ∫ s in (η - 1)..η, (k₁ * bondPower U U1 s + (k₀ - k₁) * don * U1 s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    show biharmonicForce k₀ k₁ don (U (s + 1) - U s) * U1 s = _
    rw [biharmonicForce_upper (hup s hs.1 hs.2)]
    unfold bondPower; ring
  have e2 : (∫ s in (η - 1)..η, (k₁ * bondPower U U1 s + (k₀ - k₁) * don * U1 s))
      = k₁ * (∫ s in (η - 1)..η, bondPower U U1 s) + (k₀ - k₁) * don * (U η - U (η - 1)) := by
    rw [intervalIntegral.integral_add ((hbp.const_mul _).intervalIntegrable _ _)
      ((hc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hU x)
        (hc.intervalIntegrable _ _)]
  have e3 : biharmonicEnergy k₀ k₁ don (U η - U (η - 1))
      = k₁ / 2 * (U η - U (η - 1)) ^ 2 + (k₀ - k₁) * don * (U η - U (η - 1))
        + (k₁ - k₀) / 2 * don ^ 2 := by
    have := hup (η - 1) le_rfl (by linarith)
    rw [sub_add_cancel] at this
    exact biharmonicEnergy_upper this
  unfold nlFlux latticeFlux
  show m * w ^ 2 / 2 * (U1 η * U1 η)
      - (∫ s in (η - 1)..η, forcePower (biharmonic k₀ k₁ don hdon) U U1 s)
      + biharmonicEnergy k₀ k₁ don (U η - U (η - 1)) = _
  rw [e1, e2, e3]
  ring

/-- **Energy balance of the steady crack in the biharmonic lattice.**  If the chain is at
rest far ahead, the tip bond is at its snapping stretch `r`, and behind the tip the profile
approaches the wake `ε η + c₀ + A cos(ξ η + φ)` lying on the large-stretch branch
(`dₒₙ < ε - 2|A|`), then

  `(k₁ - m w²) ε²/2 - (k₁ - k₀) dₒₙ²/2 = k_p r²/2 + (k₁ A²/2)(2(1 - cos ξ) - ξ sin ξ)`. -/
theorem biharmonic_lattice_energy_balance {r ε c₀ A ξ φ : ℝ} (hdon : 0 ≤ don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hξ : ξ ≠ 0) (hd : m * w ^ 2 * ξ ^ 2 = 2 * k₁ * (1 - Real.cos ξ))
    (hw0 : Tendsto (fun x => U x - wakeU ε c₀ A ξ φ x) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - wakeU1 ε A ξ φ x) atBot (𝓝 0))
    (hup : don < ε - 2 * |A|) :
    (k₁ - m * w ^ 2) / 2 * ε ^ 2 - (k₁ - k₀) / 2 * don ^ 2
      = kp / 2 * r ^ 2 + k₁ * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ) := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
  have hflux := h.flux_eq (biharmonicForce_continuous k₀ k₁ don) hU0 hU1
  -- far behind the tip all bonds are on the large-stretch branch
  have hD : Tendsto (fun x => (U (x + 1) - wakeU ε c₀ A ξ φ (x + 1))
      - (U x - wakeU ε c₀ A ξ φ x)) atBot (𝓝 0) := by
    have hs := tendsto_shift_atBot (g := fun x => U x - wakeU ε c₀ A ξ φ x) 1 hw0
    have := hs.sub hw0
    simpa using this
  have hμ : -(ε - 2 * |A| - don) < 0 := by linarith
  obtain ⟨N, hN⟩ := eventually_atBot.mp ((tendsto_order.1 hD).1 _ hμ)
  have hst : ∀ x, x ≤ N → don ≤ U (x + 1) - U x := by
    intro x hx
    have h1 := hN x hx
    have h2 : ε - 2 * |A| ≤ wakeU ε c₀ A ξ φ (x + 1) - wakeU ε c₀ A ξ φ x := by
      unfold wakeU
      have c1 := abs_le.mp (Real.abs_cos_le_one (ξ * (x + 1) + φ))
      have c2 := abs_le.mp (Real.abs_cos_le_one (ξ * x + φ))
      have hA : -|A| ≤ A ∧ A ≤ |A| := ⟨neg_abs_le A, le_abs_self A⟩
      have b1 : -|A| ≤ A * Real.cos (ξ * (x + 1) + φ) := by
        have := abs_le.mp (abs_mul A (Real.cos (ξ * (x + 1) + φ)) ▸
          mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one (ξ * (x + 1) + φ)))
        exact this.1
      have b2 : A * Real.cos (ξ * x + φ) ≤ |A| := by
        have := abs_le.mp (abs_mul A (Real.cos (ξ * x + φ)) ▸
          mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one (ξ * x + φ)))
        exact this.2
      linarith
    linarith
  have hlim := latticeFlux_sub_tendsto (k := k₁) (m := m) (w := w) hUc h.cont1
    (wakeU_continuous ε c₀ A ξ φ) (wakeU1_continuous ε A ξ φ)
    (wake_stretch_bdd ε c₀ A ξ φ) (wake_velocity_bdd ε A ξ φ) hw0 hw1
  have hev : (fun _ : ℝ => -(kp / 2 * (U 0 * U 0)) - (k₁ - k₀) / 2 * don ^ 2
        - -((k₁ - m * w ^ 2) / 2 * ε ^ 2
          - k₁ * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ)))
      =ᶠ[atBot] fun η => latticeFlux k₁ m w U U1 η
        - latticeFlux k₁ m w (wakeU ε c₀ A ξ φ) (wakeU1 ε A ξ φ) η := by
    filter_upwards [eventually_le_atBot 0, eventually_le_atBot N] with η hη hηN
    have e := nlFlux_upper (k₀ := k₀) (k₁ := k₁) (m := m) (w := w) hdon h.deriv h.cont1
      (η := η) fun s _ hs => hst s (by linarith)
    rw [hflux η hη] at e
    rw [latticeFlux_wake hξ hd]
    linarith
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
  rw [htip] at this
  linarith

/-- **In the biharmonic lattice the resistance is at least the bond energy.** -/
theorem biharmonic_lattice_resistance_ge {r ε c₀ A ξ φ : ℝ} (hdon : 0 ≤ don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2) (hk₁ : 0 < k₁)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 2 * Real.pi)
    (hd : m * w ^ 2 * ξ ^ 2 = 2 * k₁ * (1 - Real.cos ξ))
    (hw0 : Tendsto (fun x => U x - wakeU ε c₀ A ξ φ x) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - wakeU1 ε A ξ φ x) atBot (𝓝 0))
    (hup : don < ε - 2 * |A|) :
    kp / 2 * r ^ 2 ≤ (k₁ - m * w ^ 2) / 2 * ε ^ 2 - (k₁ - k₀) / 2 * don ^ 2 := by
  have hb := biharmonic_lattice_energy_balance hdon h hU0 hU1 htip hξ0.ne' hd hw0 hw1 hup
  have hpos := radiation_coeff_pos hξ0 hξ1
  have hrad : 0 ≤ k₁ * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ) := by positivity
  linarith

/-- If no bond is stretched beyond the onset, the steady crack of the biharmonic lattice is
a steady crack of the harmonic lattice with spring constant `k₀`. -/
theorem SteadyNonlinearCrack.harmonic_of_le (hdon : 0 ≤ don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2)
    (hle : ∀ η, U (η + 1) - U η ≤ don) : SteadyLatticeCrack k₀ m kp w U U1 U2 where
  deriv := h.deriv
  deriv2 := h.deriv2
  cont1 := h.cont1
  free η hη := by
    have e := h.free η hη
    have h1 := hle η
    have h2 := hle (η - 1)
    rw [sub_add_cancel] at h2
    change m * w ^ 2 * U2 η = biharmonicForce k₀ k₁ don (U (η + 1) - U η)
      - biharmonicForce k₀ k₁ don (U η - U (η - 1)) at e
    rw [biharmonicForce_lower h1, biharmonicForce_lower h2] at e
    linarith
  bonded η hη := by
    have e := h.bonded η hη
    have h1 := hle η
    have h2 := hle (η - 1)
    rw [sub_add_cancel] at h2
    change m * w ^ 2 * U2 η = biharmonicForce k₀ k₁ don (U (η + 1) - U η)
      - biharmonicForce k₀ k₁ don (U η - U (η - 1)) - kp * U η at e
    rw [biharmonicForce_lower h1, biharmonicForce_lower h2] at e
    linarith

end

end LatticeFracture

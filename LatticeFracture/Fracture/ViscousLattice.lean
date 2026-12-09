/-
# The steady crack in a lattice with bond viscosity

Newtonian lattice with pair potential `P` and a viscous force in every bond: the tension of
bond `n` is `P.force(d_n) + ν ḋ_n`, `d_n = u_{n+1} - u_n`.  Steady motion
`u_n(t) = U(n - w t)` gives `ḋ = -w (U'(η+1) - U'(η))`, so with the bond tension

  `T(η) = P.force(U(η+1) - U(η)) - ν w (U'(η+1) - U'(η))`

the profile satisfies `m w² U''(η) = T(η) - T(η-1) - k_p U(η) · [η > 0]`.

* `viscFlux`: `J(η) = m w² U'²/2 - ∫_{η-1}^{η} T(s) U'(s) ds + P.energy(U(η) - U(η-1))`.
* `viscFlux_hasDerivAt`: along a solution `J' = ν w (U'(η) - U'(η-1))²` behind the tip:
  the flux changes exactly by the viscous dissipation.
* `SteadyViscousCrack.flux_le`: `J(η) ≤ -k_p U(0)²/2` for `η ≤ 0`.
* `SteadyViscousCrack.uniform_wake_le`: with a uniformly strained wake,
  `k_p r²/2 ≤ σ(ε) ε - W(ε) - m w² ε²/2` (the difference is the dissipated energy).
* `viscous_intersonic_speed_limit`: bilinear lattice, crack at least as fast as the sound
  speed of the large-stretch branch: `k_p r² ≤ (k₀ - m w²) d_on²`.

For `ν = 0` this is the lattice of `Fracture/BiharmonicLattice`.
-/
import LatticeFracture.Fracture.UniformWake

namespace LatticeFracture

open Filter Topology Set

/-- Tension of the bond to the right of `s` in the steady frame; `c = ν w`. -/
def viscTension (P : PairPotential) (c : ℝ) (U U1 : ℝ → ℝ) (s : ℝ) : ℝ :=
  P.force (U (s + 1) - U s) - c * (U1 (s + 1) - U1 s)

/-- Profile of a steady crack in a lattice with pair potential `P` and bond viscosity `ν`. -/
structure SteadyViscousCrack (P : PairPotential) (m kp w ν : ℝ) (U U1 U2 : ℝ → ℝ) : Prop where
  deriv : ∀ η, HasDerivAt U (U1 η) η
  deriv2 : ∀ η, η ≠ 0 → HasDerivAt U1 (U2 η) η
  cont1 : Continuous U1
  free : ∀ η, η < 0 →
    m * w ^ 2 * U2 η = viscTension P (ν * w) U U1 η - viscTension P (ν * w) U U1 (η - 1)
  bonded : ∀ η, 0 < η →
    m * w ^ 2 * U2 η
      = viscTension P (ν * w) U U1 η - viscTension P (ν * w) U U1 (η - 1) - kp * U η

section

variable {P : PairPotential} {m kp w ν c : ℝ} {U U1 U2 : ℝ → ℝ}

/-- Without viscosity this is the steady crack of the nonlinear lattice. -/
theorem SteadyViscousCrack.inviscid (h : SteadyViscousCrack P m kp w 0 U U1 U2) :
    SteadyNonlinearCrack P m kp w U U1 U2 where
  deriv := h.deriv
  deriv2 := h.deriv2
  cont1 := h.cont1
  free := fun η hη => by
    have := h.free η hη
    simp only [viscTension, zero_mul, sub_zero] at this
    rw [show η - 1 + 1 = η by ring] at this
    exact this
  bonded := fun η hη => by
    have := h.bonded η hη
    simp only [viscTension, zero_mul, sub_zero] at this
    rw [show η - 1 + 1 = η by ring] at this
    exact this

/-- Power of the bond tension. -/
def viscPower (P : PairPotential) (c : ℝ) (U U1 : ℝ → ℝ) (s : ℝ) : ℝ :=
  viscTension P c U U1 s * U1 s

/-- Energy flux of the viscous lattice through the moving frame. -/
noncomputable def viscFlux (P : PairPotential) (m w c : ℝ) (U U1 : ℝ → ℝ) (η : ℝ) : ℝ :=
  m * w ^ 2 / 2 * (U1 η * U1 η) - (∫ s in (η - 1)..η, viscPower P c U U1 s)
    + P.energy (U η - U (η - 1))

theorem viscTension_continuous (hf : Continuous P.force) (hU : Continuous U)
    (hU1 : Continuous U1) : Continuous (viscTension P c U U1) :=
  (hf.comp ((hU.comp (continuous_id.add continuous_const)).sub hU)).sub
    (continuous_const.mul ((hU1.comp (continuous_id.add continuous_const)).sub hU1))

theorem viscPower_continuous (hf : Continuous P.force) (hU : Continuous U)
    (hU1 : Continuous U1) : Continuous (viscPower P c U U1) :=
  (viscTension_continuous hf hU hU1).mul hU1

theorem viscFlux_continuous (hf : Continuous P.force) (hU : Continuous U) (hU1 : Continuous U1) :
    Continuous (viscFlux P m w c U U1) := by
  have hI := cellIntegral_continuous (viscPower_continuous (c := c) hf hU hU1)
  have hs : Continuous (fun x => U (x - 1)) := hU.comp (continuous_id.sub continuous_const)
  exact ((continuous_const.mul (hU1.mul hU1)).sub hI).add
    (P.energy_continuous.comp (hU.sub hs))

theorem viscFlux_hasDerivAt {u2 η : ℝ} (hf : Continuous P.force)
    (hU : ∀ x, HasDerivAt U (U1 x) x) (hc : Continuous U1) (h2 : HasDerivAt U1 u2 η) :
    HasDerivAt (viscFlux P m w c U U1)
      (U1 η * (m * w ^ 2 * u2 - (viscTension P c U U1 η - viscTension P c U U1 (η - 1)))
        + c * (U1 η - U1 (η - 1)) ^ 2) η := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  have hI := cellIntegral_hasDerivAt (viscPower_continuous (c := c) hf hUc hc) η
  have hB : HasDerivAt (fun x => U x - U (x - 1)) (U1 η - U1 (η - 1)) η :=
    (hU η).sub (HasDerivAt.comp_sub_const η 1 (hU (η - 1)))
  have hE : HasDerivAt (fun x => P.energy (U x - U (x - 1)))
      (P.force (U η - U (η - 1)) * (U1 η - U1 (η - 1))) η :=
    (P.hasDerivAt (U η - U (η - 1))).comp η hB
  have h : HasDerivAt (viscFlux P m w c U U1) _ η :=
    (((h2.mul h2).const_mul (m * w ^ 2 / 2)).sub hI).add hE
  refine h.congr_deriv ?_
  simp only [viscPower, viscTension, sub_add_cancel]
  ring

/-- **Flux inequality of the viscous lattice.**  With the chain at rest far ahead and
`ν w ≥ 0`, the flux behind the tip is at most `-k_p U(0)²/2`; the difference is the energy
dissipated in the bonds. -/
theorem SteadyViscousCrack.flux_le (h : SteadyViscousCrack P m kp w ν U U1 U2)
    (hν : 0 ≤ ν * w) (hf : Continuous P.force)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) :
    ∀ η, η ≤ 0 → viscFlux P m w (ν * w) U U1 η ≤ -(kp / 2 * (U 0 * U 0)) := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
  have hJc : Continuous (viscFlux P m w (ν * w) U U1) := viscFlux_continuous hf hUc h.cont1
  set G : ℝ → ℝ := fun η => viscFlux P m w (ν * w) U U1 η + kp / 2 * (U η * U η) with hG
  have hGc : Continuous G := hJc.add (continuous_const.mul (hUc.mul hUc))
  have hGd : ∀ η, 0 < η →
      HasDerivAt G (ν * w * (U1 η - U1 (η - 1)) ^ 2) η := by
    intro η hη
    have h1 := viscFlux_hasDerivAt (m := m) (w := w) (c := ν * w) hf h.deriv h.cont1
      (h.deriv2 η hη.ne')
    have h2 := ((h.deriv η).mul (h.deriv η)).const_mul (kp / 2)
    refine (h1.add h2).congr_deriv ?_
    linear_combination (U1 η) * h.bonded η hη
  have hGmono : MonotoneOn G (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hGc.continuousOn ?_ ?_
    · intro z hz
      rw [interior_Ici] at hz
      exact (hGd z hz).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      rw [(hGd z hz).deriv]
      exact mul_nonneg hν (sq_nonneg _)
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have hst : Tendsto (fun x => U (x + 1) - U x) atTop (𝓝 0) := by
      have := (tendsto_shift_atTop 1 hU0).sub hU0
      simpa using this
    have hfo : Tendsto (fun x => P.force (U (x + 1) - U x)) atTop (𝓝 (P.force 0)) :=
      (hf.tendsto 0).comp hst
    have hv : Tendsto (fun x => ν * w * (U1 (x + 1) - U1 x)) atTop (𝓝 0) := by
      have := ((tendsto_shift_atTop 1 hU1).sub hU1).const_mul (ν * w)
      simpa using this
    have hp : Tendsto (viscPower P (ν * w) U U1) atTop (𝓝 0) := by
      have := (hfo.sub hv).mul hU1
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
    simpa [G, viscFlux] using this
  have hG0 : G 0 ≤ 0 := by
    refine ge_of_tendsto hGlim ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact hGmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  have hJ0 : viscFlux P m w (ν * w) U U1 0 ≤ -(kp / 2 * (U 0 * U 0)) := by
    have : viscFlux P m w (ν * w) U U1 0 + kp / 2 * (U 0 * U 0) ≤ 0 := hG0
    linarith
  have hJd : ∀ η, η < 0 → HasDerivAt (viscFlux P m w (ν * w) U U1)
      (ν * w * (U1 η - U1 (η - 1)) ^ 2) η := by
    intro η hη
    have h1 := viscFlux_hasDerivAt (m := m) (w := w) (c := ν * w) hf h.deriv h.cont1
      (h.deriv2 η hη.ne)
    refine h1.congr_deriv ?_
    linear_combination (U1 η) * h.free η hη
  have hJmono : MonotoneOn (viscFlux P m w (ν * w) U U1) (Iic (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hJc.continuousOn ?_ ?_
    · intro z hz
      rw [interior_Iic] at hz
      exact (hJd z hz).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Iic] at hz
      rw [(hJd z hz).deriv]
      exact mul_nonneg hν (sq_nonneg _)
  intro η hη
  exact (hJmono (mem_Iic.mpr hη) (mem_Iic.mpr le_rfl) hη).trans hJ0

/-- **Energy inequality with a uniformly strained wake, any pair potential, bond
viscosity.**  `k_p r²/2 ≤ σ(ε) ε - W(ε) - m w² ε²/2`: the energy of the snapped bond is at
most the complementary energy of the wake minus its kinetic energy; the rest is dissipated
in the bonds. -/
theorem SteadyViscousCrack.uniform_wake_le {r ε c₀ : ℝ}
    (h : SteadyViscousCrack P m kp w ν U U1 U2) (hν : 0 ≤ ν * w) (hf : Continuous P.force)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hw0 : Tendsto (fun x => U x - (ε * x + c₀)) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - ε) atBot (𝓝 0)) :
    kp / 2 * r ^ 2 ≤ P.force ε * ε - P.energy ε - m * w ^ 2 / 2 * ε ^ 2 := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
  have hflux := h.flux_le hν hf hU0 hU1
  have hU1l : Tendsto U1 atBot (𝓝 ε) := by
    have := hw1.add_const ε
    simpa using this
  have hst : Tendsto (fun x => U (x + 1) - U x) atBot (𝓝 ε) := by
    have hs := tendsto_shift_atBot (g := fun x => U x - (ε * x + c₀)) 1 hw0
    have h2 := (hs.sub hw0).add_const ε
    rw [sub_zero, zero_add] at h2
    refine h2.congr fun x => ?_
    ring
  have hst' : Tendsto (fun x => U x - U (x - 1)) atBot (𝓝 ε) := by
    have hs := tendsto_shift_atBot (g := fun x => U (x + 1) - U x) (-1) hst
    refine hs.congr fun x => ?_
    beta_reduce
    rw [show x + -1 + 1 = x by ring, show x + -1 = x - 1 by ring]
  have hvis : Tendsto (fun x => ν * w * (U1 (x + 1) - U1 x)) atBot (𝓝 0) := by
    have := ((tendsto_shift_atBot 1 hU1l).sub hU1l).const_mul (ν * w)
    simpa using this
  have hfp : Tendsto (viscPower P (ν * w) U U1) atBot (𝓝 (P.force ε * ε)) := by
    have := (((hf.tendsto ε).comp hst).sub hvis).mul hU1l
    rw [sub_zero] at this
    exact this
  have hint := tendsto_cell_integral (viscPower_continuous hf hUc h.cont1) hfp
  have hen : Tendsto (fun η => P.energy (U η - U (η - 1))) atBot (𝓝 (P.energy ε)) :=
    (P.energy_continuous.tendsto ε).comp hst'
  have hJ : Tendsto (viscFlux P m w (ν * w) U U1) atBot
      (𝓝 (m * w ^ 2 / 2 * (ε * ε) - P.force ε * ε + P.energy ε)) :=
    (((hU1l.mul hU1l).const_mul (m * w ^ 2 / 2)).sub hint).add hen
  have key : m * w ^ 2 / 2 * (ε * ε) - P.force ε * ε + P.energy ε ≤ -(kp / 2 * (U 0 * U 0)) := by
    refine le_of_tendsto hJ ?_
    filter_upwards [eventually_le_atBot 0] with η hη
    exact hflux η hη
  rw [htip] at key
  linarith

end

section biharmonic

variable {k₀ k₁ don m kp w ν : ℝ} {U U1 U2 : ℝ → ℝ}

/-- **Speed limit of the bilinear lattice with bond viscosity.**  A steady crack with a
uniformly strained tensile wake that is at least as fast as the sound speed of the
large-stretch branch (`k₁ ≤ m w²`) satisfies `k_p r² ≤ (k₀ - m w²) d_on²`, wherever its
bonds cross `d_on` and whatever the viscosity `ν ≥ 0`. -/
theorem viscous_intersonic_speed_limit {r ε c₀ : ℝ} (hdon : 0 ≤ don)
    (h : SteadyViscousCrack (biharmonic k₀ k₁ don hdon) m kp w ν U U1 U2) (hν : 0 ≤ ν * w)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hw0 : Tendsto (fun x => U x - (ε * x + c₀)) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - ε) atBot (𝓝 0))
    (hkp : 0 < kp) (hr : r ≠ 0) (hε : 0 ≤ ε) (hfast : k₁ ≤ m * w ^ 2) :
    kp * r ^ 2 ≤ (k₀ - m * w ^ 2) * don ^ 2 := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hpos : 0 < kp * r ^ 2 := mul_pos hkp hr2
  have hb := h.uniform_wake_le hν (biharmonicForce_continuous k₀ k₁ don) hU0 hU1 htip hw0 hw1
  change kp / 2 * r ^ 2 ≤ biharmonicForce k₀ k₁ don ε * ε - biharmonicEnergy k₀ k₁ don ε
    - m * w ^ 2 / 2 * ε ^ 2 at hb
  rcases le_total ε don with hle | hge
  · have he : biharmonicEnergy k₀ k₁ don ε = k₀ / 2 * ε ^ 2 := by
      unfold biharmonicEnergy; rw [if_pos hle]
    rw [biharmonicForce_lower hle, he] at hb
    have hsq : ε ^ 2 ≤ don ^ 2 := pow_le_pow_left₀ hε hle 2
    rcases le_or_gt (m * w ^ 2) k₀ with hk | hk
    · nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hk)]
    · exfalso
      nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) (sq_nonneg ε)]
  · rw [biharmonicForce_upper hge, biharmonicEnergy_upper hge] at hb
    have hsq : don ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hdon hge 2
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hfast)]

end biharmonic

end LatticeFracture

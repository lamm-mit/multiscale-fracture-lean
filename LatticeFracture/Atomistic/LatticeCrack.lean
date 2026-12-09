/-
# The steady crack in the discrete lattice: exact energy balance

Everything in this file is about the Newtonian lattice itself; no continuum appears.

Atoms `n ∈ ℤ` of mass `m`, nearest-neighbour springs `k`, substrate springs `k_p` that
are intact on the atoms ahead of the crack tip.  A steady crack moving at `w` lattice
spacings per unit time is a motion `u_n(t) = U(n - w t)`; with `η = n - w t` the profile
satisfies the advance–delay equation

  `m w² U''(η) = k (U(η+1) - 2 U(η) + U(η-1)) - k_p U(η) · [η > 0]`

(`SteadyLatticeCrack`, and `SteadyLatticeCrack.newton` for the link to Newton's law).

* `latticeFlux`: the quantity
  `J(η) = m w² U'(η)²/2 - k ∫_{η-1}^{η} (U(s+1) - U(s)) U'(s) ds + k (U(η) - U(η-1))²/2`.
* `SteadyLatticeCrack.flux_eq`: **exact first integral of the lattice.**  If the chain is
  at rest far ahead of the tip, then `J(η) = - k_p U(0)²/2` for every `η ≤ 0`.
* `latticeFlux_wake`: for the wake `U = ε η + c + A cos(ξ η + φ)` (uniform stretch `ε` per
  bond plus one lattice wave obeying the dispersion relation `m w² ξ² = 2k(1 - cos ξ)`,
  i.e. a wave whose phase velocity is the crack speed)
  `-J = (k - m w²) ε²/2 - (k A²/2)(2(1 - cos ξ) - ξ sin ξ)`.
* `lattice_energy_balance`: **if the solution approaches such a wake behind the tip and
  the tip bond is at its snapping stretch `r`, then**

    `(k - m w²) ε²/2 = k_p r²/2 + (k A²/2) (2(1 - cos ξ) - ξ sin ξ)`.

  The left side is the macroscopic energy release per bond (`a G`), the first term on the
  right is the bond energy (`a Γ`), and the second is the energy carried away by the
  radiated lattice wave.  `radiation_coeff_pos` shows it is positive for `0 < ξ < 2π`,
  so `R(v) ≥ Γ`, with equality iff no wave is radiated (`lattice_resistance_ge`).
-/
import LatticeFracture.Continuum.Wave
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LatticeFracture

open Filter Topology Set

/-- Profile of a steady crack in the lattice (`U1 = U'`, `U2 = U''`). -/
structure SteadyLatticeCrack (k m kp w : ℝ) (U U1 U2 : ℝ → ℝ) : Prop where
  deriv : ∀ η, HasDerivAt U (U1 η) η
  deriv2 : ∀ η, η ≠ 0 → HasDerivAt U1 (U2 η) η
  cont1 : Continuous U1
  free : ∀ η, η < 0 → m * w ^ 2 * U2 η = k * (U (η + 1) - 2 * U η + U (η - 1))
  bonded : ∀ η, 0 < η →
    m * w ^ 2 * U2 η = k * (U (η + 1) - 2 * U η + U (η - 1)) - kp * U η

section

variable {k m kp w : ℝ} {U U1 U2 : ℝ → ℝ}

/-- **Link to Newton's law.**  The motion `u_n(t) = U(n - w t)` has velocity
`-w U'(n - w t)` and acceleration `w² U''(n - w t)`, and it satisfies Newton's equation of
atom `n`, with the substrate spring acting exactly while `n - w t > 0`. -/
theorem SteadyLatticeCrack.newton (h : SteadyLatticeCrack k m kp w U U1 U2) (x t : ℝ)
    (hne : x - w * t ≠ 0) :
    HasDerivAt (fun τ => U (x - w * τ)) (-w * U1 (x - w * t)) t ∧
    HasDerivAt (fun τ => -w * U1 (x - w * τ)) (w ^ 2 * U2 (x - w * t)) t ∧
    m * (w ^ 2 * U2 (x - w * t))
      = k * (U (x + 1 - w * t) - 2 * U (x - w * t) + U (x - 1 - w * t))
        - (if 0 < x - w * t then kp else 0) * U (x - w * t) := by
  refine ⟨hasDerivAt_comp_sub_mul (h.deriv _), ?_, ?_⟩
  · have h2 := (hasDerivAt_comp_sub_mul (h.deriv2 _ hne)).const_mul (-w)
    exact h2.congr_deriv (by ring)
  · have e1 : x + 1 - w * t = x - w * t + 1 := by ring
    have e2 : x - 1 - w * t = x - w * t - 1 := by ring
    rw [e1, e2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h.free _ hlt
      simp only [not_lt.mpr hlt.le, ↓reduceIte]
      linear_combination this
    · have := h.bonded _ hgt
      simp only [hgt, ↓reduceIte]
      linear_combination this

/-- Power of a bond on the atom behind it, in the moving frame. -/
def bondPower (U U1 : ℝ → ℝ) (s : ℝ) : ℝ := (U (s + 1) - U s) * U1 s

/-- The energy flux of the lattice through the moving frame (per unit of `w`). -/
noncomputable def latticeFlux (k m w : ℝ) (U U1 : ℝ → ℝ) (η : ℝ) : ℝ :=
  m * w ^ 2 / 2 * (U1 η * U1 η) - k * (∫ s in (η - 1)..η, bondPower U U1 s)
    + k / 2 * ((U η - U (η - 1)) * (U η - U (η - 1)))

theorem cellIntegral_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (η : ℝ) :
    HasDerivAt (fun x => ∫ s in (x - 1)..x, f s) (f η - f (η - 1)) η := by
  have h1 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, f s) (f η) η :=
    (hf.integral_hasStrictDerivAt 0 η).hasDerivAt
  have h2 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..(x - 1), f s) (f (η - 1)) η :=
    HasDerivAt.comp_sub_const η 1 (hf.integral_hasStrictDerivAt 0 (η - 1)).hasDerivAt
  refine (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)).symm

theorem cellIntegral_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x => ∫ s in (x - 1)..x, f s) :=
  continuous_iff_continuousAt.mpr fun x => (cellIntegral_hasDerivAt hf x).continuousAt

theorem bondPower_continuous (hU : Continuous U) (hU1 : Continuous U1) :
    Continuous (bondPower U U1) :=
  ((hU.comp (continuous_id.add continuous_const)).sub hU).mul hU1

theorem latticeFlux_continuous (hU : Continuous U) (hU1 : Continuous U1) :
    Continuous (latticeFlux k m w U U1) := by
  have hI := cellIntegral_continuous (bondPower_continuous hU hU1)
  have hs : Continuous (fun x => U (x - 1)) := hU.comp (continuous_id.sub continuous_const)
  exact ((continuous_const.mul (hU1.mul hU1)).sub (continuous_const.mul hI)).add
    (continuous_const.mul ((hU.sub hs).mul (hU.sub hs)))

/-- Derivative of the lattice flux along a profile. -/
theorem latticeFlux_hasDerivAt {u2 η : ℝ} (hU : ∀ x, HasDerivAt U (U1 x) x)
    (hc : Continuous U1) (h2 : HasDerivAt U1 u2 η) :
    HasDerivAt (latticeFlux k m w U U1)
      (U1 η * (m * w ^ 2 * u2 - k * (U (η + 1) - 2 * U η + U (η - 1)))) η := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (hU x).continuousAt
  have hI := cellIntegral_hasDerivAt (bondPower_continuous hUc hc) η
  have hB : HasDerivAt (fun x => U x - U (x - 1)) (U1 η - U1 (η - 1)) η :=
    (hU η).sub (HasDerivAt.comp_sub_const η 1 (hU (η - 1)))
  have h : HasDerivAt (latticeFlux k m w U U1) _ η :=
    (((h2.mul h2).const_mul (m * w ^ 2 / 2)).sub (hI.const_mul k)).add
      ((hB.mul hB).const_mul (k / 2))
  refine h.congr_deriv ?_
  simp only [bondPower, sub_add_cancel]
  ring

theorem tendsto_cellIntegral_atTop {f : ℝ → ℝ} (h0 : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun η => ∫ s in (η - 1)..η, f s) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h0 (ε / 2) (by linarith))
  refine eventually_atTop.mpr ⟨N + 1, fun η hη => ?_⟩
  have hb : ∀ x ∈ uIoc (η - 1) η, ‖f x‖ ≤ ε / 2 := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have := hN x (by linarith [hx.1])
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.dist_eq, sub_zero]
  have e : |η - (η - 1)| = 1 := by simp
  rw [e, mul_one, Real.norm_eq_abs] at this
  linarith

theorem tendsto_cellIntegral_atBot {f : ℝ → ℝ} (h0 : Tendsto f atBot (𝓝 0)) :
    Tendsto (fun η => ∫ s in (η - 1)..η, f s) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp h0 (ε / 2) (by linarith))
  refine eventually_atBot.mpr ⟨N, fun η hη => ?_⟩
  have hb : ∀ x ∈ uIoc (η - 1) η, ‖f x‖ ≤ ε / 2 := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have := hN x (by linarith [hx.2])
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.dist_eq, sub_zero]
  have e : |η - (η - 1)| = 1 := by simp
  rw [e, mul_one, Real.norm_eq_abs] at this
  linarith

theorem tendsto_shift_atTop {g : ℝ → ℝ} {a : ℝ} (c : ℝ) (h : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun x => g (x + c)) atTop (𝓝 a) :=
  h.comp (tendsto_atTop_add_const_right atTop c tendsto_id)

theorem tendsto_shift_atBot {g : ℝ → ℝ} {a : ℝ} (c : ℝ) (h : Tendsto g atBot (𝓝 a)) :
    Tendsto (fun x => g (x + c)) atBot (𝓝 a) :=
  h.comp (tendsto_atBot_add_const_right atBot c tendsto_id)

/-- **Exact first integral of the lattice.**  For a steady crack with the chain at rest
far ahead, the lattice flux behind the tip equals minus the energy of the tip bond. -/
theorem SteadyLatticeCrack.flux_eq (h : SteadyLatticeCrack k m kp w U U1 U2)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) :
    ∀ η, η ≤ 0 → latticeFlux k m w U U1 η = -(kp / 2 * (U 0 * U 0)) := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
  have hJc : Continuous (latticeFlux k m w U U1) := latticeFlux_continuous hUc h.cont1
  -- ahead of the tip: `J + k_p U²/2` is constant, and it tends to zero
  set G : ℝ → ℝ := fun η => latticeFlux k m w U U1 η + kp / 2 * (U η * U η) with hG
  have hGc : Continuous G := hJc.add (continuous_const.mul (hUc.mul hUc))
  have hGd : ∀ η, 0 < η → HasDerivAt G 0 η := by
    intro η hη
    have h1 := latticeFlux_hasDerivAt (k := k) (m := m) (w := w) h.deriv h.cont1
      (h.deriv2 η hη.ne')
    have h2 := ((h.deriv η).mul (h.deriv η)).const_mul (kp / 2)
    refine (h1.add h2).congr_deriv ?_
    linear_combination (U1 η) * h.bonded η hη
  have hGconst : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), G x = G y := by
    intro x hx y hy
    refine IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi ?_ ?_ hx hy
    · intro z hz; exact (hGd z hz).differentiableAt.differentiableWithinAt
    · intro z hz; exact (hGd z hz).deriv
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have hf : Tendsto (bondPower U U1) atTop (𝓝 0) := by
      have := ((tendsto_shift_atTop 1 hU0).sub hU0).mul hU1
      show Tendsto (fun x => (U (x + 1) - U x) * U1 x) atTop (𝓝 0)
      simpa using this
    have hI := tendsto_cellIntegral_atTop hf
    have hs : Tendsto (fun x => U (x - 1)) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using tendsto_shift_atTop (-1) hU0
    have hd := hU0.sub hs
    have := ((((hU1.mul hU1).const_mul (m * w ^ 2 / 2)).sub (hI.const_mul k)).add
      ((hd.mul hd).const_mul (k / 2))).add ((hU0.mul hU0).const_mul (kp / 2))
    simpa [G, latticeFlux] using this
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
  have hJ0 : latticeFlux k m w U U1 0 = -(kp / 2 * (U 0 * U 0)) := by
    have : latticeFlux k m w U U1 0 + kp / 2 * (U 0 * U 0) = 0 := hG0
    linarith
  -- behind the tip: `J` is constant
  have hJd : ∀ η, η < 0 → HasDerivAt (latticeFlux k m w U U1) 0 η := by
    intro η hη
    have h1 := latticeFlux_hasDerivAt (k := k) (m := m) (w := w) h.deriv h.cont1
      (h.deriv2 η hη.ne)
    refine h1.congr_deriv ?_
    linear_combination (U1 η) * h.free η hη
  have hJconst : ∀ x ∈ Iio (0 : ℝ), ∀ y ∈ Iio (0 : ℝ),
      latticeFlux k m w U U1 x = latticeFlux k m w U U1 y := by
    intro x hx y hy
    refine IsOpen.is_const_of_deriv_eq_zero isOpen_Iio isPreconnected_Iio ?_ ?_ hx hy
    · intro z hz; exact (hJd z hz).differentiableAt.differentiableWithinAt
    · intro z hz; exact (hJd z hz).deriv
  intro η hη
  rcases hη.eq_or_lt with rfl | hlt
  · exact hJ0
  · have ht : Tendsto (latticeFlux k m w U U1) (𝓝[<] 0) (𝓝 (latticeFlux k m w U U1 0)) :=
      hJc.continuousAt.mono_left nhdsWithin_le_nhds
    have htc : Tendsto (latticeFlux k m w U U1) (𝓝[<] 0) (𝓝 (latticeFlux k m w U U1 η)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hJconst η hlt x hx
    rw [tendsto_nhds_unique htc ht, hJ0]

end

/-! ## The wake: uniform stretch plus a radiated lattice wave -/

/-- Wake behind the tip: stretch `ε` per bond and a lattice wave of amplitude `A` and
wavenumber `ξ`. -/
noncomputable def wakeU (ε c₀ A ξ φ : ℝ) (s : ℝ) : ℝ := ε * s + c₀ + A * Real.cos (ξ * s + φ)

noncomputable def wakeU1 (ε A ξ φ : ℝ) (s : ℝ) : ℝ := ε - A * ξ * Real.sin (ξ * s + φ)

theorem wakeU_hasDerivAt (ε c₀ A ξ φ s : ℝ) :
    HasDerivAt (wakeU ε c₀ A ξ φ) (wakeU1 ε A ξ φ s) s := by
  have hθ : HasDerivAt (fun x : ℝ => ξ * x + φ) ξ s := by
    have := ((hasDerivAt_id s).const_mul ξ).add_const φ
    exact this.congr_deriv (by ring)
  have h := (((hasDerivAt_id s).const_mul ε).add_const c₀).add (hθ.cos.const_mul A)
  refine h.congr_deriv ?_
  unfold wakeU1
  ring

theorem wakeU1_continuous (ε A ξ φ : ℝ) : Continuous (wakeU1 ε A ξ φ) := by
  unfold wakeU1; fun_prop

theorem wakeU_continuous (ε c₀ A ξ φ : ℝ) : Continuous (wakeU ε c₀ A ξ φ) := by
  unfold wakeU; fun_prop

private theorem wake_algebra {ε A ξ c s C S k m w : ℝ} (hξ : ξ ≠ 0) (hθ : s ^ 2 + c ^ 2 = 1)
    (hC : S ^ 2 + C ^ 2 = 1) (hd : m * w ^ 2 * ξ ^ 2 = 2 * k * (1 - C)) :
    m * w ^ 2 / 2 * ((ε - A * ξ * s) * (ε - A * ξ * s))
      - k * (ε ^ 2 + ε * A * (2 * s * (C - 1)) / ξ + ε * A * (c - (c * C + s * S))
          - A ^ 2 * (C - 1) * (s ^ 2 - (s * C - c * S) ^ 2) / 2
          + A ^ 2 * S * (ξ / 2 - (s * c - (s * C - c * S) * (c * C + s * S)) / 2))
      + k / 2 * ((ε + A * (c - (c * C + s * S))) * (ε + A * (c - (c * C + s * S))))
    = -((k - m * w ^ 2) / 2 * ε ^ 2 - k * A ^ 2 / 2 * (2 * (1 - C) - ξ * S)) := by
  have h1 : s ^ 2 + c ^ 2 - 1 = 0 := by linarith
  have h2 : S ^ 2 + C ^ 2 - 1 = 0 := by linarith
  have h3 : m * w ^ 2 * ξ ^ 2 - 2 * k * (1 - C) = 0 := by linarith
  rw [← sub_eq_zero]
  have e : m * w ^ 2 / 2 * ((ε - A * ξ * s) * (ε - A * ξ * s))
      - k * (ε ^ 2 + ε * A * (2 * s * (C - 1)) / ξ + ε * A * (c - (c * C + s * S))
          - A ^ 2 * (C - 1) * (s ^ 2 - (s * C - c * S) ^ 2) / 2
          + A ^ 2 * S * (ξ / 2 - (s * c - (s * C - c * S) * (c * C + s * S)) / 2))
      + k / 2 * ((ε + A * (c - (c * C + s * S))) * (ε + A * (c - (c * C + s * S))))
      - -((k - m * w ^ 2) / 2 * ε ^ 2 - k * A ^ 2 / 2 * (2 * (1 - C) - ξ * S))
      = (A * s * (A * s * ξ - 2 * ε) / 2 * (m * w ^ 2 * ξ ^ 2 - 2 * k * (1 - C))
          + -(A ^ 2 * k * ξ * (C * s ^ 2 - S * c * s - c ^ 2 - s ^ 2)) / 2 * (S ^ 2 + C ^ 2 - 1)
          + -(A ^ 2 * k * ξ * (C - 1)) * (s ^ 2 + c ^ 2 - 1)) / ξ := by
    field_simp
    ring
  rw [e, h1, h2, h3]
  simp

/-- **Lattice flux of the wake.**  For a wave obeying the dispersion relation of the free
chain at phase velocity `w`, the flux is constant and equals minus (macroscopic energy
release per bond minus radiated energy per bond). -/
theorem latticeFlux_wake {k m w ε c₀ A ξ φ : ℝ} (hξ : ξ ≠ 0)
    (hd : m * w ^ 2 * ξ ^ 2 = 2 * k * (1 - Real.cos ξ)) (η : ℝ) :
    latticeFlux k m w (wakeU ε c₀ A ξ φ) (wakeU1 ε A ξ φ) η
      = -((k - m * w ^ 2) / 2 * ε ^ 2
          - k * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ)) := by
  -- a primitive of the bond power
  have hP : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => ε ^ 2 * x + ε * A * (Real.sin (ξ * x + φ + ξ) - Real.sin (ξ * x + φ)) / ξ
        + ε * A * Real.cos (ξ * x + φ)
        - A ^ 2 * (Real.cos ξ - 1) * (Real.sin (ξ * x + φ) * Real.sin (ξ * x + φ)) / 2
        + A ^ 2 * Real.sin ξ * (ξ * x / 2 - Real.sin (ξ * x + φ) * Real.cos (ξ * x + φ) / 2))
      (bondPower (wakeU ε c₀ A ξ φ) (wakeU1 ε A ξ φ) x) x := by
    intro x
    have hθ : HasDerivAt (fun x : ℝ => ξ * x + φ) ξ x := by
      have := ((hasDerivAt_id x).const_mul ξ).add_const φ
      exact this.congr_deriv (by ring)
    have hs := hθ.sin
    have hc := hθ.cos
    have hs2 := (hθ.add_const ξ).sin
    have hid : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
    have h := ((((hid.const_mul (ε ^ 2)).add
      (((hs2.sub hs).const_mul (ε * A)).div_const ξ)).add (hc.const_mul (ε * A))).sub
      (((hs.mul hs).const_mul (A ^ 2 * (Real.cos ξ - 1))).div_const 2)).add
      ((((hid.const_mul ξ).div_const 2).sub ((hs.mul hc).div_const 2)).const_mul
        (A ^ 2 * Real.sin ξ))
    refine h.congr_deriv ?_
    have e1 : ξ * (x + 1) + φ = ξ * x + φ + ξ := by ring
    simp only [bondPower, wakeU, wakeU1, e1]
    rw [Real.cos_add]
    have hsc := Real.sin_sq_add_cos_sq (ξ * x + φ)
    field_simp
    linear_combination (-(A ^ 2 * Real.sin ξ * ξ)) * hsc
  have hcont : Continuous (bondPower (wakeU ε c₀ A ξ φ) (wakeU1 ε A ξ φ)) :=
    bondPower_continuous (wakeU_continuous ε c₀ A ξ φ) (wakeU1_continuous ε A ξ φ)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := η - 1) (b := η)
    (fun x _ => hP x) (hcont.intervalIntegrable _ _)
  unfold latticeFlux
  rw [hint]
  have e2 : ξ * (η - 1) + φ + ξ = ξ * η + φ := by ring
  have e3 : ξ * (η - 1) + φ = ξ * η + φ - ξ := by ring
  simp only [wakeU, wakeU1, e3, sub_add_cancel]
  generalize ξ * η + φ = θ
  rw [Real.sin_add, Real.sin_sub, Real.cos_sub]
  have key := wake_algebra (ε := ε) (A := A) (k := k) (m := m) (w := w) hξ
    (Real.sin_sq_add_cos_sq θ) (Real.sin_sq_add_cos_sq ξ) hd
  linear_combination key

/-- The radiated-energy coefficient is positive for wavenumbers in the first Brillouin
zone: such a wave has a group velocity smaller than its phase velocity, so it falls behind
the tip and carries energy away. -/
theorem radiation_coeff_pos {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 2 * Real.pi) :
    0 < 2 * (1 - Real.cos ξ) - ξ * Real.sin ξ := by
  have hx0 : 0 < ξ / 2 := by linarith
  have hxπ : ξ / 2 < Real.pi := by linarith
  have hsin : 0 < Real.sin (ξ / 2) := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  have e : 2 * (1 - Real.cos ξ) - ξ * Real.sin ξ
      = 4 * Real.sin (ξ / 2) * (Real.sin (ξ / 2) - ξ / 2 * Real.cos (ξ / 2)) := by
    have hξ : ξ = 2 * (ξ / 2) := by ring
    have hc : Real.cos ξ = 1 - 2 * Real.sin (ξ / 2) ^ 2 := by
      conv_lhs => rw [hξ]
      rw [Real.cos_two_mul, Real.cos_sq']
      ring
    have hs : Real.sin ξ = 2 * Real.sin (ξ / 2) * Real.cos (ξ / 2) := by
      conv_lhs => rw [hξ]
      exact Real.sin_two_mul _
    rw [hc, hs]
    ring
  rw [e]
  refine mul_pos (by linarith) ?_
  rcases lt_or_ge (ξ / 2) (Real.pi / 2) with hlt | hge
  · have hcos : 0 < Real.cos (ξ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have htan := Real.lt_tan hx0 hlt
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
    linarith
  · have hcos : Real.cos (ξ / 2) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    nlinarith [mul_nonneg hx0.le (neg_nonneg.mpr hcos)]

private theorem tendsto_mul_bdd {l : Filter ℝ} {f g : ℝ → ℝ} (hf : Tendsto f l (𝓝 0)) (M : ℝ)
    (hg : ∀ x, |g x| ≤ M) : Tendsto (fun x => f x * g x) l (𝓝 0) := by
  have h := (hf.abs.mul_const M)
  simp only [abs_zero, zero_mul] at h
  refine squeeze_zero_norm (fun x => ?_) h
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)

/-- The lattice flux depends continuously on the profile: if a profile approaches another
one (with bounded stretch and velocity) far behind the tip, so do the fluxes. -/
theorem latticeFlux_sub_tendsto {k m w : ℝ} {U U1 V V1 : ℝ → ℝ} (hU : Continuous U)
    (hU1 : Continuous U1) (hV : Continuous V) (hV1 : Continuous V1) {M₀ M₁ : ℝ}
    (hM₀ : ∀ x, |V x - V (x - 1)| ≤ M₀) (hM₁ : ∀ x, |V1 x| ≤ M₁)
    (h0 : Tendsto (fun x => U x - V x) atBot (𝓝 0))
    (h1 : Tendsto (fun x => U1 x - V1 x) atBot (𝓝 0)) :
    Tendsto (fun η => latticeFlux k m w U U1 η - latticeFlux k m w V V1 η) atBot (𝓝 0) := by
  -- differences of stretches
  have hd : Tendsto (fun x => (U x - U (x - 1)) - (V x - V (x - 1))) atBot (𝓝 0) := by
    have hs : Tendsto (fun x => U (x - 1) - V (x - 1)) atBot (𝓝 0) := by
      simpa [sub_eq_add_neg] using tendsto_shift_atBot (g := fun x => U x - V x) (-1) h0
    have := h0.sub hs
    simp only [sub_zero] at this
    refine this.congr fun x => by ring
  have hD : Tendsto (fun x => (U (x + 1) - U x) - (V (x + 1) - V x)) atBot (𝓝 0) := by
    have hs := tendsto_shift_atBot (g := fun x => U x - V x) 1 h0
    have := hs.sub h0
    simp only [sub_zero] at this
    refine this.congr fun x => by ring
  have hMD : ∀ x, |V (x + 1) - V x| ≤ M₀ := by
    intro x
    have := hM₀ (x + 1)
    rwa [add_sub_cancel_right] at this
  -- kinetic term
  have hk : Tendsto (fun x => U1 x * U1 x - V1 x * V1 x) atBot (𝓝 0) := by
    have a := h1.mul h1
    have b := tendsto_mul_bdd h1 M₁ hM₁
    have := a.add (b.const_mul 2)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => by ring
  -- bond term
  have hb : Tendsto (fun x => (U x - U (x - 1)) * (U x - U (x - 1))
      - (V x - V (x - 1)) * (V x - V (x - 1))) atBot (𝓝 0) := by
    have a := hd.mul hd
    have b := tendsto_mul_bdd hd M₀ hM₀
    have := a.add (b.const_mul 2)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => by ring
  -- power term
  have hp : Tendsto (fun x => bondPower U U1 x - bondPower V V1 x) atBot (𝓝 0) := by
    have a := hD.mul h1
    have b := tendsto_mul_bdd hD M₁ hM₁
    have c := tendsto_mul_bdd h1 M₀ hMD
    have := (a.add b).add c
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => by unfold bondPower; ring
  have hI := tendsto_cellIntegral_atBot hp
  have hfU := bondPower_continuous hU hU1
  have hfV := bondPower_continuous hV hV1
  have := ((hk.const_mul (m * w ^ 2 / 2)).sub (hI.const_mul k)).add (hb.const_mul (k / 2))
  simp only [mul_zero, sub_zero, add_zero] at this
  refine this.congr fun η => ?_
  unfold latticeFlux
  rw [intervalIntegral.integral_sub (hfU.intervalIntegrable _ _) (hfV.intervalIntegrable _ _)]
  ring

theorem wake_stretch_bdd (ε c₀ A ξ φ x : ℝ) :
    |wakeU ε c₀ A ξ φ x - wakeU ε c₀ A ξ φ (x - 1)| ≤ |ε| + 2 * |A| := by
  have e : wakeU ε c₀ A ξ φ x - wakeU ε c₀ A ξ φ (x - 1)
      = ε + A * (Real.cos (ξ * x + φ) - Real.cos (ξ * (x - 1) + φ)) := by
    unfold wakeU; ring
  rw [e]
  have h1 := Real.abs_cos_le_one (ξ * x + φ)
  have h2 := Real.abs_cos_le_one (ξ * (x - 1) + φ)
  have h3 : |Real.cos (ξ * x + φ) - Real.cos (ξ * (x - 1) + φ)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith)
  calc |ε + A * (Real.cos (ξ * x + φ) - Real.cos (ξ * (x - 1) + φ))|
      ≤ |ε| + |A * (Real.cos (ξ * x + φ) - Real.cos (ξ * (x - 1) + φ))| := abs_add_le _ _
    _ = |ε| + |A| * |Real.cos (ξ * x + φ) - Real.cos (ξ * (x - 1) + φ)| := by rw [abs_mul]
    _ ≤ |ε| + |A| * 2 := by gcongr
    _ = |ε| + 2 * |A| := by ring

theorem wake_velocity_bdd (ε A ξ φ x : ℝ) : |wakeU1 ε A ξ φ x| ≤ |ε| + |A * ξ| := by
  unfold wakeU1
  have h1 := Real.abs_sin_le_one (ξ * x + φ)
  calc |ε - A * ξ * Real.sin (ξ * x + φ)|
      ≤ |ε| + |A * ξ * Real.sin (ξ * x + φ)| := abs_sub _ _
    _ = |ε| + |A * ξ| * |Real.sin (ξ * x + φ)| := by rw [abs_mul]
    _ ≤ |ε| + |A * ξ| * 1 := by gcongr
    _ = |ε| + |A * ξ| := by ring

/-- **Exact energy balance of the steady lattice crack.**  Let `U` be a steady crack
profile of the lattice with the chain at rest far ahead and the tip bond at its snapping
stretch `r`.  If behind the tip the motion approaches a uniform stretch `ε` per bond plus
a lattice wave of amplitude `A` whose phase velocity is the crack speed, then

  `(k - m w²) ε²/2 = k_p r²/2 + (k A²/2)(2(1 - cos ξ) - ξ sin ξ)`:

macroscopic energy release per bond = bond energy + radiated energy per bond. -/
theorem lattice_energy_balance {k m kp w r ε c₀ A ξ φ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : SteadyLatticeCrack k m kp w U U1 U2)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hξ : ξ ≠ 0) (hd : m * w ^ 2 * ξ ^ 2 = 2 * k * (1 - Real.cos ξ))
    (hw0 : Tendsto (fun x => U x - wakeU ε c₀ A ξ φ x) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - wakeU1 ε A ξ φ x) atBot (𝓝 0)) :
    (k - m * w ^ 2) / 2 * ε ^ 2
      = kp / 2 * r ^ 2 + k * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ) := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
  have hlim := latticeFlux_sub_tendsto (k := k) (m := m) (w := w) hUc h.cont1
    (wakeU_continuous ε c₀ A ξ φ) (wakeU1_continuous ε A ξ φ)
    (wake_stretch_bdd ε c₀ A ξ φ) (wake_velocity_bdd ε A ξ φ) hw0 hw1
  have hev : (fun _ : ℝ => -(kp / 2 * (U 0 * U 0))
        - -((k - m * w ^ 2) / 2 * ε ^ 2
          - k * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ)))
      =ᶠ[atBot] fun η => latticeFlux k m w U U1 η
        - latticeFlux k m w (wakeU ε c₀ A ξ φ) (wakeU1 ε A ξ φ) η := by
    filter_upwards [eventually_le_atBot 0] with η hη
    rw [h.flux_eq hU0 hU1 η hη, latticeFlux_wake hξ hd]
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
  rw [htip] at this
  linarith

/-- **The lattice resistance is at least the bond energy**, with equality iff no wave is
radiated: under the hypotheses of `lattice_energy_balance` with a radiated wavenumber in
the first Brillouin zone, `k_p r²/2 ≤ (k - m w²) ε²/2`. -/
theorem lattice_resistance_ge {k m kp w r ε c₀ A ξ φ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : SteadyLatticeCrack k m kp w U U1 U2) (hk : 0 < k)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 2 * Real.pi)
    (hd : m * w ^ 2 * ξ ^ 2 = 2 * k * (1 - Real.cos ξ))
    (hw0 : Tendsto (fun x => U x - wakeU ε c₀ A ξ φ x) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - wakeU1 ε A ξ φ x) atBot (𝓝 0)) :
    kp / 2 * r ^ 2 ≤ (k - m * w ^ 2) / 2 * ε ^ 2 ∧
      (kp / 2 * r ^ 2 = (k - m * w ^ 2) / 2 * ε ^ 2 ↔ A = 0) := by
  have hb := lattice_energy_balance h hU0 hU1 htip hξ0.ne' hd hw0 hw1
  have hpos := radiation_coeff_pos hξ0 hξ1
  have hrad : 0 ≤ k * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ) := by positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : k * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ) = 0 := by linarith
    have hA : A ^ 2 = 0 := by
      by_contra hne
      have : 0 < A ^ 2 := lt_of_le_of_ne (sq_nonneg A) (Ne.symm hne)
      have : 0 < k * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ) := by positivity
      linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp hA
  · intro hA
    rw [hA] at hb
    linarith

end LatticeFracture

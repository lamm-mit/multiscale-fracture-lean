/-
# Energy balance of a steady crack with a wave-free wake, for any pair potential

If the profile of a steady crack approaches a uniformly strained chain behind the tip
(`U(η) - (ε η + c₀) → 0`, `U'(η) → ε`), the exact first integral of the lattice gives

  `k_p r²/2 = σ(ε) ε - W(ε) - m w² ε²/2`

for every pair potential `W` with continuous force `σ = W'`: the energy of the snapped bond
is the complementary energy of the wake minus its kinetic energy.  No assumption is made on
the bonds between the tip and the far wake.

For the bilinear lattice this gives a speed limit that does not need the bonds to stay
below `d_on`: a steady crack with a wave-free tensile wake which is at least as fast as the
sound speed of the large-stretch branch (`k₁ ≤ m w²`) satisfies
`k_p r² ≤ (k₀ - m w²) d_on²`.  So in the softening lattice the crack speed is at most
`max(c₁, c₀ √(1 - k_p r²/(k₀ d_on²)))`.
-/
import LatticeFracture.Fracture.BiharmonicLattice

namespace LatticeFracture

open Filter Topology Set MeasureTheory

/-- The average of a function over the unit cell behind `η` tends to its limit at `-∞`. -/
theorem tendsto_cell_integral {g : ℝ → ℝ} {L : ℝ} (hg : Continuous g)
    (h : Tendsto g atBot (𝓝 L)) :
    Tendsto (fun η : ℝ => ∫ s in (η - 1)..η, g s) atBot (𝓝 L) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atBot.mp (h (δ / 2) (half_pos hδ))
  filter_upwards [eventually_le_atBot N] with η hη
  have e : (∫ s in (η - 1)..η, g s) - L = ∫ s in (η - 1)..η, (g s - L) := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := η - 1) (b := η)
    (f := fun s => g s - L) (C := δ / 2) (fun x hx => by
      rw [uIoc_of_le (by linarith)] at hx
      have := hN x (hx.2.trans hη)
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]; exact this.le)
  rw [Real.dist_eq, e, ← Real.norm_eq_abs]
  have e1 : |η - (η - 1)| = 1 := by simp
  rw [e1, mul_one] at hb
  linarith

section

variable {P : PairPotential} {m kp w : ℝ} {U U1 U2 : ℝ → ℝ}

/-- **Energy balance with a wave-free wake, any pair potential.** -/
theorem SteadyNonlinearCrack.uniform_wake_balance {r ε c₀ : ℝ}
    (h : SteadyNonlinearCrack P m kp w U U1 U2) (hf : Continuous P.force)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hw0 : Tendsto (fun x => U x - (ε * x + c₀)) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - ε) atBot (𝓝 0)) :
    kp / 2 * r ^ 2 = P.force ε * ε - P.energy ε - m * w ^ 2 / 2 * ε ^ 2 := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
  have hflux := h.flux_eq hf hU0 hU1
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
  have hfp : Tendsto (forcePower P U U1) atBot (𝓝 (P.force ε * ε)) :=
    ((hf.tendsto ε).comp hst).mul hU1l
  have hint := tendsto_cell_integral (forcePower_continuous hf hUc h.cont1) hfp
  have hen : Tendsto (fun η => P.energy (U η - U (η - 1))) atBot (𝓝 (P.energy ε)) :=
    (P.energy_continuous.tendsto ε).comp hst'
  have hJ : Tendsto (nlFlux P m w U U1) atBot
      (𝓝 (m * w ^ 2 / 2 * (ε * ε) - P.force ε * ε + P.energy ε)) :=
    (((hU1l.mul hU1l).const_mul (m * w ^ 2 / 2)).sub hint).add hen
  have hev : (fun _ : ℝ => -(kp / 2 * (U 0 * U 0))) =ᶠ[atBot] nlFlux P m w U U1 := by
    filter_upwards [eventually_le_atBot 0] with η hη
    exact (hflux η hη).symm
  have key := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hJ
  rw [htip] at key
  linear_combination (-1 : ℝ) * key

end

section biharmonic

variable {k₀ k₁ don m kp w : ℝ} {U U1 U2 : ℝ → ℝ}

/-- Bilinear lattice, wave-free wake on the large-stretch branch. -/
theorem biharmonic_uniform_wake_upper {r ε c₀ : ℝ} (hdon : 0 ≤ don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hw0 : Tendsto (fun x => U x - (ε * x + c₀)) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - ε) atBot (𝓝 0)) (hε : don ≤ ε) :
    kp / 2 * r ^ 2 = (k₁ - m * w ^ 2) / 2 * ε ^ 2 + (k₀ - k₁) / 2 * don ^ 2 := by
  have hb := h.uniform_wake_balance (biharmonicForce_continuous k₀ k₁ don) hU0 hU1 htip hw0 hw1
  change kp / 2 * r ^ 2 = biharmonicForce k₀ k₁ don ε * ε - biharmonicEnergy k₀ k₁ don ε
    - m * w ^ 2 / 2 * ε ^ 2 at hb
  rw [biharmonicForce_upper hε, biharmonicEnergy_upper hε] at hb
  rw [hb]; ring

/-- Bilinear lattice, wave-free wake on the small-stretch branch. -/
theorem biharmonic_uniform_wake_lower {r ε c₀ : ℝ} (hdon : 0 ≤ don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hw0 : Tendsto (fun x => U x - (ε * x + c₀)) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - ε) atBot (𝓝 0)) (hε : ε ≤ don) :
    kp / 2 * r ^ 2 = (k₀ - m * w ^ 2) / 2 * ε ^ 2 := by
  have hb := h.uniform_wake_balance (biharmonicForce_continuous k₀ k₁ don) hU0 hU1 htip hw0 hw1
  change kp / 2 * r ^ 2 = biharmonicForce k₀ k₁ don ε * ε - biharmonicEnergy k₀ k₁ don ε
    - m * w ^ 2 / 2 * ε ^ 2 at hb
  have he : biharmonicEnergy k₀ k₁ don ε = k₀ / 2 * ε ^ 2 := by
    unfold biharmonicEnergy; rw [if_pos hε]
  rw [biharmonicForce_lower hε, he] at hb
  rw [hb]; ring

/-- **Speed limit without any assumption on the bond stretches.**  In the bilinear lattice,
a steady crack with a wave-free tensile wake that is at least as fast as the sound speed of
the large-stretch branch (`k₁ ≤ m w²`) satisfies `k_p r² ≤ (k₀ - m w²) d_on²`, wherever its
bonds cross `d_on`. -/
theorem intersonic_speed_limit {r ε c₀ : ℝ} (hdon : 0 ≤ don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hw0 : Tendsto (fun x => U x - (ε * x + c₀)) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - ε) atBot (𝓝 0))
    (hkp : 0 < kp) (hr : r ≠ 0) (hε : 0 ≤ ε) (hfast : k₁ ≤ m * w ^ 2) :
    kp * r ^ 2 ≤ (k₀ - m * w ^ 2) * don ^ 2 := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hpos : 0 < kp * r ^ 2 := mul_pos hkp hr2
  rcases le_total ε don with hle | hge
  · have hb := biharmonic_uniform_wake_lower hdon h hU0 hU1 htip hw0 hw1 hle
    have hsq : ε ^ 2 ≤ don ^ 2 := pow_le_pow_left₀ hε hle 2
    rcases le_or_gt (m * w ^ 2) k₀ with hk | hk
    · nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hk)]
    · exfalso
      nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) (sq_nonneg ε)]
  · have hb := biharmonic_uniform_wake_upper hdon h hU0 hU1 htip hw0 hw1 hge
    have hsq : don ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hdon hge 2
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hfast)]

/-- **Speed limit of the softening lattice, in terms of the speed.**  Under the hypotheses
on the far field of `intersonic_speed_limit`, with no hypothesis on the speed: the crack
speed is at most `max(c₁, √((k₀ - k_p r²/d_on²)/m))`. -/
theorem softening_speed_le {r ε c₀ : ℝ} (hdon : 0 < don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon.le) m kp w U U1 U2)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hw0 : Tendsto (fun x => U x - (ε * x + c₀)) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - ε) atBot (𝓝 0))
    (hm : 0 < m) (hkp : 0 < kp) (hr : r ≠ 0) (hε : 0 ≤ ε) :
    w ≤ max (Real.sqrt (k₁ / m)) (Real.sqrt ((k₀ - kp * r ^ 2 / don ^ 2) / m)) := by
  rcases le_total (m * w ^ 2) k₁ with hslow | hfast
  · refine le_max_of_le_left (Real.le_sqrt_of_sq_le ?_)
    rw [le_div_iff₀ hm]; linarith
  · have hl := intersonic_speed_limit hdon.le h hU0 hU1 htip hw0 hw1 hkp hr hε hfast
    refine le_max_of_le_right (Real.le_sqrt_of_sq_le ?_)
    rw [le_div_iff₀ hm]
    have : kp * r ^ 2 / don ^ 2 ≤ k₀ - m * w ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; exact hl
    linarith

/-- Where all bonds in the cell behind `η` are on the small-stretch branch, the flux of the
biharmonic lattice is the flux of the harmonic lattice with `k₀`. -/
theorem nlFlux_lower (hdon : 0 ≤ don) (hU : ∀ x, HasDerivAt U (U1 x) x) (hc : Continuous U1)
    {η : ℝ} (hlow : ∀ s, η - 1 ≤ s → s ≤ η → U (s + 1) - U s ≤ don) :
    nlFlux (biharmonic k₀ k₁ don hdon) m w U U1 η = latticeFlux k₀ m w U U1 η := by
  have e1 : (∫ s in (η - 1)..η, forcePower (biharmonic k₀ k₁ don hdon) U U1 s)
      = ∫ s in (η - 1)..η, k₀ * bondPower U U1 s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    show biharmonicForce k₀ k₁ don (U (s + 1) - U s) * U1 s = _
    rw [biharmonicForce_lower (hlow s hs.1 hs.2)]
    unfold bondPower; ring
  have e3 : biharmonicEnergy k₀ k₁ don (U η - U (η - 1)) = k₀ / 2 * (U η - U (η - 1)) ^ 2 := by
    have := hlow (η - 1) le_rfl (by linarith)
    rw [sub_add_cancel] at this
    unfold biharmonicEnergy; rw [if_pos this]
  unfold nlFlux latticeFlux
  show m * w ^ 2 / 2 * (U1 η * U1 η)
      - (∫ s in (η - 1)..η, forcePower (biharmonic k₀ k₁ don hdon) U U1 s)
      + biharmonicEnergy k₀ k₁ don (U η - U (η - 1)) = _
  rw [e1, intervalIntegral.integral_const_mul, e3]
  ring

/-- **Energy balance when the wake lies on the small-stretch branch**, whatever the bonds
near the tip do: `(k₀ - m w²) ε²/2 = k_p r²/2 + (k₀ A²/2)(2(1 - cos ξ) - ξ sin ξ)`. -/
theorem biharmonic_lower_wake_balance {r ε c₀ A ξ φ : ℝ} (hdon : 0 ≤ don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hξ : ξ ≠ 0) (hd : m * w ^ 2 * ξ ^ 2 = 2 * k₀ * (1 - Real.cos ξ))
    (hw0 : Tendsto (fun x => U x - wakeU ε c₀ A ξ φ x) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - wakeU1 ε A ξ φ x) atBot (𝓝 0))
    (hlow : ε + 2 * |A| < don) :
    (k₀ - m * w ^ 2) / 2 * ε ^ 2
      = kp / 2 * r ^ 2 + k₀ * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ) := by
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
  have hflux := h.flux_eq (biharmonicForce_continuous k₀ k₁ don) hU0 hU1
  have hD : Tendsto (fun x => (U (x + 1) - wakeU ε c₀ A ξ φ (x + 1))
      - (U x - wakeU ε c₀ A ξ φ x)) atBot (𝓝 0) := by
    have hs := tendsto_shift_atBot (g := fun x => U x - wakeU ε c₀ A ξ φ x) 1 hw0
    have := hs.sub hw0
    simpa using this
  have hμ : (0 : ℝ) < don - (ε + 2 * |A|) := by linarith
  obtain ⟨N, hN⟩ := eventually_atBot.mp ((tendsto_order.1 hD).2 _ hμ)
  have hst : ∀ x, x ≤ N → U (x + 1) - U x ≤ don := by
    intro x hx
    have h1 := hN x hx
    have h2 : wakeU ε c₀ A ξ φ (x + 1) - wakeU ε c₀ A ξ φ x ≤ ε + 2 * |A| := by
      have hb := wake_stretch_bdd ε c₀ A ξ φ (x + 1)
      rw [add_sub_cancel_right] at hb
      have e : wakeU ε c₀ A ξ φ (x + 1) - wakeU ε c₀ A ξ φ x
          = ε + A * (Real.cos (ξ * (x + 1) + φ) - Real.cos (ξ * x + φ)) := by
        unfold wakeU; ring
      rw [e]
      have c1 := Real.abs_cos_le_one (ξ * (x + 1) + φ)
      have c2 := Real.abs_cos_le_one (ξ * x + φ)
      have h3 : |Real.cos (ξ * (x + 1) + φ) - Real.cos (ξ * x + φ)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      have h4 : A * (Real.cos (ξ * (x + 1) + φ) - Real.cos (ξ * x + φ)) ≤ |A| * 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h3 (abs_nonneg A)
      linarith
    linarith
  have hlim := latticeFlux_sub_tendsto (k := k₀) (m := m) (w := w) hUc h.cont1
    (wakeU_continuous ε c₀ A ξ φ) (wakeU1_continuous ε A ξ φ)
    (wake_stretch_bdd ε c₀ A ξ φ) (wake_velocity_bdd ε A ξ φ) hw0 hw1
  have hev : (fun _ : ℝ => -(kp / 2 * (U 0 * U 0))
        - -((k₀ - m * w ^ 2) / 2 * ε ^ 2
          - k₀ * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ)))
      =ᶠ[atBot] fun η => latticeFlux k₀ m w U U1 η
        - latticeFlux k₀ m w (wakeU ε c₀ A ξ φ) (wakeU1 ε A ξ φ) η := by
    filter_upwards [eventually_le_atBot 0, eventually_le_atBot N] with η hη hηN
    have e := nlFlux_lower (k₀ := k₀) (k₁ := k₁) (m := m) (w := w) hdon h.deriv h.cont1
      (η := η) fun s _ hs => hst s (by linarith)
    rw [hflux η hη] at e
    rw [latticeFlux_wake hξ hd, ← e]
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
  rw [htip] at this
  linarith

/-- **Speed limit when only the wake stays below `d_on`.**  A steady crack of the bilinear
lattice whose wake (tensile mean strain, one wave) lies on the small-stretch branch satisfies
`k_p r² ≤ (k₀ - m w²) d_on²`, whatever the bonds near the tip do. -/
theorem lower_wake_speed_limit {r ε c₀ A ξ φ : ℝ} (hdon : 0 ≤ don)
    (h : SteadyNonlinearCrack (biharmonic k₀ k₁ don hdon) m kp w U U1 U2) (hk₀ : 0 < k₀)
    (hU0 : Tendsto U atTop (𝓝 0)) (hU1 : Tendsto U1 atTop (𝓝 0)) (htip : U 0 = -r)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 2 * Real.pi)
    (hd : m * w ^ 2 * ξ ^ 2 = 2 * k₀ * (1 - Real.cos ξ))
    (hw0 : Tendsto (fun x => U x - wakeU ε c₀ A ξ φ x) atBot (𝓝 0))
    (hw1 : Tendsto (fun x => U1 x - wakeU1 ε A ξ φ x) atBot (𝓝 0))
    (hlow : ε + 2 * |A| < don) (hkp : 0 < kp) (hr : r ≠ 0) (hε : 0 ≤ ε) :
    kp * r ^ 2 ≤ (k₀ - m * w ^ 2) * don ^ 2 := by
  have hb := biharmonic_lower_wake_balance hdon h hU0 hU1 htip hξ0.ne' hd hw0 hw1 hlow
  have hpos := radiation_coeff_pos hξ0 hξ1
  have hrad : 0 ≤ k₀ * A ^ 2 / 2 * (2 * (1 - Real.cos ξ) - ξ * Real.sin ξ) := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have hkr : 0 < kp * r ^ 2 := mul_pos hkp hr2
  have hεd : ε ≤ don := by linarith [abs_nonneg A]
  have hsq : ε ^ 2 ≤ don ^ 2 := pow_le_pow_left₀ hε hεd 2
  rcases le_or_gt (m * w ^ 2) k₀ with hk | hk
  · nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hk)]
  · exfalso
    nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) (sq_nonneg ε)]

end biharmonic

end LatticeFracture

/-
# Monotone strain behind the switch bond of the affine problem

The comparison principle `window_monotone` applied to a solution `AffSol` of the problem with
crossing bond `ηs ≤ -2` (so that the bonds up to `ηs + 1` do not feel the glue): if the strain
at the crossing bond is at most `d` and the strain is non-increasing towards the tip on the
stiff spacing `[ηs + 1, ηs + 2]`, then it is non-increasing on all of `η < ηs + 1`.
-/
import LatticeFracture.Fracture.WindowMonotone
import LatticeFracture.Fracture.EnergyForced

namespace LatticeFracture

open Set Filter Topology MeasureTheory

/-- The bond force of the affine problem. -/
noncomputable def affBond (k k₁ ηs d : ℝ) (U : ℝ → ℝ) (s : ℝ) : ℝ :=
  k₁ * (U (s + 1) - U s) + (k - k₁) * d
    + (if s ∈ Ici ηs then (k - k₁) * ((U (s + 1) - U s) - d) else 0)

theorem rhsA_eq_affBond (k k₁ kp ηs d : ℝ) (U : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    rhsA k k₁ kp ηs d U t = affBond k k₁ ηs d U t - affBond k k₁ ηs d U (t - 1) := by
  unfold rhsA rhsS kapS affBond
  rw [if_neg (not_lt.mpr ht), sub_add_cancel]
  simp only [mem_Ici]
  by_cases h1 : ηs ≤ t <;> by_cases h2 : ηs ≤ t - 1 <;> simp [h1, h2] <;> ring

section

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

theorem AffSol.affBond_integrable (h : AffSol k k₁ kp b ηs d ε E U U1) (u v : ℝ) :
    IntervalIntegrable (affBond k k₁ ηs d U) volume u v := by
  have hc := h.cont
  have hc1 : Continuous fun s : ℝ => U (s + 1) := hc.comp (continuous_id.add continuous_const)
  have h1 : Continuous fun s : ℝ => k₁ * (U (s + 1) - U s) + (k - k₁) * d :=
    (continuous_const.mul (hc1.sub hc)).add continuous_const
  have h2 : Continuous fun s : ℝ => (k - k₁) * ((U (s + 1) - U s) - d) :=
    continuous_const.mul ((hc1.sub hc).sub continuous_const)
  exact (h1.intervalIntegrable u v).add (intervalIntegrable_ite h2 measurableSet_Ici u v)

/-- **The strain slope is the tent average of the bond forces** (no glue for `η ≤ -1`). -/
theorem AffSol.slope_integral (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) {η : ℝ}
    (hη : η ≤ -1) :
    b * (U1 η - U1 (η + 1))
      = ∫ s in (η - 1)..η, (affBond k k₁ ηs d U s - affBond k k₁ ηs d U (s + 1)) := by
  have hint : IntervalIntegrable (fun t => rhsA k k₁ kp ηs d U t / b) volume η (η + 1) := by
    have hsh : IntervalIntegrable (fun x => affBond k k₁ ηs d U (x - 1)) volume η (η + 1) := by
      simpa using (h.affBond_integrable (η - 1) η).comp_sub_right 1
    have hi := ((h.affBond_integrable η (η + 1)).sub hsh).div_const b
    refine hi.congr ?_
    rw [Set.uIoc_of_le (by linarith)]
    intro t ht
    show (affBond k k₁ ηs d U t - affBond k k₁ ηs d U (t - 1)) / b = rhsA k k₁ kp ηs d U t / b
    rw [rhsA_eq_affBond k k₁ kp ηs d U (by linarith [ht.2])]
  have key := integral_eq_of_hasDerivAt_off_countable U1 (fun t => rhsA k k₁ kp ηs d U t / b)
    (a := η) (b := η + 1) h.count h.cont1.continuousOn
    (fun t ht => h.deriv2 t ht.2) hint
  have e1 : ∫ t in η..(η + 1), rhsA k k₁ kp ηs d U t / b
      = (∫ t in η..(η + 1), (affBond k k₁ ηs d U t - affBond k k₁ ηs d U (t - 1))) / b := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    show rhsA k k₁ kp ηs d U t / b = (affBond k k₁ ηs d U t - affBond k k₁ ηs d U (t - 1)) / b
    rw [rhsA_eq_affBond k k₁ kp ηs d U (by linarith [ht.2])]
  have e2 : ∫ s in (η - 1)..η, (affBond k k₁ ηs d U s - affBond k k₁ ηs d U (s + 1))
      = ∫ t in η..(η + 1), (affBond k k₁ ηs d U (t - 1) - affBond k k₁ ηs d U t) := by
    have := intervalIntegral.integral_comp_sub_right (a := η) (b := η + 1)
      (fun s => affBond k k₁ ηs d U s - affBond k k₁ ηs d U (s + 1)) 1
    simp only [sub_add_cancel, add_sub_cancel_right] at this
    exact this.symm
  have e3 : ∫ t in η..(η + 1), (affBond k k₁ ηs d U (t - 1) - affBond k k₁ ηs d U t)
      = -∫ t in η..(η + 1), (affBond k k₁ ηs d U t - affBond k k₁ ηs d U (t - 1)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [e2, e3]
  rw [e1] at key
  have : (∫ t in η..(η + 1), (affBond k k₁ ηs d U t - affBond k k₁ ηs d U (t - 1)))
      = b * (U1 (η + 1) - U1 η) := by
    rw [← key]; field_simp
  rw [this]; ring

/-- **Monotone strain behind the switch bond.** -/
theorem AffSol.strain_monotone (h : AffSol k k₁ kp b ηs d ε E U U1) (hk₁ : 0 ≤ k₁)
    (hkk : k₁ ≤ k) (hb : 3 / 4 * k + 1 / 4 * k₁ < b) (hηs : ηs ≤ -2)
    (hφ : U (ηs + 1) - U ηs ≤ d)
    (hpw : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0) :
    ∀ η, η < ηs + 1 → U1 (η + 1) - U1 η ≤ 0 := by
  have hb0 : 0 < b := lt_of_le_of_lt (by nlinarith) hb
  -- a lower bound of the slope
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ η, η ≤ ηs + 2 → |U1 η| ≤ B := by
    have hev : ∀ᶠ η in atBot, |U1 η - ε| < 1 := by
      have := h.bot1 (Metric.ball_mem_nhds ε one_pos)
      filter_upwards [this] with η hη
      simpa [Real.dist_eq] using hη
    obtain ⟨N, hN⟩ := eventually_atBot.mp hev
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := min N (ηs + 2)) (b := ηs + 2)).exists_bound_of_continuousOn
      h.cont1.continuousOn
    refine ⟨max (|ε| + 1) C, fun η hη => ?_⟩
    by_cases hc : η ≤ N
    · have := hN η hc
      have h2 : |U1 η| ≤ |U1 η - ε| + |ε| := by
        have := abs_add_le (U1 η - ε) ε
        simpa using this
      exact le_trans (by linarith) (le_max_left _ _)
    · have hm : η ∈ Icc (min N (ηs + 2)) (ηs + 2) :=
        ⟨le_trans (min_le_left _ _) (le_of_lt (not_le.mp hc)), hη⟩
      have := hC η hm
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_right _ _)
  have res := window_monotone (e := fun z => U (z + 1) - U z)
    (p := fun z => U1 z - U1 (z + 1)) (f := affBond k k₁ ηs d U) (a := ηs) (b := b) (k := k)
    (k₁ := k₁) (q := (k - k₁) * d) (q₂ := 0) (B := 2 * B) hk₁ hkk hb
    (fun u v => (h.affBond_integrable u v).sub
      (by simpa using (h.affBond_integrable (u + 1) (v + 1)).comp_add_right 1))
    (fun x => by
      have := h.strain_deriv x
      simpa using this)
    (fun η hη => h.slope_integral hb0.ne' (by linarith))
    (fun s hs => by
      unfold affBond
      rw [if_neg (by simp only [mem_Ici, not_le]; exact hs)]; ring)
    (fun s hs _ => by
      unfold affBond
      rw [if_pos (by simp only [mem_Ici]; exact hs)]; ring)
    (by nlinarith [sub_nonneg.mpr hkk])
    (fun s hs1 hs2 => by linarith [hpw s hs1 hs2])
    (fun η hη => by
      have h1 := abs_le.mp (hB η (by linarith))
      have h2 := abs_le.mp (hB (η + 1) (by linarith))
      linarith [h1.1, h2.2])
  intro η hη
  linarith [res η hη]

/-- The strain is ordered behind the stiff spacing: `e(y) ≤ e(x)` for `x ≤ y ≤ ηs + 1`. -/
theorem AffSol.strain_antitone (h : AffSol k k₁ kp b ηs d ε E U U1) (hk₁ : 0 ≤ k₁)
    (hkk : k₁ ≤ k) (hb : 3 / 4 * k + 1 / 4 * k₁ < b) (hηs : ηs ≤ -2)
    (hφ : U (ηs + 1) - U ηs ≤ d)
    (hpw : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0) {x y : ℝ} (hxy : x ≤ y)
    (hy : y ≤ ηs + 1) : U (y + 1) - U y ≤ U (x + 1) - U x := by
  have hm := h.strain_monotone hk₁ hkk hb hηs hφ hpw
  have hp1 : ∀ t, t ≤ ηs + 1 → 0 ≤ U1 t - U1 (t + 1) := by
    intro t ht
    rcases lt_or_eq_of_le ht with h1 | h1
    · linarith [hm t h1]
    · linarith [hpw t (by linarith) (by linarith)]
  have := drop_ge_len (e := fun z => U (z + 1) - U z) (p := fun z => U1 z - U1 (z + 1))
    (fun z => by
      have := h.strain_deriv z
      simpa using this) (μ := 0) hxy (fun t _ ht => hp1 t (by linarith))
  simp only [zero_mul] at this
  linarith

/-- **Pattern behind a root.**  If the crossing strain is exactly `d` and the strain does not
increase towards the tip on `[ηs + 1, ηs + 2]`, then every bond behind the crossing bond is
stretched to at least `d` and the bonds of the first stiff spacing to at most `d`. -/
theorem AffSol.pattern_of_root (h : AffSol k k₁ kp b ηs d ε E U U1) (hk₁ : 0 ≤ k₁)
    (hkk : k₁ ≤ k) (hb : 3 / 4 * k + 1 / 4 * k₁ < b) (hηs : ηs ≤ -2)
    (hφ : U (ηs + 1) - U ηs = d)
    (hpw : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0) :
    (∀ η, η ≤ ηs → d ≤ U (η + 1) - U η) ∧
      ∀ η, ηs ≤ η → η ≤ ηs + 1 → U (η + 1) - U η ≤ d := by
  have ha := fun x y hxy hy =>
    h.strain_antitone hk₁ hkk hb hηs hφ.le hpw (x := x) (y := y) hxy hy
  refine ⟨fun η hη => ?_, fun η h1 h2 => ?_⟩
  · have := ha η ηs hη (by linarith)
    linarith
  · have := ha ηs η h1 h2
    linarith

/-- **The switch bond is above `d` when the bond one spacing ahead is.**  If the strain of
the bond at `ηs + 1` exceeds `d` and the strain does not increase towards the tip on
`[ηs + 1, ηs + 2]`, then the crossing strain exceeds `d`. -/
theorem AffSol.crossing_above (h : AffSol k k₁ kp b ηs d ε E U U1) (hk₁ : 0 ≤ k₁)
    (hkk : k₁ ≤ k) (hb : 3 / 4 * k + 1 / 4 * k₁ < b) (hηs : ηs ≤ -2)
    (hahead : d < U (ηs + 1 + 1) - U (ηs + 1))
    (hpw : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0) :
    d < U (ηs + 1) - U ηs := by
  by_contra hcon
  have hφ : U (ηs + 1) - U ηs ≤ d := not_lt.mp hcon
  have := h.strain_antitone hk₁ hkk hb hηs hφ hpw (x := ηs) (y := ηs + 1) (by linarith) le_rfl
  linarith

end

end LatticeFracture

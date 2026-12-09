/-
# The bonded zone of the bilinear chain when the tip strain exceeds the onset strain

For a crack slower than both wave speeds whose tip strain lies on the upper branch, the
strain in the bonded part decays through the onset strain `εₒₙ` at some distance `ℓ`
ahead of the tip.  The steady profile is explicit: hyperbolic functions with the decay
rate `μ₁` of the upper branch for `0 ≤ ξ ≤ ℓ`, an exponential with the decay rate `μ₀` of
the lower branch for `ξ ≥ ℓ`, with a kink of the strain gradient at `ξ = ℓ`.

* `kink_steady`: this profile satisfies all hypotheses of `cohesive_energy_criterion`,
  hence `G = κ U(0)²/2` (`kink_energy`).
* `exists_kink_snapping`: for every snapping stretch `r ≥ εₒₙ/μ₀` there is an `ℓ ≥ 0` for
  which the tip bond is exactly at its snapping stretch, the tip strain is on the upper
  branch and `G = κ r²/2 = Γ`.

Together with `biharmonic_snapping_energy_lower` (`r ≤ εₒₙ/μ₀`) this covers every crack
slower than both wave speeds of the bilinear chain: `R(v) = Γ`.
-/
import LatticeFracture.Fracture.CohesiveBiharmonic

namespace LatticeFracture

open Filter Topology Set

/-- Generic gluing of right derivatives of a function given by `f₁` up to `ℓ` and by `f₂`
from `ℓ` on. -/
private theorem hasDerivWithinAt_glue {f f₁ f₂ : ℝ → ℝ} {ℓ ξ d₁ d₂ : ℝ}
    (h₁ : ∀ x, x ≤ ℓ → f x = f₁ x) (h₂ : ∀ x, ℓ ≤ x → f x = f₂ x)
    (hd₁ : HasDerivAt f₁ d₁ ξ) (hd₂ : HasDerivAt f₂ d₂ ξ) :
    HasDerivWithinAt f (if ξ < ℓ then d₁ else d₂) (Ici ξ) ξ := by
  split_ifs with h
  · refine (hd₁.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Iio_mem_nhds h] with x hx
    exact h₁ x (le_of_lt hx)
  · have hξ : ℓ ≤ ξ := not_lt.mp h
    exact hd₂.hasDerivWithinAt.congr (fun x hx => h₂ x (hξ.trans hx)) (h₂ ξ hξ)

section Kink

variable (εon μ₀ μ₁ ℓ : ℝ)

/-- Displacement between the tip and the kink (upper branch). -/
noncomputable def kinkInnerU (x : ℝ) : ℝ :=
  -(εon / μ₀ * Real.cosh (μ₁ * (ℓ - x)) + εon / μ₁ * Real.sinh (μ₁ * (ℓ - x)))

noncomputable def kinkInnerE (x : ℝ) : ℝ :=
  εon * (μ₁ / μ₀ * Real.sinh (μ₁ * (ℓ - x)) + Real.cosh (μ₁ * (ℓ - x)))

noncomputable def kinkInnerE' (x : ℝ) : ℝ :=
  -(εon * (μ₁ ^ 2 / μ₀ * Real.cosh (μ₁ * (ℓ - x)) + μ₁ * Real.sinh (μ₁ * (ℓ - x))))

/-- Displacement ahead of the kink (lower branch). -/
noncomputable def kinkOuterU (x : ℝ) : ℝ := -(εon / μ₀ * Real.exp (-(μ₀ * (x - ℓ))))

noncomputable def kinkOuterE (x : ℝ) : ℝ := εon * Real.exp (-(μ₀ * (x - ℓ)))

noncomputable def kinkOuterE' (x : ℝ) : ℝ := -(εon * μ₀ * Real.exp (-(μ₀ * (x - ℓ))))

/-- Displacement profile of the bonded part with a kink at distance `ℓ` from the tip. -/
noncomputable def kinkProfile (ξ : ℝ) : ℝ :=
  if ξ ≤ ℓ then kinkInnerU εon μ₀ μ₁ ℓ ξ else kinkOuterU εon μ₀ ℓ ξ

/-- Its strain. -/
noncomputable def kinkStrain (ξ : ℝ) : ℝ :=
  if ξ ≤ ℓ then kinkInnerE εon μ₀ μ₁ ℓ ξ else kinkOuterE εon μ₀ ℓ ξ

/-- Its strain gradient (right derivative). -/
noncomputable def kinkStrain' (ξ : ℝ) : ℝ :=
  if ξ < ℓ then kinkInnerE' εon μ₀ μ₁ ℓ ξ else kinkOuterE' εon μ₀ ℓ ξ

variable {εon μ₀ μ₁ ℓ}

private theorem hasDerivAt_innerArg (μ ℓ ξ : ℝ) :
    HasDerivAt (fun x : ℝ => μ * (ℓ - x)) (-μ) ξ := by
  have h := ((hasDerivAt_id ξ).const_sub ℓ).const_mul μ
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_outerExp (μ ℓ ξ : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(μ * (x - ℓ)))) (-μ * Real.exp (-(μ * (ξ - ℓ)))) ξ := by
  have h1 : HasDerivAt (fun x : ℝ => -(μ * (x - ℓ))) (-μ) ξ := by
    have h := (((hasDerivAt_id ξ).sub_const ℓ).const_mul μ).neg
    exact h.congr_deriv (by ring)
  exact h1.exp.congr_deriv (by ring)

theorem kinkInnerU_hasDerivAt (hμ₁ : μ₁ ≠ 0) (εon μ₀ ℓ ξ : ℝ) :
    HasDerivAt (kinkInnerU εon μ₀ μ₁ ℓ) (kinkInnerE εon μ₀ μ₁ ℓ ξ) ξ := by
  have hc := ((hasDerivAt_innerArg μ₁ ℓ ξ).cosh).const_mul (εon / μ₀)
  have hs := ((hasDerivAt_innerArg μ₁ ℓ ξ).sinh).const_mul (εon / μ₁)
  refine (hc.add hs).neg.congr_deriv ?_
  unfold kinkInnerE
  field_ring

theorem kinkInnerE_hasDerivAt (εon μ₀ μ₁ ℓ ξ : ℝ) :
    HasDerivAt (kinkInnerE εon μ₀ μ₁ ℓ) (kinkInnerE' εon μ₀ μ₁ ℓ ξ) ξ := by
  have hs := ((hasDerivAt_innerArg μ₁ ℓ ξ).sinh).const_mul (μ₁ / μ₀)
  have hc := (hasDerivAt_innerArg μ₁ ℓ ξ).cosh
  refine ((hs.add hc).const_mul εon).congr_deriv ?_
  unfold kinkInnerE'
  ring

theorem kinkOuterU_hasDerivAt (hμ₀ : μ₀ ≠ 0) (εon ℓ ξ : ℝ) :
    HasDerivAt (kinkOuterU εon μ₀ ℓ) (kinkOuterE εon μ₀ ℓ ξ) ξ := by
  refine (((hasDerivAt_outerExp μ₀ ℓ ξ).const_mul (εon / μ₀)).neg).congr_deriv ?_
  unfold kinkOuterE
  field_ring

theorem kinkOuterE_hasDerivAt (εon μ₀ ℓ ξ : ℝ) :
    HasDerivAt (kinkOuterE εon μ₀ ℓ) (kinkOuterE' εon μ₀ ℓ ξ) ξ := by
  refine ((hasDerivAt_outerExp μ₀ ℓ ξ).const_mul εon).congr_deriv ?_
  unfold kinkOuterE'
  ring

theorem kinkInnerU_at (εon μ₀ μ₁ ℓ : ℝ) :
    kinkInnerU εon μ₀ μ₁ ℓ ℓ = kinkOuterU εon μ₀ ℓ ℓ := by
  simp [kinkInnerU, kinkOuterU]

theorem kinkInnerE_at (εon μ₀ μ₁ ℓ : ℝ) :
    kinkInnerE εon μ₀ μ₁ ℓ ℓ = kinkOuterE εon μ₀ ℓ ℓ := by
  simp [kinkInnerE, kinkOuterE]

theorem kinkProfile_of_le {x : ℝ} (h : x ≤ ℓ) :
    kinkProfile εon μ₀ μ₁ ℓ x = kinkInnerU εon μ₀ μ₁ ℓ x := by
  simp only [kinkProfile, h, ↓reduceIte]

theorem kinkProfile_of_ge {x : ℝ} (h : ℓ ≤ x) :
    kinkProfile εon μ₀ μ₁ ℓ x = kinkOuterU εon μ₀ ℓ x := by
  rcases h.eq_or_lt with h' | h'
  · subst h'
    simp only [kinkProfile, le_refl, ↓reduceIte]
    exact kinkInnerU_at εon μ₀ μ₁ ℓ
  · simp only [kinkProfile, not_le.mpr h', ↓reduceIte]

theorem kinkStrain_of_le {x : ℝ} (h : x ≤ ℓ) :
    kinkStrain εon μ₀ μ₁ ℓ x = kinkInnerE εon μ₀ μ₁ ℓ x := by
  simp only [kinkStrain, h, ↓reduceIte]

theorem kinkStrain_of_ge {x : ℝ} (h : ℓ ≤ x) :
    kinkStrain εon μ₀ μ₁ ℓ x = kinkOuterE εon μ₀ ℓ x := by
  rcases h.eq_or_lt with h' | h'
  · subst h'
    simp only [kinkStrain, le_refl, ↓reduceIte]
    exact kinkInnerE_at εon μ₀ μ₁ ℓ
  · simp only [kinkStrain, not_le.mpr h', ↓reduceIte]

/-- The strain is at least `εₒₙ` between the tip and the kink. -/
theorem le_kinkInnerE (hon : 0 ≤ εon) (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) {x : ℝ} (h : x ≤ ℓ) :
    εon ≤ kinkInnerE εon μ₀ μ₁ ℓ x := by
  unfold kinkInnerE
  have hs : 0 ≤ Real.sinh (μ₁ * (ℓ - x)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hμ₁.le (sub_nonneg.mpr h))
  have hc := Real.one_le_cosh (μ₁ * (ℓ - x))
  have h1 : 0 ≤ μ₁ / μ₀ * Real.sinh (μ₁ * (ℓ - x)) := mul_nonneg (div_pos hμ₁ hμ₀).le hs
  exact le_mul_of_one_le_right hon (by linarith)

/-- The strain is at most `εₒₙ` ahead of the kink. -/
theorem kinkOuterE_le (hon : 0 ≤ εon) (hμ₀ : 0 < μ₀) {x : ℝ} (h : ℓ ≤ x) :
    kinkOuterE εon μ₀ ℓ x ≤ εon := by
  unfold kinkOuterE
  have h1 : Real.exp (-(μ₀ * (x - ℓ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hμ₀.le (sub_nonneg.mpr h)])
  exact mul_le_of_le_one_right hon h1

theorem kinkProfile_continuous (εon μ₀ μ₁ ℓ : ℝ) : Continuous (kinkProfile εon μ₀ μ₁ ℓ) := by
  show Continuous (fun ξ => if ξ ≤ ℓ then kinkInnerU εon μ₀ μ₁ ℓ ξ else kinkOuterU εon μ₀ ℓ ξ)
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
  · unfold kinkInnerU; fun_prop
  · unfold kinkOuterU; fun_prop
  · intro x hx
    rw [hx]; exact kinkInnerU_at εon μ₀ μ₁ ℓ

theorem kinkStrain_continuous (εon μ₀ μ₁ ℓ : ℝ) : Continuous (kinkStrain εon μ₀ μ₁ ℓ) := by
  show Continuous (fun ξ => if ξ ≤ ℓ then kinkInnerE εon μ₀ μ₁ ℓ ξ else kinkOuterE εon μ₀ ℓ ξ)
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
  · unfold kinkInnerE; fun_prop
  · unfold kinkOuterE; fun_prop
  · intro x hx
    rw [hx]; exact kinkInnerE_at εon μ₀ μ₁ ℓ

private theorem tendsto_outerExp (hμ₀ : 0 < μ₀) (C ℓ : ℝ) :
    Tendsto (fun x : ℝ => C * Real.exp (-(μ₀ * (x - ℓ)))) atTop (𝓝 0) := by
  have h := (tendsto_expDecay hμ₀).const_mul (C * Real.exp (μ₀ * ℓ))
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem kinkProfile_tendsto (hμ₀ : 0 < μ₀) (εon μ₁ ℓ : ℝ) :
    Tendsto (kinkProfile εon μ₀ μ₁ ℓ) atTop (𝓝 0) := by
  have h := tendsto_outerExp hμ₀ (-(εon / μ₀)) ℓ
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop ℓ] with x hx
  rw [kinkProfile_of_ge hx]
  unfold kinkOuterU
  ring

theorem kinkStrain_tendsto (hμ₀ : 0 < μ₀) (εon μ₁ ℓ : ℝ) :
    Tendsto (kinkStrain εon μ₀ μ₁ ℓ) atTop (𝓝 0) := by
  have h := tendsto_outerExp hμ₀ εon ℓ
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop ℓ] with x hx
  rw [kinkStrain_of_ge hx]
  rfl

end Kink

variable {E₀ E₁ εon ρ κ r v ℓ : ℝ}

/-- **Energy release rate of the kinked cohesive zone.**  For a crack slower than both
wave speeds, the kinked profile is a steady solution of the bonded part of the bilinear
chain, and the energy release rate at its tip strain is the energy of the tip bond. -/
theorem kink_energy (hκ : 0 < κ) (h₀ : ρ * v ^ 2 < E₀) (h₁ : ρ * v ^ 2 < E₁) (hon : 0 ≤ εon)
    (ℓ : ℝ) :
    tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
        (kinkStrain εon (zoneDecay E₀ ρ κ v) (zoneDecay E₁ ρ κ v) ℓ 0)
      = κ / 2 * kinkProfile εon (zoneDecay E₀ ρ κ v) (zoneDecay E₁ ρ κ v) ℓ 0 ^ 2 := by
  have hs₀ : 0 < E₀ - ρ * v ^ 2 := sub_pos.mpr h₀
  have hs₁ : 0 < E₁ - ρ * v ^ 2 := sub_pos.mpr h₁
  have hμ₀ := zoneDecay_pos hκ hs₀
  have hμ₁ := zoneDecay_pos hκ hs₁
  have hq₀ := zoneDecay_sq (E := E₀) (ρ := ρ) (v := v) hκ.le hs₀
  have hq₁ := zoneDecay_sq (E := E₁) (ρ := ρ) (v := v) hκ.le hs₁
  set μ₀ := zoneDecay E₀ ρ κ v
  set μ₁ := zoneDecay E₁ ρ κ v
  have hne₀ : μ₀ ≠ 0 := hμ₀.ne'
  have hne₁ : μ₁ ≠ 0 := hμ₁.ne'
  refine cohesive_energy_criterion (ρ := ρ) (v := v) (κ := κ)
    (ε' := kinkStrain' εon μ₀ μ₁ ℓ)
    (S' := fun ξ => if ξ < ℓ then E₁ * kinkInnerE' εon μ₀ μ₁ ℓ ξ
      else E₀ * kinkOuterE' εon μ₀ ℓ ξ)
    (biharmonicEnergy_hasDerivAt E₀ E₁ εon) (by simp [biharmonicEnergy, hon])
    (biharmonicForce_continuous E₀ E₁ εon)
    (kinkProfile_continuous εon μ₀ μ₁ ℓ).continuousOn
    (kinkStrain_continuous εon μ₀ μ₁ ℓ).continuousOn ?_ ?_ ?_ ?_
    (kinkProfile_tendsto hμ₀ εon μ₁ ℓ) (kinkStrain_tendsto hμ₀ εon μ₁ ℓ)
  · -- displacement
    intro ξ _
    have h := hasDerivWithinAt_glue (f := kinkProfile εon μ₀ μ₁ ℓ) (ξ := ξ)
      (fun x hx => kinkProfile_of_le hx) (fun x hx => kinkProfile_of_ge hx)
      (kinkInnerU_hasDerivAt hne₁ εon μ₀ ℓ ξ) (kinkOuterU_hasDerivAt hne₀ εon ℓ ξ)
    refine h.congr_deriv ?_
    split_ifs with hlt
    · exact (kinkStrain_of_le hlt.le).symm
    · exact (kinkStrain_of_ge (not_lt.mp hlt)).symm
  · -- strain
    intro ξ _
    exact hasDerivWithinAt_glue (f := kinkStrain εon μ₀ μ₁ ℓ) (ξ := ξ)
      (fun x hx => kinkStrain_of_le hx) (fun x hx => kinkStrain_of_ge hx)
      (kinkInnerE_hasDerivAt εon μ₀ μ₁ ℓ ξ) (kinkOuterE_hasDerivAt εon μ₀ ℓ ξ)
  · -- stress
    intro ξ _
    refine hasDerivWithinAt_glue
      (f₁ := fun x => E₁ * kinkInnerE εon μ₀ μ₁ ℓ x - (E₁ - E₀) * εon)
      (f₂ := fun x => E₀ * kinkOuterE εon μ₀ ℓ x) (ℓ := ℓ) ?_ ?_
      (((kinkInnerE_hasDerivAt εon μ₀ μ₁ ℓ ξ).const_mul E₁).sub_const _)
      ((kinkOuterE_hasDerivAt εon μ₀ ℓ ξ).const_mul E₀)
    · intro x hx
      show biharmonicForce E₀ E₁ εon (kinkStrain εon μ₀ μ₁ ℓ x) = _
      rw [kinkStrain_of_le hx]
      exact biharmonicForce_of_ge (le_kinkInnerE hon hμ₀ hμ₁ hx)
    · intro x hx
      show biharmonicForce E₀ E₁ εon (kinkStrain εon μ₀ μ₁ ℓ x) = _
      rw [kinkStrain_of_ge hx]
      exact biharmonicForce_of_le (kinkOuterE_le hon hμ₀ hx)
  · -- steady equation
    intro ξ _
    unfold kinkStrain'
    split_ifs with hlt
    · rw [kinkProfile_of_le hlt.le, ← hq₁]
      unfold kinkInnerE' kinkInnerU
      field_ring
    · rw [kinkProfile_of_ge (not_lt.mp hlt), ← hq₀]
      unfold kinkOuterE' kinkOuterU
      field_ring

/-- **Bilinear chain, tip strain above the onset strain: `G = Γ`.**  For a crack slower
than both wave speeds and every snapping stretch `r ≥ εₒₙ/μ₀`, there is a kink distance
`ℓ ≥ 0` such that the steady profile has its tip bond at the snapping stretch; its tip
strain lies on the upper branch and the energy release rate there is the bond energy. -/
theorem exists_kink_snapping (hκ : 0 < κ) (h₀ : ρ * v ^ 2 < E₀) (h₁ : ρ * v ^ 2 < E₁)
    (hon : 0 < εon) (hr : εon ≤ zoneDecay E₀ ρ κ v * r) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      kinkProfile εon (zoneDecay E₀ ρ κ v) (zoneDecay E₁ ρ κ v) ℓ 0 = -r ∧
      εon ≤ kinkStrain εon (zoneDecay E₀ ρ κ v) (zoneDecay E₁ ρ κ v) ℓ 0 ∧
      tipEnergyRelease ρ (biharmonicEnergy E₀ E₁ εon) (biharmonicForce E₀ E₁ εon) v
          (kinkStrain εon (zoneDecay E₀ ρ κ v) (zoneDecay E₁ ρ κ v) ℓ 0)
        = κ / 2 * r ^ 2 := by
  have hμ₀ := zoneDecay_pos hκ (sub_pos.mpr h₀)
  have hμ₁ := zoneDecay_pos hκ (sub_pos.mpr h₁)
  set μ₀ := zoneDecay E₀ ρ κ v
  set μ₁ := zoneDecay E₁ ρ κ v
  have hrpos : 0 < r := by
    by_contra hcon
    have : μ₀ * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ₀.le (not_lt.mp hcon)
    linarith
  -- tip displacement as a function of the kink distance
  let g : ℝ → ℝ := fun l => εon / μ₀ * Real.cosh (μ₁ * l) + εon / μ₁ * Real.sinh (μ₁ * l)
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 ≤ r := by
    show εon / μ₀ * Real.cosh (μ₁ * 0) + εon / μ₁ * Real.sinh (μ₁ * 0) ≤ r
    simp only [mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, add_zero]
    rw [div_le_iff₀ hμ₀]
    linarith
  have hL : 0 ≤ r / εon := (div_pos hrpos hon).le
  have hgL : r ≤ g (r / εon) := by
    show r ≤ εon / μ₀ * Real.cosh (μ₁ * (r / εon)) + εon / μ₁ * Real.sinh (μ₁ * (r / εon))
    have hx : 0 ≤ μ₁ * (r / εon) := mul_nonneg hμ₁.le hL
    have hs : μ₁ * (r / εon) ≤ Real.sinh (μ₁ * (r / εon)) := Real.self_le_sinh_iff.mpr hx
    have h1 : 0 ≤ εon / μ₀ * Real.cosh (μ₁ * (r / εon)) :=
      mul_nonneg (div_pos hon hμ₀).le (Real.cosh_pos _).le
    have h2 : εon / μ₁ * (μ₁ * (r / εon)) ≤ εon / μ₁ * Real.sinh (μ₁ * (r / εon)) :=
      mul_le_mul_of_nonneg_left hs (div_pos hon hμ₁).le
    have h3 : εon / μ₁ * (μ₁ * (r / εon)) = r := by field_ring
    linarith
  obtain ⟨ℓ, hℓ, hgℓ⟩ := intermediate_value_Icc hL hg.continuousOn ⟨hg0, hgL⟩
  have hU : kinkProfile εon μ₀ μ₁ ℓ 0 = -r := by
    rw [kinkProfile_of_le hℓ.1, ← hgℓ]
    simp only [kinkInnerU, sub_zero, g]
  refine ⟨ℓ, hℓ.1, hU, ?_, ?_⟩
  · rw [kinkStrain_of_le hℓ.1]
    exact le_kinkInnerE hon.le hμ₀ hμ₁ hℓ.1
  · rw [kink_energy hκ h₀ h₁ hon.le ℓ, hU]
    ring

end LatticeFracture

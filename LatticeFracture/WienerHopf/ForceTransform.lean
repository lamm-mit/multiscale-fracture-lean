/-
# Transform of a force behind the tip that decays exponentially

A force `S` that equals `g₁` behind a point `a`, `g₂` on `[a, a + 1)` and vanishes from
`a + 1` on, with `g₁`, `g₁'` exponentially small far behind.  Its transform
`F(ξ) = ∫ S(η) e^{iξη} dη` is analytic for `Im ξ < γ` and `O(1/ξ)` on a strip (class
`FClass`), and `F/(iξ)` is the transform of `G(η) = ∫_η^∞ S`.
-/
import LatticeFracture.WienerHopf.General
import LatticeFracture.WienerHopf.ViscSolver
import LatticeFracture.WienerHopf.WakeInv

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Data of the force. -/
structure StepForce (a γ M : ℝ) (g₁ g₁' g₂ g₂' : ℝ → ℝ) : Prop where
  hγ : 0 < γ
  d1 : ∀ η, HasDerivAt g₁ (g₁' η) η
  c1 : Continuous g₁'
  d2 : ∀ η, HasDerivAt g₂ (g₂' η) η
  c2 : Continuous g₂'
  b1 : ∀ η, η ≤ a → |g₁ η| ≤ M * Real.exp (γ * (η - a)) ∧ |g₁' η| ≤ M * Real.exp (γ * (η - a))
  b2 : ∀ η, a ≤ η → η ≤ a + 1 → |g₂ η| ≤ M ∧ |g₂' η| ≤ M

/-- The force. -/
noncomputable def sfS (a : ℝ) (g₁ g₂ : ℝ → ℝ) (η : ℝ) : ℝ :=
  if η < a then g₁ η else if η < a + 1 then g₂ η else 0

/-- Its transform. -/
noncomputable def sfF (a : ℝ) (g₁ g₂ : ℝ → ℝ) (ξ : ℂ) : ℂ :=
  cexp (I * ξ * a) * lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)
    + ∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)

/-- Constant of the class of the transform. -/
noncomputable def sfNf (a γ M s : ℝ) : ℝ := Real.exp (s * (|a| + 1)) * (5 * M + 4 * M / γ)

section

variable {a γ M : ℝ} {g₁ g₁' g₂ g₂' : ℝ → ℝ} (h : StepForce a γ M g₁ g₁' g₂ g₂')
include h

theorem StepForce.M_nonneg : 0 ≤ M := by
  have := (abs_nonneg _).trans (h.b2 a le_rfl (by linarith)).1
  exact this

theorem StepForce.f_deriv (t : ℝ) :
    HasDerivAt (fun t : ℝ => (g₁ (a - t) : ℂ)) (-(g₁' (a - t) : ℂ)) t := by
  have h1 : HasDerivAt (fun t : ℝ => g₁ (a - t)) (g₁' (a - t) * (-1)) t :=
    HasDerivAt.comp t (h.d1 (a - t)) ((hasDerivAt_id t).const_sub a)
  have h2 := h1.ofReal_comp
  refine h2.congr_deriv ?_
  push_cast; ring

theorem StepForce.f_bdd : ExpBdd (fun t : ℝ => (g₁ (a - t) : ℂ)) M (-γ) := by
  intro t ht
  have := (h.b1 (a - t) (by linarith)).1
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine this.trans (le_of_eq ?_)
  congr 2; ring

theorem StepForce.f'_bdd : ExpBdd (fun t : ℝ => -(g₁' (a - t) : ℂ)) M (-γ) := by
  intro t ht
  have := (h.b1 (a - t) (by linarith)).2
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  refine this.trans (le_of_eq ?_)
  congr 2; ring

theorem StepForce.f_cont : Continuous fun t : ℝ => (g₁ (a - t) : ℂ) :=
  continuous_iff_continuousAt.mpr fun t => (h.f_deriv t).continuousAt

theorem StepForce.f'_cont : Continuous fun t : ℝ => -(g₁' (a - t) : ℂ) := by
  have := h.c1
  fun_prop

theorem StepForce.g2_cont : Continuous g₂ :=
  continuous_iff_continuousAt.mpr fun t => (h.d2 t).continuousAt

/-- The transform is analytic below the line `Im ξ = γ`. -/
theorem StepForce.sfF_differentiableAt {ξ : ℂ} (hξ : ξ.im < γ) :
    DifferentiableAt ℂ (sfF a g₁ g₂) ξ := by
  have h1 : DifferentiableAt ℂ (lap fun t : ℝ => (g₁ (a - t) : ℂ)) (-ξ) :=
    lap_differentiableAt h.f_cont h.f_bdd (by rw [neg_im]; linarith)
  have h2 : DifferentiableAt ℂ (fun ξ : ℂ => lap (fun t : ℝ => (g₁ (a - t) : ℂ)) (-ξ)) ξ :=
    DifferentiableAt.comp (g := lap fun t : ℝ => (g₁ (a - t) : ℂ)) (f := fun ξ : ℂ => -ξ) ξ h1
      (by fun_prop)
  have h3 : DifferentiableAt ℂ (fun ξ : ℂ => cexp (I * ξ * a)) ξ := by fun_prop
  have h4 := window_differentiable (V := fun t : ℝ => (g₂ t : ℂ)) (g := fun t : ℝ => (t : ℂ))
    (Complex.continuous_ofReal.comp h.g2_cont) Complex.continuous_ofReal a (a + 1) ξ
  exact (h3.mul h2).add h4

/-- The transform is `O(1/ξ)` on a strip. -/
theorem StepForce.sfF_bdd {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 4) (hsγ : s ≤ γ / 2) {ξ : ℂ}
    (hξ : |ξ.im| < s) : ‖sfF a g₁ g₂ ξ‖ ≤ sfNf a γ M s / ‖ξ + I‖ := by
  have hγ := h.hγ
  have hM := h.M_nonneg
  obtain ⟨hi1, hi2⟩ := abs_lt.mp hξ
  have hpI : 0 < ‖ξ + I‖ := norm_pos_iff.mpr (add_I_ne_zero' (by linarith))
  have hnI : ‖ξ + I‖ ≤ ‖ξ‖ + 1 := by
    have := norm_add_le ξ I
    rwa [Complex.norm_I] at this
  have hE : Real.exp (s * |a|) ≤ Real.exp (s * (|a| + 1)) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_nonneg a])
  -- the part behind `a`
  have hz : -γ < (-ξ).im := by rw [neg_im]; linarith
  have hgap : γ / 2 ≤ (-ξ).im - -γ := by rw [neg_im]; linarith
  have l1 : ‖lap (fun t : ℝ => (g₁ (a - t) : ℂ)) (-ξ)‖ ≤ 2 * M / γ := by
    refine (lap_norm_le h.f_bdd hz).trans ?_
    rw [div_le_div_iff₀ (by linarith) hγ]
    nlinarith
  have l2 : ‖lap (fun t : ℝ => -(g₁' (a - t) : ℂ)) (-ξ)‖ ≤ 2 * M / γ := by
    refine (lap_norm_le h.f'_bdd hz).trans ?_
    rw [div_le_div_iff₀ (by linarith) hγ]
    nlinarith
  have hd := lap_deriv h.f_deriv h.f'_cont h.f_bdd h.f'_bdd hz
  have l3 : ‖ξ‖ * ‖lap (fun t : ℝ => (g₁ (a - t) : ℂ)) (-ξ)‖ ≤ M + 2 * M / γ := by
    have e : ‖ξ‖ * ‖lap (fun t : ℝ => (g₁ (a - t) : ℂ)) (-ξ)‖
        = ‖I * -ξ * lap (fun t : ℝ => (g₁ (a - t) : ℂ)) (-ξ)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, norm_neg, one_mul]
    rw [e, hd]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    have h0 : ‖((g₁ (a - (0 : ℝ)) : ℝ) : ℂ)‖ ≤ M := by
      have := h.f_bdd 0 le_rfl
      simpa using this
    linarith
  have lA : ‖lap (fun t : ℝ => (g₁ (a - t) : ℂ)) (-ξ)‖ * ‖ξ + I‖ ≤ M + 4 * M / γ := by
    have h0 := norm_nonneg (lap (fun t : ℝ => (g₁ (a - t) : ℂ)) (-ξ))
    have e : (4 : ℝ) * M / γ = 2 * M / γ + 2 * M / γ := by ring
    nlinarith [mul_le_mul_of_nonneg_left hnI h0]
  have lE : ‖cexp (I * ξ * a)‖ ≤ Real.exp (s * (|a| + 1)) := by
    rw [norm_cexp_I_mul]
    refine le_trans (Real.exp_le_exp.mpr ?_) hE
    have h1 : -(ξ.im * a) ≤ |ξ.im * a| := neg_le_abs _
    rw [abs_mul] at h1
    nlinarith [abs_nonneg a, abs_nonneg ξ.im]
  -- the window
  have hexpw : ∀ t ∈ Set.uIoc a (a + 1), ‖cexp (I * ξ * t)‖ ≤ Real.exp (s * (|a| + 1)) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    rw [norm_cexp_I_mul]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -(ξ.im * t) ≤ |ξ.im * t| := neg_le_abs _
    rw [abs_mul] at h1
    have h2 : |t| ≤ |a| + 1 := by
      rw [abs_le]; constructor <;> cases abs_cases a <;> linarith [ht.1, ht.2]
    nlinarith [abs_nonneg t, abs_nonneg ξ.im]
  have w1 : ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖
      ≤ M * Real.exp (s * (|a| + 1)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
      (f := fun t : ℝ => (g₂ t : ℂ) * cexp (I * ξ * t)) (C := M * Real.exp (s * (|a| + 1)))
      (fun t ht => by
        have ht' := ht
        rw [Set.uIoc_of_le (by linarith)] at ht'
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (h.b2 t ht'.1.le ht'.2).1 (hexpw t ht) (norm_nonneg _) hM)
    simpa using this
  have w2 : ‖∫ t in a..(a + 1), (g₂' t : ℂ) * cexp (I * ξ * t)‖
      ≤ M * Real.exp (s * (|a| + 1)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
      (f := fun t : ℝ => (g₂' t : ℂ) * cexp (I * ξ * t)) (C := M * Real.exp (s * (|a| + 1)))
      (fun t ht => by
        have ht' := ht
        rw [Set.uIoc_of_le (by linarith)] at ht'
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (h.b2 t ht'.1.le ht'.2).2 (hexpw t ht) (norm_nonneg _) hM)
    simpa using this
  have hparts : I * ξ * ∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)
      = (g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ)) - (g₂ a : ℂ) * cexp (I * ξ * a)
        - ∫ t in a..(a + 1), (g₂' t : ℂ) * cexp (I * ξ * t) := by
    have hder : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
        (fun t : ℝ => (g₂ t : ℂ) * cexp (I * ξ * t))
        ((g₂' t : ℂ) * cexp (I * ξ * t) + (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))) t :=
      fun t _ => ((h.d2 t).ofReal_comp).mul (hasDerivAt_cexp_I_mul ξ t)
    have hc2 := h.c2
    have hg2 := h.g2_cont
    have i1 : IntervalIntegrable (fun t : ℝ => (g₂' t : ℂ) * cexp (I * ξ * t)) volume a
        (a + 1) := (by fun_prop : Continuous fun t : ℝ => (g₂' t : ℂ) * cexp (I * ξ * t)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t : ℝ => (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))) volume a
        (a + 1) := (by fun_prop : Continuous fun t : ℝ =>
          (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))).intervalIntegrable _ _
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (i1.add i2)
    rw [intervalIntegral.integral_add i1 i2] at key
    have e : ∫ t in a..(a + 1), (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))
        = I * ξ * ∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [e] at key
    linear_combination key
  have w3 : ‖ξ‖ * ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖
      ≤ 3 * M * Real.exp (s * (|a| + 1)) := by
    have e : ‖ξ‖ * ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖
        = ‖I * ξ * ∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    rw [e, hparts]
    have b1 : ‖(g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ))‖ ≤ M * Real.exp (s * (|a| + 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (h.b2 (a + 1) (by linarith) le_rfl).1
        (hexpw (a + 1) (by rw [Set.uIoc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))
        (norm_nonneg _) hM
    have b2 : ‖(g₂ a : ℂ) * cexp (I * ξ * a)‖ ≤ M * Real.exp (s * (|a| + 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (h.b2 a le_rfl (by linarith)).1 lE (norm_nonneg _) hM
    have := norm_sub_le ((g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ)) - (g₂ a : ℂ) * cexp (I * ξ * a))
      (∫ t in a..(a + 1), (g₂' t : ℂ) * cexp (I * ξ * t))
    have := norm_sub_le ((g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ))) ((g₂ a : ℂ) * cexp (I * ξ * a))
    linarith
  have wA : ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖ * ‖ξ + I‖
      ≤ 4 * M * Real.exp (s * (|a| + 1)) := by
    have h0 := norm_nonneg (∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t))
    nlinarith [mul_le_mul_of_nonneg_left hnI h0]
  -- together
  rw [le_div_iff₀ hpI]
  unfold sfF sfNf
  have hEpos : 0 < Real.exp (s * (|a| + 1)) := Real.exp_pos _
  have hq : 0 ≤ M + 4 * M / γ := by positivity
  calc ‖cexp (I * ξ * a) * lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)
          + ∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖ * ‖ξ + I‖
      ≤ (‖cexp (I * ξ * a)‖ * ‖lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)‖
          + ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖) * ‖ξ + I‖ := by
        refine mul_le_mul_of_nonneg_right ?_ hpI.le
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
    _ = ‖cexp (I * ξ * a)‖ * (‖lap (fun t => (g₁ (a - t) : ℂ)) (-ξ)‖ * ‖ξ + I‖)
          + ‖∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)‖ * ‖ξ + I‖ := by ring
    _ ≤ Real.exp (s * (|a| + 1)) * (M + 4 * M / γ) + 4 * M * Real.exp (s * (|a| + 1)) :=
        add_le_add (mul_le_mul lE lA (by positivity) hEpos.le) wA
    _ = Real.exp (s * (|a| + 1)) * (5 * M + 4 * M / γ) := by ring

/-- **The transform of the force is in the class of the solver.** -/
theorem StepForce.fclass {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 4) (hsγ : s ≤ γ / 2) :
    FClass (sfF a g₁ g₂) s (sfNf a γ M s) :=
  ⟨fun ξ hξ => h.sfF_differentiableAt (by linarith [(abs_lt.mp hξ).2, h.hγ]),
    fun ξ hξ => h.sfF_bdd hs hs1 hsγ hξ⟩

/-! ### The antiderivative of the force and its transform -/

end

/-- `∫_s^∞ S` behind `a`. -/
noncomputable def sfG1 (a : ℝ) (g₁ g₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ t in s..a, g₁ t) + ∫ t in a..(a + 1), g₂ t

/-- `∫_s^∞ S` on `[a, a + 1]`. -/
noncomputable def sfG2 (a : ℝ) (g₂ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in s..(a + 1), g₂ t

/-- `G(η) = ∫_η^∞ S`. -/
noncomputable def sfG (a : ℝ) (g₁ g₂ : ℝ → ℝ) (η : ℝ) : ℝ :=
  if a ≤ η then (if a + 1 ≤ η then 0 else sfG2 a g₂ η) else sfG1 a g₁ g₂ η

theorem integral_Iio_comp_sub (hh : ℝ → ℂ) (a : ℝ) :
    ∫ s, (Set.Iio a).indicator hh s = ∫ t in Ioi (0 : ℝ), hh (a - t) := by
  rw [← integral_sub_left_eq_self (fun s => (Set.Iio a).indicator hh s) volume a,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show (Set.Iio a).indicator hh (a - t) = (Ioi (0 : ℝ)).indicator (fun t => hh (a - t)) t
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (show a - t ∈ Set.Iio a by simp [ht]),
      Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
  · rw [Set.indicator_of_notMem (show a - t ∉ Set.Iio a by simp [not_lt.mp ht]),
      Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]

section

variable {a γ M : ℝ} {g₁ g₁' g₂ g₂' : ℝ → ℝ} (h : StepForce a γ M g₁ g₁' g₂ g₂')
include h

theorem StepForce.g1_cont : Continuous g₁ :=
  continuous_iff_continuousAt.mpr fun t => (h.d1 t).continuousAt

theorem StepForce.sfG1_hasDerivAt (s : ℝ) : HasDerivAt (sfG1 a g₁ g₂) (-g₁ s) s :=
  (intervalIntegral.integral_hasDerivAt_left (h.g1_cont.intervalIntegrable _ _)
    (h.g1_cont.stronglyMeasurableAtFilter _ _) h.g1_cont.continuousAt).add_const _

theorem StepForce.sfG2_hasDerivAt (s : ℝ) : HasDerivAt (sfG2 a g₂) (-g₂ s) s :=
  intervalIntegral.integral_hasDerivAt_left (h.g2_cont.intervalIntegrable _ _)
    (h.g2_cont.stronglyMeasurableAtFilter _ _) h.g2_cont.continuousAt

theorem StepForce.sfG1_cont : Continuous (sfG1 a g₁ g₂) :=
  continuous_iff_continuousAt.mpr fun t => (h.sfG1_hasDerivAt t).continuousAt

theorem StepForce.sfG2_cont : Continuous (sfG2 a g₂) :=
  continuous_iff_continuousAt.mpr fun t => (h.sfG2_hasDerivAt t).continuousAt

theorem StepForce.sfG_cont : Continuous (sfG a g₁ g₂) := by
  unfold sfG
  refine Continuous.if_le ?_ h.sfG1_cont continuous_const continuous_id ?_
  · refine Continuous.if_le continuous_const h.sfG2_cont continuous_const continuous_id ?_
    intro x hx
    unfold sfG2
    rw [← hx, intervalIntegral.integral_same]
  · intro x hx
    rw [if_neg (by linarith)]
    unfold sfG1 sfG2
    rw [← hx, intervalIntegral.integral_same, zero_add]

/-- Off the two jumps, `G' = -S`. -/
theorem StepForce.sfG_hasDerivAt {η : ℝ} (h1 : η ≠ a) (h2 : η ≠ a + 1) :
    HasDerivAt (sfG a g₁ g₂) (-sfS a g₁ g₂ η) η := by
  unfold sfS
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · rw [if_pos hlt]
    refine (h.sfG1_hasDerivAt η).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    unfold sfG
    rw [if_neg (not_le.mpr hx)]
  · rw [if_neg (not_lt.mpr hgt.le)]
    rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · rw [if_pos hlt2]
      refine (h.sfG2_hasDerivAt η).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
      unfold sfG
      rw [if_pos hx.1.le, if_neg (not_le.mpr hx.2)]
    · rw [if_neg (not_lt.mpr hgt2.le), neg_zero]
      refine (hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with x hx
      have hx' : a + 1 < x := hx
      unfold sfG
      rw [if_pos (by linarith), if_pos hx'.le]

theorem StepForce.abs_sfG1_le {t : ℝ} (ht : 0 ≤ t) : |sfG1 a g₁ g₂ (a - t)| ≤ M * t + M := by
  have hM := h.M_nonneg
  have e1 : ‖∫ u in (a - t)..a, g₁ u‖ ≤ M * |a - (a - t)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [Set.uIoc_of_le (by linarith)] at hu
    have := (h.b1 u hu.2).1
    rw [Real.norm_eq_abs]
    refine this.trans ?_
    have : Real.exp (γ * (u - a)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [h.hγ, hu.2])
    nlinarith
  have e2 : ‖∫ u in a..(a + 1), g₂ u‖ ≤ M * |a + 1 - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [Set.uIoc_of_le (by linarith)] at hu
    rw [Real.norm_eq_abs]
    exact (h.b2 u hu.1.le hu.2).1
  have e3 : |a - (a - t)| = t := by rw [show a - (a - t) = t by ring, abs_of_nonneg ht]
  have e4 : |a + 1 - a| = 1 := by rw [show a + 1 - a = 1 by ring, abs_one]
  rw [e3, Real.norm_eq_abs] at e1
  rw [e4, Real.norm_eq_abs] at e2
  unfold sfG1
  have := abs_add_le (∫ u in (a - t)..a, g₁ u) (∫ u in a..(a + 1), g₂ u)
  linarith

set_option maxHeartbeats 1600000 in
/-- **The transform of `G`.**  Below the real axis `iξ Ĝ(ξ) = F(ξ)`. -/
theorem StepForce.sfG_transform {ξ : ℂ} (hξ : ξ.im < 0) :
    Integrable (fun s : ℝ => (sfG a g₁ g₂ s : ℂ) * cexp (I * ξ * s)) ∧
      I * ξ * ∫ s : ℝ, (sfG a g₁ g₂ s : ℂ) * cexp (I * ξ * s) = sfF a g₁ g₂ ξ := by
  have hM := h.M_nonneg
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = -ξ.im / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hz : δ < (-ξ).im := by rw [neg_im, hδdef]; linarith
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = ∫ t in a..(a + 1), g₂ t := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : ℝ → ℂ, f₁ = fun t : ℝ => (sfG1 a g₁ g₂ (a - t) : ℂ) := ⟨_, rfl⟩
  have hd : ∀ t : ℝ, HasDerivAt f₁ ((g₁ (a - t) : ℝ) : ℂ) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => sfG1 a g₁ g₂ (a - t)) (-g₁ (a - t) * (-1)) t :=
      HasDerivAt.comp t (h.sfG1_hasDerivAt (a - t)) ((hasDerivAt_id t).const_sub a)
    have h2 := h1.ofReal_comp
    rw [hf₁]
    refine h2.congr_deriv ?_
    push_cast; ring
  have hf₁c : Continuous f₁ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hexp1 : ∀ t : ℝ, 0 ≤ t → (1 : ℝ) ≤ Real.exp (δ * t) := fun t ht => by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  have hb : ExpBdd f₁ (M / δ + M) δ := by
    intro t ht
    rw [hf₁]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    refine (h.abs_sfG1_le ht).trans ?_
    have h1 := Real.add_one_le_exp (δ * t)
    have h2 : t ≤ Real.exp (δ * t) / δ := by
      rw [le_div_iff₀ hδ]; linarith
    have h3 : M * t ≤ M / δ * Real.exp (δ * t) := by
      have := mul_le_mul_of_nonneg_left h2 hM
      refine this.trans (le_of_eq ?_); field_simp
    nlinarith [hexp1 t ht]
  have hb' : ExpBdd (fun t : ℝ => (g₁ (a - t) : ℂ)) (M / δ + M) δ := by
    intro t ht
    have h1 := h.f_bdd t ht
    refine h1.trans ?_
    have h2 : Real.exp (-γ * t) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [h.hγ])
    have h3 : 0 ≤ M / δ := by positivity
    nlinarith [hexp1 t ht, mul_nonneg h3 (Real.exp_pos (δ * t)).le]
  have hlap := lap_deriv hd h.f_cont hb hb' hz
  have hf0 : f₁ 0 = (c₂ : ℂ) := by
    rw [hf₁, hc₂]
    simp only [sub_zero]
    unfold sfG1
    rw [intervalIntegral.integral_same, zero_add]
  rw [hf0] at hlap
  have hi1 := lap_integrableOn hf₁c hb hz
  -- the two pieces
  obtain ⟨P1, hP1⟩ : ∃ P1 : ℝ → ℂ, P1 = (Set.Iio a).indicator
      (fun s : ℝ => (sfG1 a g₁ g₂ s : ℂ) * cexp (I * ξ * s)) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2 : ℝ → ℂ, P2 = (Set.Ico a (a + 1)).indicator
      (fun s : ℝ => (sfG2 a g₂ s : ℂ) * cexp (I * ξ * s)) := ⟨_, rfl⟩
  have hsplit : ∀ s : ℝ, (sfG a g₁ g₂ s : ℂ) * cexp (I * ξ * s) = P1 s + P2 s := by
    intro s
    rw [hP1, hP2]
    unfold sfG
    by_cases h1 : a ≤ s
    · rw [if_pos h1, Set.indicator_of_notMem (by simp [h1]), zero_add]
      by_cases h2 : a + 1 ≤ s
      · rw [if_pos h2, Set.indicator_of_notMem (by simp [h2])]; simp
      · rw [if_neg h2, Set.indicator_of_mem (by exact ⟨h1, not_le.mp h2⟩)]
    · rw [if_neg h1, Set.indicator_of_mem (by exact not_le.mp h1),
        Set.indicator_of_notMem (by simp [h1]), add_zero]
  have hexpm : ∀ t : ℝ, cexp (I * ξ * ((a - t : ℝ) : ℂ))
      = cexp (I * ξ * a) * cexp (I * -ξ * t) := by
    intro t
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hshift : ∀ t : ℝ, (Ioi (0 : ℝ)).indicator
      (fun t : ℝ => cexp (I * ξ * a) * (f₁ t * cexp (I * -ξ * t))) t = P1 (a - t) := by
    intro t
    rw [hP1]
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
        Set.indicator_of_mem (show a - t ∈ Set.Iio a by simp [ht]), hexpm, hf₁]
      ring
    · rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        Set.indicator_of_notMem (show a - t ∉ Set.Iio a by simp [not_lt.mp ht])]
  have hiR : Integrable fun t : ℝ => P1 (a - t) := by
    have h0 : IntegrableOn (fun t : ℝ => cexp (I * ξ * a) * (f₁ t * cexp (I * -ξ * t)))
        (Ioi 0) := hi1.const_mul (cexp (I * ξ * a))
    have := (integrable_indicator_iff measurableSet_Ioi).mpr h0
    exact this.congr (Eventually.of_forall hshift)
  have hiP1 : Integrable P1 := by
    have := hiR.comp_sub_left a
    simpa using this
  have hG2c : Continuous fun s : ℝ => (sfG2 a g₂ s : ℂ) * cexp (I * ξ * s) := by
    have := h.sfG2_cont
    fun_prop
  have hiP2 : Integrable P2 := by
    rw [hP2]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (hG2c.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
  have hint1 : ∫ s, P1 s = cexp (I * ξ * a) * lap f₁ (-ξ) := by
    rw [hP1, integral_Iio_comp_sub]
    unfold lap
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    show _ = cexp (I * ξ * a) * (f₁ t * cexp (I * -ξ * t))
    rw [hexpm, hf₁]; ring
  have hint2 : ∫ s, P2 s = ∫ t in a..(a + 1), (sfG2 a g₂ t : ℂ) * cexp (I * ξ * t) := by
    rw [hP2, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  -- integration by parts on the window
  have hparts : I * ξ * ∫ t in a..(a + 1), (sfG2 a g₂ t : ℂ) * cexp (I * ξ * t)
      = (∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)) - c₂ * cexp (I * ξ * a) := by
    have hder : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
        (fun t : ℝ => (sfG2 a g₂ t : ℂ) * cexp (I * ξ * t))
        (((-g₂ t : ℝ) : ℂ) * cexp (I * ξ * t)
          + (sfG2 a g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))) t :=
      fun t _ => ((h.sfG2_hasDerivAt t).ofReal_comp).mul (hasDerivAt_cexp_I_mul ξ t)
    have hg2 := h.g2_cont
    have hs2 := h.sfG2_cont
    have i1 : IntervalIntegrable (fun t : ℝ => ((-g₂ t : ℝ) : ℂ) * cexp (I * ξ * t)) volume a
        (a + 1) := (by fun_prop : Continuous fun t : ℝ =>
          ((-g₂ t : ℝ) : ℂ) * cexp (I * ξ * t)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t : ℝ => (sfG2 a g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t)))
        volume a (a + 1) := (by fun_prop : Continuous fun t : ℝ =>
          (sfG2 a g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))).intervalIntegrable _ _
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (i1.add i2)
    rw [intervalIntegral.integral_add i1 i2] at key
    have e1 : ∫ t in a..(a + 1), (sfG2 a g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))
        = I * ξ * ∫ t in a..(a + 1), (sfG2 a g₂ t : ℂ) * cexp (I * ξ * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    have e2 : ∫ t in a..(a + 1), ((-g₂ t : ℝ) : ℂ) * cexp (I * ξ * t)
        = -∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      push_cast; ring
    have b1 : sfG2 a g₂ (a + 1) = 0 := by unfold sfG2; rw [intervalIntegral.integral_same]
    have b2 : sfG2 a g₂ a = c₂ := by rw [hc₂]; rfl
    rw [e1, e2, b1, b2] at key
    simp only [Complex.ofReal_zero, zero_mul, zero_sub] at key
    linear_combination key
  refine ⟨((hiP1.add hiP2).congr (Eventually.of_forall fun s => (hsplit s).symm)), ?_⟩
  have htot : ∫ s : ℝ, (sfG a g₁ g₂ s : ℂ) * cexp (I * ξ * s)
      = cexp (I * ξ * a) * lap f₁ (-ξ)
        + ∫ t in a..(a + 1), (sfG2 a g₂ t : ℂ) * cexp (I * ξ * t) := by
    rw [← hint1, ← hint2, ← integral_add hiP1 hiP2]
    exact integral_congr_ae (Eventually.of_forall hsplit)
  rw [htot]
  unfold sfF
  linear_combination (-cexp (I * ξ * a)) * hlap + hparts

/-- **The inverse transform of `F/(iξ)` is `G`.** -/
theorem StepForce.LamG_eq {σ C : ℝ} (hσ : 0 < σ)
    (hL : LineBdd (fun ξ => sfF a g₁ g₂ ξ / (I * ξ)) (-(σ / 4)) C) (η : ℝ) :
    LamG σ (sfF a g₁ g₂) η = (sfG a g₁ g₂ η : ℂ) := by
  have hy : (((-(σ / 4) : ℝ) : ℂ) * I).im < 0 := by simp; linarith
  have hline : ∀ x : ℝ, ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I).im < 0 := by
    intro x; simp; linarith
  have hGc : Continuous fun s : ℝ => (sfG a g₁ g₂ s : ℂ) :=
    Complex.continuous_ofReal.comp h.sfG_cont
  have hFi : Integrable fun s : ℝ => (sfG a g₁ g₂ s : ℂ) * cexp (-(((-(σ / 4) : ℝ) : ℂ) * s)) := by
    refine (h.sfG_transform hy).1.congr (Eventually.of_forall fun s => ?_)
    simp only
    congr 2
    linear_combination (((-(σ / 4) : ℝ) : ℂ) * s) * I_mul_I
  have hT : ∀ x : ℝ, (fun ξ => sfF a g₁ g₂ ξ / (I * ξ)) ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I)
      = ∫ s : ℝ, (sfG a g₁ g₂ s : ℂ) * cexp (I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) * s) := by
    intro x
    have hne : I * ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) ≠ 0 := by
      refine mul_ne_zero I_ne_zero fun h0 => ?_
      have := hline x
      rw [h0] at this
      simp at this
    simp only
    rw [div_eq_iff hne, ← (h.sfG_transform (hline x)).2]
    ring
  have := line_inversion hGc hFi hT hL η
  unfold LamG
  exact this.symm

end

end LatticeFracture

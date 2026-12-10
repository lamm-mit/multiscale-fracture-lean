/-
# The rest of the plus function as a Laplace transform

For `A = lap T` with `‖T(s)‖ ≤ C e^{-3s}` the plus function `dP ζ₁ Lp A` made from `A` is
`lap (tipT ζ₁ T) / e^{Lp}`, where `tipT` is obtained from `T` by two tail operations
(`dslope_lap`).  The class is kept: `‖tipT(s)‖ ≤ C (1 + ‖ζ₁ - i‖/3)/3 · e^{-3s}`, and `tipT`
is differentiable, so its transform decays like `1/‖ξ‖`.
-/
import LatticeFracture.WienerHopf.LapSlope
import LatticeFracture.WienerHopf.TipPart

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem lap_add_const_mul {f g : ℝ → ℂ} {C₁ C₂ a : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hbf : ExpBdd f C₁ a) (hbg : ExpBdd g C₂ a) (c : ℂ) {ξ : ℂ} (h : a < ξ.im) :
    lap (fun s => f s + c * g s) ξ = lap f ξ + c * lap g ξ := by
  unfold lap
  have h1 := lap_integrableOn hf hbf h
  have h2 := (lap_integrableOn hg hbg h).const_mul c
  rw [← integral_const_mul, ← integral_add h1 h2]
  congr 1
  funext s
  ring

/-- First tail step: the function whose transform is `dG ζ₁ (lap T)`. -/
noncomputable def tipT2 (ζ₁ : ℝ) (T : ℝ → ℂ) (u : ℝ) : ℂ :=
  T u + ((ζ₁ : ℂ) - I) * tailJ (ζ₁ : ℂ) T u

/-- Second tail step: the function whose transform is `dP ζ₁ Lp (lap T) · e^{Lp}`. -/
noncomputable def tipT (ζ₁ : ℝ) (T : ℝ → ℂ) : ℝ → ℂ := tailJ (-(ζ₁ : ℂ)) (tipT2 ζ₁ T)

section

variable {T : ℝ → ℂ} {C : ℝ} {ζ₁ : ℝ}

theorem tailJ3_expBdd (hT : Continuous T) (hb : ExpBdd T C (-3)) {a : ℂ} (ha : a.im = 0) :
    ExpBdd (tailJ a T) (C / 3) (-3) := by
  have := tailJ_expBdd hT hb (a := a) (by rw [ha]; norm_num)
  rw [ha] at this
  norm_num at this
  exact this

theorem tipT2_continuous (hT : Continuous T) : Continuous (tipT2 ζ₁ T) :=
  hT.add (continuous_const.mul (tailJ_continuous hT _))

theorem tipT2_expBdd (hT : Continuous T) (hb : ExpBdd T C (-3)) :
    ExpBdd (tipT2 ζ₁ T) (C + ‖(ζ₁ : ℂ) - I‖ * (C / 3)) (-3) := by
  intro u hu
  have h1 := hb u hu
  have h2 := tailJ3_expBdd hT hb (a := (ζ₁ : ℂ)) (by simp) u hu
  unfold tipT2
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, add_mul, mul_assoc]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

theorem dG_lap (hT : Continuous T) (hb : ExpBdd T C (-3)) {ξ : ℂ} (hξ : -3 < ξ.im) :
    dG ζ₁ (lap T) ξ = lap (tipT2 ζ₁ T) ξ := by
  unfold dG tipT2
  rw [dslope_lap hT hb (by simp) hξ,
    lap_add_const_mul hT (tailJ_continuous hT _) hb (tailJ3_expBdd hT hb (by simp)) _ hξ]

/-- **The plus function made from a Laplace transform is a Laplace transform.** -/
theorem dP_lap (hT : Continuous T) (hb : ExpBdd T C (-3)) (Lp : ℂ → ℂ) {ξ : ℂ}
    (hξ : -3 < ξ.im) : dP ζ₁ Lp (lap T) ξ = lap (tipT ζ₁ T) ξ / cexp (Lp ξ) := by
  unfold dP tipT
  congr 1
  rw [dslope_congr_open (isOpen_im_gt (-3)) (fun z hz => dG_lap (ζ₁ := ζ₁) hT hb hz)
    (a := -(ζ₁ : ℂ)) (by simp) hξ]
  exact dslope_lap (tipT2_continuous hT) (tipT2_expBdd hT hb) (by simp) hξ

theorem tipT_continuous (hT : Continuous T) : Continuous (tipT ζ₁ T) :=
  tailJ_continuous (tipT2_continuous hT) _

theorem tipT_expBdd (hT : Continuous T) (hb : ExpBdd T C (-3)) :
    ExpBdd (tipT ζ₁ T) ((C + ‖(ζ₁ : ℂ) - I‖ * (C / 3)) / 3) (-3) :=
  tailJ3_expBdd (tipT2_continuous hT) (tipT2_expBdd hT hb) (by simp)

/-- Size of the transform. -/
theorem lap_tipT_le (hT : Continuous T) (hb : ExpBdd T C (-3)) {ξ : ℂ} (hξ : -3 < ξ.im) :
    ‖lap (tipT ζ₁ T) ξ‖ ≤ (C + ‖(ζ₁ : ℂ) - I‖ * (C / 3)) / 3 / (ξ.im + 3) := by
  have := lap_norm_le (tipT_expBdd (ζ₁ := ζ₁) hT hb) hξ
  simpa using this

/-- **Decay of the transform**: one integration by parts. -/
theorem lap_tipT_decay (hT : Continuous T) (hb : ExpBdd T C (-3)) {ξ : ℂ} (hξ : -3 < ξ.im) :
    ‖ξ‖ * ‖lap (tipT ζ₁ T) ξ‖
      ≤ (C + ‖(ζ₁ : ℂ) - I‖ * (C / 3)) / 3
        + (|ζ₁| * ((C + ‖(ζ₁ : ℂ) - I‖ * (C / 3)) / 3) + (C + ‖(ζ₁ : ℂ) - I‖ * (C / 3)))
          / (ξ.im + 3) := by
  set C2 : ℝ := C + ‖(ζ₁ : ℂ) - I‖ * (C / 3) with hC2
  have hC0 : 0 ≤ C := hb.nonneg
  have hC2' : 0 ≤ C2 := by positivity
  have h2c := tipT2_continuous (ζ₁ := ζ₁) hT
  have h2b := tipT2_expBdd (ζ₁ := ζ₁) hT hb
  have hPb := tipT_expBdd (ζ₁ := ζ₁) hT hb
  have hPc := tipT_continuous (ζ₁ := ζ₁) hT
  set C' : ℝ := |ζ₁| * (C2 / 3) + C2 with hC'
  have hd : ∀ u, HasDerivAt (tipT ζ₁ T)
      (-(I * (-(ζ₁ : ℂ))) * tipT ζ₁ T u - I * tipT2 ζ₁ T u) u := fun u =>
    tailJ_hasDerivAt h2c _ u
  have hd'c : Continuous fun u => -(I * (-(ζ₁ : ℂ))) * tipT ζ₁ T u - I * tipT2 ζ₁ T u :=
    (continuous_const.mul hPc).sub (continuous_const.mul h2c)
  have hd'b : ExpBdd (fun u => -(I * (-(ζ₁ : ℂ))) * tipT ζ₁ T u - I * tipT2 ζ₁ T u) C' (-3) := by
    intro u hu
    have a1 := hPb u hu
    have a2 := h2b u hu
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_neg, Complex.norm_I, one_mul, one_mul,
      Complex.norm_real, Real.norm_eq_abs, hC', add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left a1 (abs_nonneg _)) a2
  have hC'0 : 0 ≤ C' := by positivity
  have hle : C2 / 3 ≤ C' := by
    rw [hC']; nlinarith [mul_nonneg (abs_nonneg ζ₁) (by positivity : (0 : ℝ) ≤ C2 / 3)]
  have key := lap_deriv hd hd'c (hPb.mono_const hle) hd'b hξ
  have h0 : ‖tipT ζ₁ T 0‖ ≤ C2 / 3 := by
    have := hPb 0 le_rfl
    simpa using this
  have hl := lap_norm_le hd'b hξ
  have e : ‖ξ‖ * ‖lap (tipT ζ₁ T) ξ‖ = ‖I * ξ * lap (tipT ζ₁ T) ξ‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  rw [e, key]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  have : ξ.im - -3 = ξ.im + 3 := by ring
  rw [this] at hl
  exact add_le_add h0 hl

end

end LatticeFracture

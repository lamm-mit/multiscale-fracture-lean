/-
# Line calculus for the forced viscous chain

Generic tools on a line `Im ξ = y`: the second difference under the inverse transform, Fourier
inversion for functions with different exponential rates on the two half lines, and the
inverse transform of `lap g / (iξ)` (a tail primitive of `g`, frozen behind the origin).
-/
import LatticeFracture.WienerHopf.ViscWT
import LatticeFracture.WienerHopf.WakeInv

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The second difference under the inverse transform. -/
theorem invT_m {G : ℂ → ℂ} {y C : ℝ} (h : LineBdd G y C) (η : ℝ) :
    invT (fun ξ => (2 * (1 - Complex.cos ξ)) * G ξ) y η
      = 2 * invT G y η - invT G y (η + 1) - invT G y (η + -1) := by
  have hp := (h.mul_cexp 1).const_mul (-1)
  have hm := (h.mul_cexp (-1)).const_mul (-1)
  have h2 := h.const_mul 2
  rw [invT_shift G y η 1, invT_shift G y η (-1)]
  have e : ∀ x : ℝ, (fun ξ => (2 * (1 - Complex.cos ξ)) * G ξ) (x + y * I)
      = (fun ξ => (2 : ℂ) * G ξ + ((-1 : ℂ) * (G ξ * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
          + (-1 : ℂ) * (G ξ * cexp (-(I * ξ * ((-1 : ℝ) : ℂ)))))) (x + y * I) := by
    intro x
    beta_reduce
    have a : cexp (-(I * ((x : ℂ) + y * I) * ((1 : ℝ) : ℂ))) = cexp (-((x : ℂ) + y * I) * I) := by
      congr 1; push_cast; ring
    have b : cexp (-(I * ((x : ℂ) + y * I) * ((-1 : ℝ) : ℂ))) = cexp (((x : ℂ) + y * I) * I) := by
      congr 1; push_cast; ring
    rw [a, b, Complex.cos]
    ring
  rw [invT_congr (G₁ := fun ξ => (2 * (1 - Complex.cos ξ)) * G ξ)
      (G₂ := fun ξ => (2 : ℂ) * G ξ + ((-1 : ℂ) * (G ξ * cexp (-(I * ξ * ((1 : ℝ) : ℂ))))
          + (-1 : ℂ) * (G ξ * cexp (-(I * ξ * ((-1 : ℝ) : ℂ)))))) e η,
    invT_add h2 (hp.add hm) η, invT_add hp hm η, invT_const_mul,
    invT_const_mul, invT_const_mul]
  ring

theorem LineBdd.m_mul {G : ℂ → ℂ} {y C : ℝ} (h : LineBdd G y C) :
    ∃ C' : ℝ, LineBdd (fun ξ => (2 * (1 - Complex.cos ξ)) * G ξ) y C' := by
  have hp := (h.mul_cexp 1).const_mul (-1)
  have hm := (h.mul_cexp (-1)).const_mul (-1)
  have h2 := h.const_mul 2
  refine ⟨_, ((h2.add (hp.add hm))).congr fun x => ?_⟩
  beta_reduce
  have a : cexp (-(I * ((x : ℂ) + y * I) * ((1 : ℝ) : ℂ))) = cexp (-((x : ℂ) + y * I) * I) := by
    congr 1; push_cast; ring
  have b : cexp (-(I * ((x : ℂ) + y * I) * ((-1 : ℝ) : ℂ))) = cexp (((x : ℂ) + y * I) * I) := by
    congr 1; push_cast; ring
  rw [a, b, Complex.cos]
  ring

theorem LineBdd.div_I {G : ℂ → ℂ} {y C : ℝ} (h : LineBdd G y C) (hy : y ≠ 0) :
    LineBdd (fun ξ => G ξ / (I * ξ)) y (C / |y|) := by
  have hne : ∀ x : ℝ, I * ((x : ℂ) + y * I) ≠ 0 := fun x =>
    mul_ne_zero I_ne_zero (ne_zero_of_im (by rw [line_im]; exact hy))
  refine ⟨h.cont.div (by fun_prop) hne, fun x => ?_⟩
  have hy' : 0 < |y| := abs_pos.mpr hy
  have hr : |y| ≤ ‖(x : ℂ) + y * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + y * I)
    rwa [line_im] at this
  have hC := h.nonneg
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, div_right_comm]
  exact div_le_div₀ (div_nonneg hC (by positivity)) (h.bdd x) hy' hr

theorem norm_add_I_sq_ge (x : ℝ) {y : ℝ} (hy : -(1 / 2) ≤ y) :
    (1 + x ^ 2) / 4 ≤ ‖(x : ℂ) + y * I + I‖ ^ 2 := by
  have hre : ((x : ℂ) + y * I + I).re = x := by simp
  have him : ((x : ℂ) + y * I + I).im = y + 1 := by simp
  rw [norm_sq_eq, hre, him]
  nlinarith [sq_nonneg x, mul_nonneg (by linarith : (0 : ℝ) ≤ y + 1 / 2) (by linarith : (0 : ℝ) ≤ y + 3 / 2)]

/-- `P / (iξ)` on a line below the real axis, for `P` of size `1/|ξ + i|`. -/
theorem lineBdd_plus_div {P : ℂ → ℂ} {y Cp : ℝ} (hy1 : -(1 / 2) ≤ y) (hy0 : y < 0)
    (hCp : 0 ≤ Cp) (hd : ∀ ξ : ℂ, ξ.im = y → DifferentiableAt ℂ P ξ)
    (hb : ∀ ξ : ℂ, ξ.im = y → ‖P ξ‖ ≤ Cp / ‖ξ + I‖) :
    LineBdd (fun ξ => P ξ / (I * ξ)) y (4 * Cp * (1 + 1 / |y|)) := by
  have hne : ∀ x : ℝ, I * ((x : ℂ) + y * I) ≠ 0 := fun x =>
    mul_ne_zero I_ne_zero (ne_zero_of_im (by rw [line_im]; exact hy0.ne))
  refine ⟨(line_continuous hd).div (by fun_prop) hne, fun x => ?_⟩
  have hy' : 0 < |y| := abs_pos.mpr hy0.ne
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (x : ℂ) + y * I := ⟨_, rfl⟩
  rw [← hζ]
  have him : ζ.im = y := by rw [hζ]; exact line_im x y
  have hr : |y| ≤ ‖ζ‖ := by
    have := Complex.abs_im_le_norm ζ
    rwa [him] at this
  have hr0 : 0 < ‖ζ‖ := lt_of_lt_of_le hy' hr
  have hn : 1 / 2 ≤ ‖ζ + I‖ := half_le_norm_add_I (by rw [him]; exact hy1)
  have hn0 : 0 < ‖ζ + I‖ := by linarith
  have hsq := norm_add_I_sq_ge x hy1
  rw [← hζ] at hsq
  have hP := hb ζ him
  rw [le_div_iff₀ hn0] at hP
  have hnr : ‖ζ + I‖ ≤ ‖ζ‖ * (1 + 1 / |y|) := by
    have h1 := norm_add_le ζ I
    rw [Complex.norm_I] at h1
    have h2 : 1 ≤ ‖ζ‖ / |y| := (one_le_div hy').mpr hr
    have h3 : ‖ζ‖ * (1 + 1 / |y|) = ‖ζ‖ + ‖ζ‖ / |y| := by ring
    linarith
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, div_le_div_iff₀ hr0 (by positivity)]
  have hq : 0 ≤ 1 + 1 / |y| := by positivity
  calc ‖P ζ‖ * (1 + x ^ 2) ≤ ‖P ζ‖ * (4 * ‖ζ + I‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = 4 * (‖P ζ‖ * ‖ζ + I‖) * ‖ζ + I‖ := by ring
    _ ≤ 4 * Cp * (‖ζ‖ * (1 + 1 / |y|)) :=
        mul_le_mul (by linarith) hnr hn0.le (by positivity)
    _ = 4 * Cp * (1 + 1 / |y|) * ‖ζ‖ := by ring

theorem norm_add_I_mul_sub_I_ge {ξ : ℂ} (h : |ξ.im| ≤ 1 / 2) :
    (1 + ξ.re ^ 2) / 4 ≤ ‖ξ + I‖ * ‖ξ - I‖ := by
  have e : (ξ + I) * (ξ - I) = ξ ^ 2 + 1 := by linear_combination (-1 : ℂ) * I_mul_I
  have hre : (ξ ^ 2 + 1).re = ξ.re ^ 2 - ξ.im ^ 2 + 1 := by
    simp [sq, Complex.mul_re]
  have h1 := Complex.abs_re_le_norm (ξ ^ 2 + 1)
  rw [hre] at h1
  rw [← norm_mul, e]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have h2 : ξ.im ^ 2 ≤ 1 / 4 := by nlinarith
  have h3 := le_abs_self (ξ.re ^ 2 - ξ.im ^ 2 + 1)
  nlinarith [sq_nonneg ξ.re]

/-! ### Two-sided transforms -/

theorem integrable_of_two_sided {F : ℝ → ℂ} (hp : IntegrableOn F (Ioi 0))
    (hm : IntegrableOn (fun s => F (-s)) (Ioi 0)) : Integrable F := by
  have int_Iic : IntegrableOn F (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hm
  have := int_Iic.union hp
  rwa [Iic_union_Ioi, integrableOn_univ] at this

theorem two_sided_integrable {G : ℝ → ℂ} {C₁ C₂ a a' : ℝ} (hG : Measurable G)
    (h1 : ExpBdd G C₁ a) (h2 : ExpBdd (fun s => G (-s)) C₂ a') {ξ : ℂ} (hξ : a < ξ.im)
    (hξ' : a' < -ξ.im) : Integrable fun s : ℝ => G s * cexp (I * ξ * s) := by
  refine integrable_of_two_sided (lap_integrableOn_meas hG h1 hξ) ?_
  have hG' : Measurable fun s : ℝ => G (-s) := hG.comp measurable_neg
  have := lap_integrableOn_meas hG' h2 (ξ := -ξ) (by rwa [neg_im])
  refine this.congr (Eventually.of_forall fun s => ?_)
  show G (-s) * cexp (I * -ξ * (s : ℂ)) = G (-s) * cexp (I * ξ * ((-s : ℝ) : ℂ))
  congr 2; push_cast; ring

theorem two_sided_transform {G : ℝ → ℂ} {C₁ C₂ a a' : ℝ} (hG : Measurable G)
    (h1 : ExpBdd G C₁ a) (h2 : ExpBdd (fun s => G (-s)) C₂ a') {ξ : ℂ} (hξ : a < ξ.im)
    (hξ' : a' < -ξ.im) :
    (∫ s : ℝ, G s * cexp (I * ξ * s)) = lap (fun s => G (-s)) (-ξ) + lap G ξ := by
  have hi : Integrable fun s : ℝ => (if s ≤ 0 then G s else G s) * cexp (I * ξ * s) := by
    simpa using two_sided_integrable hG h1 h2 hξ hξ'
  have := piecewise_transform (Fm := G) (Fp := G) hi
  simpa [lap] using this

/-- Fourier inversion on a line for a function with exponential bounds on the two half lines. -/
theorem two_sided_inversion {G : ℝ → ℂ} {T : ℂ → ℂ} {C₁ C₂ a a' y C : ℝ} (hGc : Continuous G)
    (h1 : ExpBdd G C₁ a) (h2 : ExpBdd (fun s => G (-s)) C₂ a') (hy : a < y) (hy' : a' < -y)
    (hT : ∀ x : ℝ, T (x + y * I)
      = lap (fun s => G (-s)) (-((x : ℂ) + y * I)) + lap G (x + y * I))
    (hTb : LineBdd T y C) (η : ℝ) : G η = invT T y η := by
  refine line_inversion hGc ?_ (fun x => ?_) hTb η
  · have := two_sided_integrable hGc.measurable h1 h2 (ξ := (y : ℂ) * I)
      (by simpa using hy) (by simpa using hy')
    refine this.congr (Eventually.of_forall fun s => ?_)
    show G s * cexp (I * ((y : ℂ) * I) * s) = G s * cexp (-((y : ℂ) * s))
    congr 2; linear_combination ((y : ℂ) * s) * I_mul_I
  · rw [hT x]
    exact (two_sided_transform hGc.measurable h1 h2 (by rw [line_im]; exact hy)
      (by rw [line_im]; exact hy')).symm

theorem lap_const (a : ℂ) {ζ : ℂ} (hζ : 0 < ζ.im) : I * ζ * lap (fun _ => a) ζ = -a := by
  have hb : ExpBdd (fun _ : ℝ => a) ‖a‖ 0 := fun s _ => by simp
  have hb' : ExpBdd (fun _ : ℝ => (0 : ℂ)) ‖a‖ 0 := fun s _ => by simp
  have := lap_deriv (f := fun _ => a) (f' := fun _ => 0) (fun s => hasDerivAt_const s a)
    continuous_const hb hb' hζ
  have z : lap (fun _ : ℝ => (0 : ℂ)) ζ = 0 := by simp [lap]
  rw [z] at this
  simpa using this

/-! ### The tail primitive -/

/-- `∫_s^∞ g` for `s ≥ 0`, continued as a primitive of `-g`. -/
noncomputable def tailP (g : ℝ → ℂ) (s : ℝ) : ℂ :=
  (∫ t in Ioi (0 : ℝ), g t) - ∫ t in (0 : ℝ)..s, g t

theorem tailP_hasDerivAt {g : ℝ → ℂ} (hg : Continuous g) (s : ℝ) :
    HasDerivAt (tailP g) (-g s) s := by
  have := (hg.integral_hasStrictDerivAt 0 s).hasDerivAt
  exact this.const_sub _

theorem tailP_continuous {g : ℝ → ℂ} (hg : Continuous g) : Continuous (tailP g) :=
  continuous_iff_continuousAt.mpr fun s => (tailP_hasDerivAt hg s).continuousAt

theorem tailP_expBdd {g : ℝ → ℂ} {K : ℝ} (hg : Continuous g) (hb : ExpBdd g K (-1)) :
    ExpBdd (tailP g) K (-1) := by
  intro s hs
  have hi0 : IntegrableOn g (Ioi 0) := by
    have := lap_integrableOn hg hb (ξ := 0) (by simp)
    simpa using this
  have e : tailP g s = ∫ t in Ioi s, g t := by
    unfold tailP
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hi0 hs]; ring
  rw [e]
  have hgi : IntegrableOn (fun t : ℝ => K * Real.exp (-1 * t)) (Ioi s) :=
    (exp_neg_integrableOn_Ioi s one_pos).const_mul K
  have h1 : ‖∫ t in Ioi s, g t‖ ≤ ∫ t in Ioi s, K * Real.exp (-1 * t) := by
    refine norm_integral_le_of_norm_le hgi ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => hb t (hs.trans (le_of_lt ht)))
  have h2 : ∫ t in Ioi s, K * Real.exp (-1 * t) = K * Real.exp (-1 * s) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num) s]
    ring
  linarith

/-- The inverse transform of `lap g / (iξ)` on a line below the real axis. -/
theorem tailP_inversion {g : ℝ → ℂ} {K y C : ℝ} (hg : Continuous g) (hb : ExpBdd g K (-1))
    (hy1 : -1 < y) (hy0 : y < 0) (hTb : LineBdd (fun ξ => lap g ξ / (I * ξ)) y C) (η : ℝ) :
    tailP g (max η 0) = invT (fun ξ => lap g ξ / (I * ξ)) y η := by
  have hc : Continuous fun s : ℝ => tailP g (max s 0) :=
    (tailP_continuous hg).comp (continuous_id.max continuous_const)
  have e1 : ExpBdd (fun s : ℝ => tailP g (max s 0)) K (-1) := fun s hs => by
    beta_reduce; rw [max_eq_left hs]; exact tailP_expBdd hg hb s hs
  have e2 : ExpBdd (fun s : ℝ => tailP g (max (-s) 0)) ‖tailP g 0‖ 0 := fun s hs => by
    beta_reduce; rw [max_eq_right (by linarith)]; simp
  refine two_sided_inversion (G := fun s => tailP g (max s 0)) hc e1 e2 hy1 (by linarith)
    (fun x => ?_) hTb η
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (x : ℂ) + y * I := ⟨_, rfl⟩
  beta_reduce
  rw [← hζ]
  have him : ζ.im = y := by rw [hζ]; exact line_im x y
  have hζ0 : ζ ≠ 0 := ne_zero_of_im (by rw [him]; exact hy0.ne)
  have l1 : lap (fun s : ℝ => tailP g (max (-s) 0)) (-ζ) = lap (fun _ => tailP g 0) (-ζ) := by
    unfold lap
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    beta_reduce
    rw [max_eq_right (by linarith [show (0 : ℝ) < s from hs])]
  have l2 : lap (fun s : ℝ => tailP g (max s 0)) ζ = lap (tailP g) ζ := by
    unfold lap
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    beta_reduce
    rw [max_eq_left (le_of_lt (show (0 : ℝ) < s from hs))]
  have c1 := lap_const (tailP g 0) (ζ := -ζ) (by rw [neg_im, him]; linarith)
  have hb' : ExpBdd (fun s => -g s) K (-1) := fun s hs => by rw [norm_neg]; exact hb s hs
  have c2 := lap_deriv (f := tailP g) (f' := fun s => -g s) (tailP_hasDerivAt hg) hg.neg
    (tailP_expBdd hg hb) hb' (ξ := ζ) (by rw [him]; exact hy1)
  have c3 : lap (fun s => -g s) ζ = -lap g ζ := by simp [lap, integral_neg]
  rw [c3] at c2
  rw [l1, l2]
  have hI : I * ζ ≠ 0 := mul_ne_zero I_ne_zero hζ0
  rw [div_eq_iff hI]
  linear_combination c1 - c2

end LatticeFracture

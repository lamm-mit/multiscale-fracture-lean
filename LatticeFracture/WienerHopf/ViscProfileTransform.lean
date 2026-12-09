/-
# The transform of the viscous profile ahead of the tip

For the profile `UcF` built from Wiener–Hopf data, the one-sided transform over the bonded
side is the function `Up` it was built from:

  `∫₀^∞ UcF(η) e^{i x η} dη = Up(x)`   for real `x`.

Proof: `w = invT (Up/(iξ))` is the integral of the profile from `η` to `∞` for `η ≥ 0` and a
constant for `η ≤ 0`; Fourier inversion on a line just below the real axis gives the
transform of `w`, an integration by parts gives the transform of the profile, and
continuity carries the identity to the real axis.
-/
import LatticeFracture.WienerHopf.ViscSolutionEq
import LatticeFracture.WienerHopf.WakeInv
import LatticeFracture.WienerHopf.PosDef

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

section

variable {k b kp c σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : ViscWH k b kp c σ B Lp Lm)
include W

theorem ViscWH.GV_bound {τ : ℝ} (hτ : 0 < τ) {ξ : ℂ} (h1 : -(σ / 2) ≤ ξ.im) (h2 : ξ.im ≤ -τ) :
    ‖Up Lp ξ / (I * ξ)‖ ≤ (Real.exp B * Real.exp B * (4 / τ + 2)) / (1 + ξ.re ^ 2) := by
  have hσ := W.hσ
  have hσh := W.hσh
  have hUp := W.Up_bdd h1
  obtain ⟨Cu, hCu⟩ : ∃ Cu : ℝ, Cu = Real.exp B * Real.exp B := ⟨_, rfl⟩
  rw [← hCu] at hUp ⊢
  have hCu0 : 0 < Cu := by rw [hCu]; positivity
  have hhalf : 1 / 2 ≤ ‖ξ + I‖ := half_le_norm_add_I (by linarith)
  have hxI : |ξ.re| ≤ ‖ξ + I‖ := abs_re_le_norm_add_I ξ
  have hxn : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
  have hn : τ ≤ ‖ξ‖ := by
    have h3 := Complex.abs_im_le_norm ξ
    have h4 : τ ≤ |ξ.im| := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  have hn0 : 0 < ‖ξ‖ := by linarith
  have hprod : (1 + ξ.re ^ 2) ≤ (4 / τ + 2) * (‖ξ + I‖ * ‖ξ‖) := by
    have h6 : 0 ≤ 4 / τ := by positivity
    have hP : 0 ≤ ‖ξ + I‖ * ‖ξ‖ := by positivity
    rcases le_total |ξ.re| 1 with h | h
    · have hx2 : ξ.re ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ξ.re]
      have h5 : 1 / 2 * τ ≤ ‖ξ + I‖ * ‖ξ‖ := mul_le_mul hhalf hn hτ.le (by positivity)
      have h7 : 4 / τ * (1 / 2 * τ) = 2 := by
        calc 4 / τ * (1 / 2 * τ) = 2 * (τ / τ) := by ring
          _ = 2 := by rw [div_self hτ.ne', mul_one]
      have h8 := mul_le_mul_of_nonneg_left h5 h6
      nlinarith
    · have hx2 : ξ.re ^ 2 ≤ ‖ξ + I‖ * ‖ξ‖ := by
        rw [← sq_abs, sq]
        exact mul_le_mul hxI hxn (abs_nonneg _) (by positivity)
      have hx1 : 1 ≤ ξ.re ^ 2 := by rw [← sq_abs]; nlinarith
      have h8 : 0 ≤ 4 / τ * (‖ξ + I‖ * ‖ξ‖) := by positivity
      nlinarith
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, div_le_div_iff₀ hn0 (by positivity)]
  have h1' : ‖Up Lp ξ‖ * ‖ξ + I‖ ≤ Cu := by
    rw [← le_div_iff₀ (by linarith)]; exact hUp
  calc ‖Up Lp ξ‖ * (1 + ξ.re ^ 2)
      ≤ ‖Up Lp ξ‖ * ((4 / τ + 2) * (‖ξ + I‖ * ‖ξ‖)) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = (‖Up Lp ξ‖ * ‖ξ + I‖) * ((4 / τ + 2) * ‖ξ‖) := by ring
    _ ≤ Cu * ((4 / τ + 2) * ‖ξ‖) := mul_le_mul_of_nonneg_right h1' (by positivity)
    _ = Cu * (4 / τ + 2) * ‖ξ‖ := by ring

theorem ViscWH.GV_diff {ξ : ℂ} (h1 : -σ < ξ.im) (h0 : ξ.im ≠ 0) :
    DifferentiableAt ℂ (fun ξ => Up Lp ξ / (I * ξ)) ξ :=
  (W.Up_differentiableAt h1).div (by fun_prop) (mul_ne_zero I_ne_zero (ne_zero_of_im h0))

theorem ViscWH.lineBdd_GV {y : ℝ} (hy1 : -(σ / 4) < y) (hy0 : y < 0) :
    LineBdd (fun ξ => Up Lp ξ / (I * ξ)) y (Real.exp B * Real.exp B * (4 / (-y) + 2)) := by
  have hσ := W.hσ
  refine ⟨line_continuous fun ξ hξ => W.GV_diff (by rw [hξ]; linarith) (by rw [hξ]; exact hy0.ne),
    fun x => ?_⟩
  have := W.GV_bound (τ := -y) (by linarith) (ξ := (x : ℂ) + y * I) (by rw [line_im]; linarith)
    (by rw [line_im]; linarith)
  rwa [line_re] at this

set_option maxHeartbeats 1000000 in
theorem ViscWH.wV_shift {y : ℝ} (hy1 : -(σ / 4) < y) (hy0 : y < 0) (η : ℝ) :
    invT (fun ξ => Up Lp ξ / (I * ξ)) y η = invT (fun ξ => Up Lp ξ / (I * ξ)) (-(σ / 4)) η := by
  have hσ := W.hσ
  rw [invT_eq_lineInt, invT_eq_lineInt]
  refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
  symm
  refine lineInt_eq (K := Real.exp B * Real.exp B * (4 / (-y) + 2) * Real.exp (σ / 4 * |η|))
    hy1.le (fun ξ h1 h2 => ?_) (fun ξ h1 h2 => ?_)
  · exact (W.GV_diff (by linarith) (by linarith)).mul (by fun_prop)
  · rw [norm_mul, norm_cexp_neg_I_mul, mul_div_right_comm]
    refine mul_le_mul (W.GV_bound (τ := -y) (by linarith) (by linarith) (by linarith))
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
      (div_nonneg (mul_nonneg (by positivity)
        (by have : 0 < -y := by linarith
            positivity)) (by positivity))
    have h3 : |ξ.im| ≤ σ / 4 := by rw [abs_le]; constructor <;> linarith
    calc ξ.im * η ≤ |ξ.im * η| := le_abs_self _
      _ = |ξ.im| * |η| := abs_mul _ _
      _ ≤ σ / 4 * |η| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

set_option maxHeartbeats 1600000 in
/-- The identity on a line just below the real axis. -/
theorem ViscWH.lap_UcV_line {y : ℝ} (hy1 : -(σ / 4) < y) (hy0 : y < 0) (x : ℝ) :
    lap (UcV k b kp c σ Lp) ((x : ℂ) + y * I) = Up Lp ((x : ℂ) + y * I) := by
  have hσ := W.hσ
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (x : ℂ) + y * I := ⟨_, rfl⟩
  have hζim : ζ.im = y := by rw [hζ]; exact line_im x y
  have hζ0 : ζ ≠ 0 := ne_zero_of_im (by rw [hζim]; exact hy0.ne)
  rw [← hζ]
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun ξ => Up Lp ξ / (I * ξ) := ⟨_, rfl⟩
  obtain ⟨wF, hwF⟩ : ∃ wF : ℝ → ℂ, wF = fun η => invT G (-(σ / 4)) η := ⟨_, rfl⟩
  have hb := W.lineBdd_Up
  rw [← hG] at hb
  have hwc : Continuous wF := by rw [hwF]; exact invT_continuous hb
  obtain ⟨Cd, hd⟩ := W.decay
  have hCd0 : 0 ≤ Cd := by
    have := (norm_nonneg _).trans (hd 0).1
    simpa using this
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = 16 * (Real.exp B * Real.exp B) / σ / 2 := ⟨_, rfl⟩
  have hCw0 : 0 ≤ Cw := by rw [hCw]; positivity
  have hwb : ∀ η : ℝ, ‖wF η‖ ≤ Cw * Real.exp (-(σ / 4) * η) := by
    intro η; rw [hwF, hCw]; exact invT_norm_le hb η
  obtain ⟨V0, hV0⟩ : ∃ V0 : ℂ, V0 = V0F σ Lp := ⟨_, rfl⟩
  have hweq : ∀ η : ℝ, wF η = V0 - VcF σ Lp η := by
    intro η
    have := W.VcF_eq η
    rw [← hG] at this
    rw [hwF, hV0, this]; ring
  have hwneg : ∀ η : ℝ, η ≤ 0 → wF η = V0 := by
    intro η hη; rw [hweq, W.VcF_nonpos hη, sub_zero]
  have hwpos : ∀ η : ℝ, 0 ≤ η →
      wF η = V0 - (JcV k b kp c σ Lp η - JcV k b kp c σ Lp 0) := by
    intro η hη; rw [hweq, W.VcF_nonneg hη]
  -- Fourier inversion on the line
  have hLy := W.lineBdd_GV hy1 hy0
  rw [← hG] at hLy
  have hwy : ∀ s : ℝ, invT G y s = wF s := by
    intro s
    have := W.wV_shift hy1 hy0 s
    rw [← hG] at this
    rw [this, hwF]
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℂ, g = fun s : ℝ => cexp (-((y : ℂ) * s)) * wF s := ⟨_, rfl⟩
  have hg : ∀ s : ℝ, g s = 1 / (2 * Real.pi) * ∫ t : ℝ, G (t + y * I) * cexp (-(I * t * s)) := by
    intro s
    rw [hgdef]
    beta_reduce
    rw [← hwy]
    unfold invT
    have e : (∫ t : ℝ, G (t + y * I) * cexp (-(I * (t + y * I) * s)))
        = cexp ((y : ℂ) * s) * ∫ t : ℝ, G (t + y * I) * cexp (-(I * t * s)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      beta_reduce
      have : -(I * ((t : ℂ) + y * I) * s) = (y : ℂ) * s + -(I * t * s) := by
        linear_combination (-((y : ℂ) * s)) * I_mul_I
      rw [this, Complex.exp_add]; ring
    rw [e]
    have h1 : cexp (-((y : ℂ) * s)) * cexp ((y : ℂ) * s) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, G (t + y * I) * cexp (-(I * t * s))) * h1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (-y) (σ / 4 + y) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min (by linarith) (by linarith)
  have hρ1 : ρ ≤ -y := by rw [hρ]; exact min_le_left _ _
  have hρ2 : ρ ≤ σ / 4 + y := by rw [hρ]; exact min_le_right _ _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Cw + ‖V0‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hgc : Continuous g := by rw [hgdef]; exact (by fun_prop : Continuous fun s : ℝ => cexp (-((y : ℂ) * s))).mul hwc
  have hgb : ∀ s : ℝ, ‖g s‖ ≤ M * Real.exp (-ρ * |s|) := by
    intro s
    rw [hgdef]
    beta_reduce
    have hn : ‖cexp (-((y : ℂ) * s))‖ = Real.exp (-(y * s)) := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, hn]
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      have h1 := hwb s
      have h2 : Real.exp (-(y * s)) * (Cw * Real.exp (-(σ / 4) * s))
          = Cw * Real.exp (-(σ / 4 + y) * s) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have h3 : Real.exp (-(σ / 4 + y) * s) ≤ Real.exp (-ρ * s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc Real.exp (-(y * s)) * ‖wF s‖
          ≤ Real.exp (-(y * s)) * (Cw * Real.exp (-(σ / 4) * s)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        _ = Cw * Real.exp (-(σ / 4 + y) * s) := h2
        _ ≤ Cw * Real.exp (-ρ * s) := mul_le_mul_of_nonneg_left h3 hCw0
        _ ≤ M * Real.exp (-ρ * s) :=
            mul_le_mul_of_nonneg_right (by rw [hM]; linarith [norm_nonneg V0]) (Real.exp_nonneg _)
    · rw [abs_of_nonpos hs, hwneg s hs]
      have h3 : Real.exp (-(y * s)) ≤ Real.exp (-ρ * -s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc Real.exp (-(y * s)) * ‖V0‖ ≤ Real.exp (-ρ * -s) * ‖V0‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ ≤ M * Real.exp (-ρ * -s) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (Real.exp_nonneg _)
  have hgi : Integrable g := by
    have hI := integrable_even_ext (u := fun s => M * Real.exp (-ρ * s)) (C := M) (δ := ρ)
      (by fun_prop) hρ0 (fun s _ => by
        rw [abs_of_nonneg (by positivity)])
    refine hI.norm.mono' hgc.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hgb s
  have hF := fourier_inversion (f := fun t : ℝ => G (t + y * I)) (g := g) hLy.cont
    hLy.integrable_self hg hgi x
  beta_reduce at hF
  have hexp : ∀ s : ℝ, g s * cexp (I * x * s) = wF s * cexp (I * ζ * s) := by
    intro s
    rw [hgdef, hζ]
    beta_reduce
    have : I * ((x : ℂ) + y * I) * s = -((y : ℂ) * s) + I * x * s := by
      linear_combination ((y : ℂ) * s) * I_mul_I
    rw [this, Complex.exp_add]; ring
  have hfull : G ζ = ∫ s : ℝ, wF s * cexp (I * ζ * s) := by
    rw [hζ, hF]
    exact integral_congr_ae (Eventually.of_forall fun s => by rw [← hζ]; exact hexp s)
  have hint : Integrable fun s : ℝ => wF s * cexp (I * ζ * s) := by
    have h1 : Integrable fun s : ℝ => g s * cexp (I * x * s) := by
      refine hgi.norm.mono' (hgc.mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun s => ?_)
      rw [norm_mul]
      have : ‖cexp (I * x * s)‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [this, mul_one]
    exact h1.congr (Eventually.of_forall hexp)
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn
    hint.integrableOn
  have hIic : (∫ s in Iic (0 : ℝ), wF s * cexp (I * ζ * s)) = V0 * (I / (-ζ)) := by
    have h1 : (∫ s in Iic (0 : ℝ), wF s * cexp (I * ζ * s))
        = ∫ s in Iic (0 : ℝ), V0 * cexp (I * ζ * s) :=
      setIntegral_congr_fun measurableSet_Iic fun s hs => by
        beta_reduce; rw [hwneg s hs]
    rw [h1, integral_const_mul]
    congr 1
    have h2 := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ => cexp (I * ζ * s))
    rw [neg_zero] at h2
    rw [← h2, ← integral_cexp_Ioi (ζ := -ζ) (by rw [neg_im, hζim]; linarith)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    beta_reduce
    congr 1; push_cast; ring
  have hsum : G ζ = V0 * (I / (-ζ)) + lap wF ζ := by
    rw [hfull, ← hsplit, hIic]; rfl
  -- integration by parts
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ,
      f = fun s => V0 - (JcV k b kp c σ Lp s - JcV k b kp c σ Lp 0) := ⟨_, rfl⟩
  have hfd : ∀ s : ℝ, HasDerivAt f (-UcV k b kp c σ Lp s) s := by
    intro s
    rw [hf]
    exact ((W.JcV_hasDerivAt s).sub_const _).const_sub _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Cw + Cd := ⟨_, rfl⟩
  have ebf : ExpBdd f C (-(σ / 4)) := by
    intro s hs
    have : f s = wF s := by rw [hf]; exact (hwpos s hs).symm
    rw [this]
    exact (hwb s).trans (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (Real.exp_nonneg _))
  have ebf' : ExpBdd (fun s => -UcV k b kp c σ Lp s) C (-(σ / 4)) := by
    intro s hs
    rw [norm_neg]
    exact (hd s).1.trans (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (Real.exp_nonneg _))
  have hld := lap_deriv hfd W.UcV_continuous.neg ebf ebf' (ξ := ζ) (by rw [hζim]; exact hy1)
  have hl1 : lap f ζ = lap wF ζ := by
    unfold lap
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    beta_reduce
    rw [hf]
    beta_reduce
    rw [← hwpos s (le_of_lt hs)]
  have hl2 : lap (fun s => -UcV k b kp c σ Lp s) ζ = -lap (UcV k b kp c σ Lp) ζ := by
    unfold lap
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce; ring
  have hf0 : f 0 = V0 := by rw [hf]; simp
  rw [hl1, hl2, hf0] at hld
  have hGz : I * ζ * G ζ = Up Lp ζ := by
    rw [hG]; beta_reduce
    rw [mul_div_cancel₀ _ (mul_ne_zero I_ne_zero hζ0)]
  have hI : I * ζ * (I / (-ζ)) = 1 := by
    field_simp
    rw [I_sq]; ring
  linear_combination (-1 : ℂ) * hld - (I * ζ) * hsum + hGz - V0 * hI

/-- **The transform of the profile ahead of the tip is `Up`**, on the real axis. -/
theorem ViscWH.lap_UcV_real (x : ℝ) : lap (UcV k b kp c σ Lp) x = Up Lp x := by
  have hσ := W.hσ
  obtain ⟨Cd, hd⟩ := W.decay
  have eb : ExpBdd (UcV k b kp c σ Lp) Cd (-(σ / 4)) := fun s _ => (hd s).1
  have hc1 : ContinuousAt (lap (UcV k b kp c σ Lp)) (x : ℂ) :=
    (lap_differentiableAt W.UcV_continuous eb (by simp only [ofReal_im]; linarith)).continuousAt
  have hc2 : ContinuousAt (Up Lp) (x : ℂ) :=
    (W.Up_differentiableAt (by simp only [ofReal_im]; linarith)).continuousAt
  have hz : Tendsto (fun n : ℕ => (x : ℂ) + ((-(σ / 8) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * I)
      atTop (𝓝 (x : ℂ)) := by
    have hcont : Continuous fun t : ℝ => (x : ℂ) + ((-(σ / 8) * t : ℝ) : ℂ) * I := by fun_prop
    have h := (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : (x : ℂ) + ((-(σ / 8) * 0 : ℝ) : ℂ) * I = x := by simp
    rw [h0] at h
    exact h
  have h1 := hc1.tendsto.comp hz
  have h2 := hc2.tendsto.comp hz
  have heq : ∀ n : ℕ, (lap (UcV k b kp c σ Lp) ∘ fun n : ℕ =>
      (x : ℂ) + ((-(σ / 8) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * I) n
      = (Up Lp ∘ fun n : ℕ => (x : ℂ) + ((-(σ / 8) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * I) n := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hn]; linarith
    have h4 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact W.lap_UcV_line (by nlinarith) (by nlinarith) x
  exact tendsto_nhds_unique h1 (h2.congr fun n => (heq n).symm)

end

end LatticeFracture

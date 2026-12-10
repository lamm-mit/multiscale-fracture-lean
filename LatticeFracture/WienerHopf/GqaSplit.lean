/-
# The plus part of the scaled force: pole term and a regular rest

The scaled force `ℓ = F · RMq` of the stiff solver (`QSolver`, `UndData`) is
`gF / (ξ² + 1)` with `gF = F / (H4 (ξ - i) e^{L₋})` analytic for `-3 ≤ Im ξ < σ`: the only
singularity of `ℓ` in that band is the simple pole at `-i`.  Here: the function `gF`, the
regular rest `ell3 = dslope gF (-i) / (ξ - i)`, and its analyticity in the band.
-/
import LatticeFracture.WienerHopf.PoleSplit
import LatticeFracture.WienerHopf.ForceRight
import LatticeFracture.WienerHopf.UndData
import LatticeFracture.WienerHopf.ViscWT

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The scaled force without the factor `1/(ξ² + 1)`. -/
noncomputable def gF (k b ξ₁ : ℝ) (Lm F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  F ξ / (H4 k b ξ₁ ξ * (ξ - I) * cexp (Lm ξ))

/-- The regular rest of the scaled force. -/
noncomputable def ell3 (k b ξ₁ : ℝ) (Lm F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  dslope (gF k b ξ₁ Lm F) (-I) ξ / (ξ - I)

theorem sq_add_one_factor (ξ : ℂ) : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by
  linear_combination I_mul_I

/-- The scaled force is `gF · ell0`. -/
theorem scaled_eq_gF (k b ξ₁ : ℝ) (Lm F : ℂ → ℂ) (ξ : ℂ) :
    F ξ * RMq (qU k b ξ₁) Lm ξ = gF k b ξ₁ Lm F ξ * ell0 ξ := by
  unfold RMq qU gF ell0
  rw [mul_one_div, div_mul_div_comm, mul_one]
  congr 1
  ring

/-- Off the pole the rest is `(gF - gF(-i)) · ell0`. -/
theorem ell3_eq (k b ξ₁ : ℝ) (Lm F : ℂ → ℂ) {ξ : ℂ} (hξ : ξ ≠ -I) :
    ell3 k b ξ₁ Lm F ξ = (gF k b ξ₁ Lm F ξ - gF k b ξ₁ Lm F (-I)) * ell0 ξ := by
  unfold ell3 ell0
  rw [dslope_of_ne _ hξ, slope_def_field, sq_add_one_factor, sub_neg_eq_add, div_div,
    mul_one_div]

/-- The scaled force is the pole term plus the rest. -/
theorem scaled_eq_pole (k b ξ₁ : ℝ) (Lm F : ℂ → ℂ) {ξ : ℂ} (hξ : ξ ≠ -I) :
    F ξ * RMq (qU k b ξ₁) Lm ξ
      = gF k b ξ₁ Lm F (-I) * ell0 ξ + ell3 k b ξ₁ Lm F ξ := by
  rw [scaled_eq_gF, ell3_eq k b ξ₁ Lm F hξ]; ring

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

/-- `H4` has no zero in the band `-3 ≤ Im ξ < σ`. -/
theorem WHData.H4_ne_band (hb : 81 / 100 * k ≤ b) {ξ : ℂ} (h3 : -3 ≤ ξ.im) (hσ : ξ.im < σ) :
    H4 k b ξ₁ ξ ≠ 0 := by
  have hσ0 := W.hσ
  by_cases hin : -σ < ξ.im
  · exact (W.fac ξ (abs_lt.mpr ⟨hin, hσ⟩)).1
  · have him : ξ.im ≤ -σ := not_lt.mp hin
    intro h0
    have hz : hC k b ξ = 0 := by rw [W.kd.hC_factor, h0, mul_zero]
    exact hC_ne_zero_strip W.kd.hk hb W.kd.hbk (by linarith)
      (by rw [abs_le]; constructor <;> linarith) hz

theorem WHData.gF_differentiableAt (hb : 81 / 100 * k ≤ b) {F : ℂ → ℂ} {ξ : ℂ}
    (hF : DifferentiableAt ℂ F ξ) (h3 : -3 ≤ ξ.im) (hσ : ξ.im < σ) :
    DifferentiableAt ℂ (gF k b ξ₁ Lm F) ξ := by
  have hσh := W.hσh
  have a1 : DifferentiableAt ℂ (fun ξ : ℂ => H4 k b ξ₁ ξ * (ξ - I) * cexp (Lm ξ)) ξ :=
    ((W.kd.H4_differentiable ξ).mul (by fun_prop)).mul (W.Lm_diff ξ hσ).cexp
  have hne : H4 k b ξ₁ ξ * (ξ - I) * cexp (Lm ξ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (W.H4_ne_band hb h3 hσ) (sub_I_ne_zero' (by linarith)))
      (Complex.exp_ne_zero _)
  exact hF.div a1 hne

/-- **The rest is analytic in the band `-3 ≤ Im ξ ≤ 0`.** -/
theorem WHData.ell3_differentiableAt (hb : 81 / 100 * k ≤ b) {F : ℂ → ℂ}
    (hF : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ F ξ) {ξ : ℂ} (h3 : -3 ≤ ξ.im)
    (h0 : ξ.im ≤ 0) : DifferentiableAt ℂ (ell3 k b ξ₁ Lm F) ξ := by
  have hσ0 := W.hσ
  by_cases hξ : ξ = -I
  · -- at the pole: removable singularity
    have hS : Metric.ball (-I) (1 / 2) ∈ 𝓝 (-I) := Metric.ball_mem_nhds _ (by norm_num)
    have him : ∀ z ∈ Metric.ball (-I) (1 / 2), -3 ≤ z.im ∧ z.im ≤ 0 := by
      intro z hz
      have h1 : |(z - -I).im| ≤ ‖z - -I‖ := Complex.abs_im_le_norm _
      have h2 : ‖z - -I‖ < 1 / 2 := by simpa [dist_eq_norm] using hz
      have e : (z - -I).im = z.im + 1 := by simp
      rw [e] at h1
      obtain ⟨p1, p2⟩ := abs_le.mp h1
      constructor <;> linarith
    have hg : DifferentiableOn ℂ (gF k b ξ₁ Lm F) (Metric.ball (-I) (1 / 2)) := fun z hz =>
      (W.gF_differentiableAt hb (hF z (him z hz).2) (him z hz).1
        (by linarith [(him z hz).2])).differentiableWithinAt
    have hd := ((Complex.differentiableOn_dslope hS).mpr hg).differentiableAt hS
    have a2 : DifferentiableAt ℂ (fun ξ : ℂ => ξ - I) (-I) := by fun_prop
    have hne : (-I : ℂ) - I ≠ 0 := sub_I_ne_zero' (by simp; norm_num)
    rw [hξ]
    exact hd.div a2 hne
  · have hg := W.gF_differentiableAt (Lm := Lm) hb (hF ξ h0) h3 (by linarith)
    have hne : ξ ^ 2 + 1 ≠ 0 := by
      rw [sq_add_one_factor]
      exact mul_ne_zero (fun h => hξ (by linear_combination h)) (sub_I_ne_zero' (by linarith))
    have hd : DifferentiableAt ℂ
        (fun ξ => (gF k b ξ₁ Lm F ξ - gF k b ξ₁ Lm F (-I)) * ell0 ξ) ξ :=
      (hg.sub (differentiableAt_const _)).mul (ell0_differentiableAt hne)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hξ] with z hz
    exact ell3_eq k b ξ₁ Lm F hz

omit W in
theorem norm_le_norm_sub_I {ξ : ℂ} (h : ξ.im ≤ 0) : ‖ξ‖ ≤ ‖ξ - I‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (two_ne_zero)).mp ?_
  rw [norm_sq_eq, norm_sq_eq]
  simp only [sub_re, sub_im, I_re, I_im, sub_zero]
  nlinarith

/-- `gF · hC (ξ - i) e^{L₋} = F ξ² (ξ² - ξ₁²)`. -/
theorem WHData.gF_mul (hb : 81 / 100 * k ≤ b) (F : ℂ → ℂ) {ξ : ℂ} (h3 : -3 ≤ ξ.im)
    (h0 : ξ.im ≤ 0) :
    gF k b ξ₁ Lm F ξ * (hC k b ξ * (ξ - I) * cexp (Lm ξ))
      = F ξ * (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) := by
  have hσ0 := W.hσ
  have hne : H4 k b ξ₁ ξ * (ξ - I) * cexp (Lm ξ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (W.H4_ne_band hb h3 (by linarith)) (sub_I_ne_zero' (by linarith)))
      (Complex.exp_ne_zero _)
  have e : gF k b ξ₁ Lm F ξ * (H4 k b ξ₁ ξ * (ξ - I) * cexp (Lm ξ)) = F ξ := by
    unfold gF; exact div_mul_cancel₀ _ hne
  rw [W.kd.hC_factor]
  linear_combination (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) * e

/-- Size of `gF` from a lower bound of the chain symbol. -/
theorem WHData.gF_norm_le (hb : 81 / 100 * k ≤ b) (F : ℂ → ℂ) {ξ : ℂ} {c₀ : ℝ}
    (h3 : -3 ≤ ξ.im) (h0 : ξ.im ≤ 0) (hc0 : 0 < c₀) (hCl : c₀ ≤ ‖hC k b ξ‖) :
    ‖gF k b ξ₁ Lm F ξ‖
      ≤ ‖F ξ‖ * ‖ξ‖ ^ 2 * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ * Real.exp B / (c₀ * ‖ξ - I‖) := by
  have hσ0 := W.hσ
  have e := congrArg norm (W.gF_mul hb F h3 h0)
  simp only [norm_mul, norm_pow] at e
  have hE : Real.exp (-B) ≤ ‖cexp (Lm ξ)‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg (W.Lm_bdd ξ (by linarith)))).trans (norm_cexp_ge _)
  have hI : 0 < ‖ξ - I‖ := norm_pos_iff.mpr (sub_I_ne_zero' (by linarith))
  have hP : 0 ≤ ‖gF k b ξ₁ Lm F ξ‖ := norm_nonneg _
  rw [le_div_iff₀ (mul_pos hc0 hI)]
  have h1 : ‖gF k b ξ₁ Lm F ξ‖ * (c₀ * ‖ξ - I‖) * Real.exp (-B)
      ≤ ‖gF k b ξ₁ Lm F ξ‖ * (‖hC k b ξ‖ * ‖ξ - I‖ * ‖cexp (Lm ξ)‖) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hP
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCl hI.le) hE (Real.exp_nonneg _)
      (mul_nonneg (norm_nonneg _) hI.le)
  have h2 : ‖gF k b ξ₁ Lm F ξ‖ * (c₀ * ‖ξ - I‖)
      = ‖gF k b ξ₁ Lm F ξ‖ * (c₀ * ‖ξ - I‖) * Real.exp (-B) * Real.exp B := by
    rw [mul_assoc _ (Real.exp (-B)), ← Real.exp_add]; simp
  rw [h2]
  have h3' := mul_le_mul_of_nonneg_right (h1.trans_eq e) (Real.exp_nonneg B)
  linarith

/-- **Decay of the rest in the band.** -/
theorem WHData.ell3_band (hb : 81 / 100 * k ≤ b) {F : ℂ → ℂ} {N : ℝ}
    (hF : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ F ξ)
    (hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ξ‖ * ‖F ξ‖ ≤ N) :
    ∃ K₃ : ℝ, ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ell3 k b ξ₁ Lm F ξ‖ ≤ K₃ / (1 + ξ.re ^ 2) := by
  have hk := W.kd.hk
  have hb0 : 0 < b := by nlinarith
  have hN : 0 ≤ N := by
    have := hF2 0 (by simp) (by simp)
    simpa using this
  have hX : (1 : ℝ) ≤ 4 + 50 * k / b := by
    have : 0 ≤ 50 * k / b := by positivity
    linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * (N * (10 + ξ₁ ^ 2) * Real.exp B) / b := ⟨_, rfl⟩
  have hGb : G * (b / 2) = N * (10 + ξ₁ ^ 2) * Real.exp B := by
    rw [hG]; field_simp
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  refine band_bound_of_far (K := 2 * (G + ‖gF k b ξ₁ Lm F (-I)‖)) hX
    (fun ξ h3 h0 => (W.ell3_differentiableAt hb hF h3 h0).continuousAt) ?_
  intro ξ h3 h0 hre
  have h50 : 0 ≤ 50 * k / b := by positivity
  have hr4 : 4 ≤ |ξ.re| := by linarith
  have hr2 : |ξ.re| ^ 2 = ξ.re ^ 2 := sq_abs _
  have hr16 : 16 ≤ ξ.re ^ 2 := by rw [← hr2]; nlinarith
  have hξ : ξ ≠ -I := by
    intro h; rw [h] at hr4; simp at hr4; linarith
  have hCl : b / 2 * |ξ.re| ^ 2 ≤ ‖hC k b ξ‖ :=
    hC_far_band hk hb0 (by rw [abs_le]; constructor <;> linarith) (by linarith)
  have hc0 : 0 < b / 2 * |ξ.re| ^ 2 := by rw [hr2]; nlinarith
  have hI : 0 < ‖ξ - I‖ := norm_pos_iff.mpr (sub_I_ne_zero' (by linarith))
  have hn2 : ‖ξ‖ ^ 2 ≤ ξ.re ^ 2 + 9 := by rw [norm_sq_eq]; nlinarith
  have hQ : ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ ≤ (10 + ξ₁ ^ 2) * ξ.re ^ 2 := by
    have t := norm_sub_le (ξ ^ 2) ((ξ₁ : ℂ) ^ 2)
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at t
    nlinarith [sq_nonneg ξ₁]
  -- size of `gF`
  have hg : ‖gF k b ξ₁ Lm F ξ‖ ≤ G := by
    refine (W.gF_norm_le hb F h3 h0 hc0 hCl).trans ?_
    rw [div_le_iff₀ (mul_pos hc0 hI)]
    have e : G * (b / 2 * |ξ.re| ^ 2 * ‖ξ - I‖)
        = N * ‖ξ - I‖ * ((10 + ξ₁ ^ 2) * ξ.re ^ 2) * Real.exp B := by
      rw [hr2]; linear_combination (ξ.re ^ 2 * ‖ξ - I‖) * hGb
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have e2 : ‖F ξ‖ * ‖ξ‖ ^ 2 * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖
        = (‖ξ‖ * ‖F ξ‖) * ‖ξ‖ * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ := by ring
    rw [e2]
    exact mul_le_mul (mul_le_mul (hF2 ξ h3 h0) (norm_le_norm_sub_I h0) (norm_nonneg _) hN) hQ
      (norm_nonneg _) (mul_nonneg hN hI.le)
  -- size of `ell0`
  have hne : ξ ^ 2 + 1 ≠ 0 := by
    rw [sq_add_one_factor]
    exact mul_ne_zero (fun h => hξ (by linear_combination h)) (sub_I_ne_zero' (by linarith))
  have hl : ‖ell0 ξ‖ ≤ 2 / |ξ.re| ^ 2 := by
    have hre' : ξ.re ^ 2 / 2 ≤ ‖ξ ^ 2 + 1‖ := by
      have := Complex.re_le_norm (ξ ^ 2 + 1)
      have e : (ξ ^ 2 + 1).re = ξ.re ^ 2 - ξ.im ^ 2 + 1 := by simp [sq, Complex.mul_re]
      rw [e] at this
      nlinarith
    unfold ell0
    rw [norm_div, norm_one, hr2, div_le_div_iff₀ (norm_pos_iff.mpr hne) (by linarith)]
    linarith
  rw [ell3_eq k b ξ₁ Lm F hξ, norm_mul]
  have hs : ‖gF k b ξ₁ Lm F ξ - gF k b ξ₁ Lm F (-I)‖ ≤ G + ‖gF k b ξ₁ Lm F (-I)‖ :=
    (norm_sub_le _ _).trans (by linarith)
  calc ‖gF k b ξ₁ Lm F ξ - gF k b ξ₁ Lm F (-I)‖ * ‖ell0 ξ‖
      ≤ (G + ‖gF k b ξ₁ Lm F (-I)‖) * (2 / |ξ.re| ^ 2) :=
        mul_le_mul hs hl (norm_nonneg _) (by positivity)
    _ = 2 * (G + ‖gF k b ξ₁ Lm F (-I)‖) / |ξ.re| ^ 2 := by ring

/-- **The scaled force on the line `Im ξ = -3`.** -/
theorem WHData.scaled_line3 (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ} {N : ℝ}
    (hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ξ‖ * ‖F ξ‖ ≤ N) (x : ℝ) :
    ‖F ((x : ℂ) + ((-3 : ℝ) : ℂ) * I) * RMq (qU k b ξ₁) Lm ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)‖
      ≤ N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (k * (6 + 0.28 * x ^ 2)) := by
  have hk := W.kd.hk
  have hN : 0 ≤ N := by
    have := hF2 0 (by simp) (by simp)
    simpa using this
  set ξ : ℂ := (x : ℂ) + ((-3 : ℝ) : ℂ) * I with hξd
  have him : ξ.im = -3 := by rw [hξd]; simp
  have hre : ξ.re = x := by rw [hξd]; simp
  have h3 : -3 ≤ ξ.im := by rw [him]
  have h0 : ξ.im ≤ 0 := by rw [him]; norm_num
  have hc0 : 0 < k * (6 + 0.28 * x ^ 2) := by positivity
  have hCl : k * (6 + 0.28 * x ^ 2) ≤ ‖hC k b ξ‖ := by
    have := hC_line3_lower hk hb hb2 (-x)
    have e : ((-x : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * I = -ξ := by rw [hξd]; push_cast; ring
    rw [e, hC_neg] at this
    simpa using this
  have hI : 0 < ‖ξ - I‖ := norm_pos_iff.mpr (sub_I_ne_zero' (by linarith))
  have hp1 : 2 ≤ ‖ξ + I‖ := by
    have := Complex.abs_im_le_norm (ξ + I)
    rw [add_im, him, I_im] at this
    norm_num at this
    exact this
  have hm1 : 4 ≤ ‖ξ - I‖ := by
    have := Complex.abs_im_le_norm (ξ - I)
    rw [sub_im, him, I_im] at this
    norm_num at this
    exact this
  have hq8 : 8 ≤ ‖ξ ^ 2 + 1‖ := by
    rw [sq_add_one_factor, norm_mul]; nlinarith
  have hQ : ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ ≤ ‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / 8) := by
    have e : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 = (ξ ^ 2 + 1) - ((1 + ξ₁ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have t := norm_sub_le (ξ ^ 2 + 1) ((1 + ξ₁ ^ 2 : ℝ) : ℂ)
    rw [← e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at t
    nlinarith [sq_nonneg ξ₁]
  have hq0 : 0 < ‖ξ ^ 2 + 1‖ := by linarith
  rw [scaled_eq_gF, norm_mul]
  have hl : ‖ell0 ξ‖ = 1 / ‖ξ ^ 2 + 1‖ := by unfold ell0; rw [norm_div, norm_one]
  rw [hl, mul_one_div, div_le_div_iff₀ hq0 hc0]
  have hg := W.gF_norm_le (Lm := Lm) hb F h3 h0 hc0 hCl
  rw [le_div_iff₀ (mul_pos hc0 hI)] at hg
  -- ‖gF‖ c₀ ‖ξ - i‖ ≤ ‖F‖ ‖ξ‖² ‖Q‖ e^B ≤ N ‖ξ - i‖ ‖ξ²+1‖ (1 + …) e^B
  have hmain : ‖F ξ‖ * ‖ξ‖ ^ 2 * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ * Real.exp B
      ≤ N * ‖ξ - I‖ * (‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / 8)) * Real.exp B := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have e2 : ‖F ξ‖ * ‖ξ‖ ^ 2 * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖
        = (‖ξ‖ * ‖F ξ‖) * ‖ξ‖ * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ := by ring
    rw [e2]
    exact mul_le_mul (mul_le_mul (hF2 ξ h3 h0) (norm_le_norm_sub_I h0) (norm_nonneg _) hN) hQ
      (norm_nonneg _) (mul_nonneg hN hI.le)
  have hfin := hg.trans hmain
  have e3 : ‖gF k b ξ₁ Lm F ξ‖ * (k * (6 + 0.28 * x ^ 2) * ‖ξ - I‖)
      = (‖gF k b ξ₁ Lm F ξ‖ * (k * (6 + 0.28 * x ^ 2))) * ‖ξ - I‖ := by ring
  have e4 : N * ‖ξ - I‖ * (‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / 8)) * Real.exp B
      = (N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B * ‖ξ ^ 2 + 1‖) * ‖ξ - I‖ := by ring
  rw [e3, e4] at hfin
  exact le_of_mul_le_mul_right hfin hI

/-- The scaled force is continuous and decays on the line `Im ξ = -3`. -/
theorem WHData.scaled_lineBdd (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ}
    {N : ℝ} (hF : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ F ξ)
    (hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ξ‖ * ‖F ξ‖ ≤ N) :
    LineBdd (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3)
      (N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (0.28 * k)) := by
  have hk := W.kd.hk
  have hσ0 := W.hσ
  have hN : 0 ≤ N := by
    have := hF2 0 (by simp) (by simp)
    simpa using this
  have hfun : (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ)
      = fun ζ => gF k b ξ₁ Lm F ζ * ell0 ζ := funext fun ζ => scaled_eq_gF k b ξ₁ Lm F ζ
  refine ⟨?_, fun x => ?_⟩
  · simp only [scaled_eq_gF]
    refine line_continuous (F := fun ζ => gF k b ξ₁ Lm F ζ * ell0 ζ) (y := -3) fun ξ hξ => ?_
    have hξ' : ξ.im = -3 := by rw [hξ]
    exact (W.gF_differentiableAt hb (hF ξ (by linarith)) (by linarith) (by linarith)).mul
      (ell0_differentiableAt (sq_add_one_ne_of_im (by linarith) (by linarith)))
  · refine (W.scaled_line3 hb hb2 hF2 x).trans ?_
    rw [div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith [sq_nonneg x]

/-- **The inverse transform of the scaled force behind the pole.**  For `s ≥ 0`:
`λ(s) = gF(-i) e^{-s}/2 + (integral on Im ξ = -3)`. -/
theorem WHData.lamF_scaled (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ}
    {N : ℝ} (hF : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ F ξ)
    (hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ξ‖ * ‖F ξ‖ ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    lamF (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) s
      = gF k b ξ₁ Lm F (-I) * (cexp (-(s : ℂ)) / 2)
        + invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3) s := by
  obtain ⟨K₃, hK₃⟩ := W.ell3_band (Lm := Lm) hb hF hF2
  refine lamF_pole_split (ℓ₃ := ell3 k b ξ₁ Lm F) (fun x => ?_) (fun x => ?_)
    (fun ξ h3 h0 => W.ell3_differentiableAt hb hF h3 h0) hK₃
    (W.scaled_lineBdd hb hb2 hF hF2) hs
  · refine scaled_eq_pole k b ξ₁ Lm F fun h => ?_
    have := congrArg Complex.im h
    simp at this
  · have hne : (x : ℂ) + ((-3 : ℝ) : ℂ) * I ≠ -I := fun h => by
      have := congrArg Complex.im h
      simp at this
    rw [scaled_eq_pole k b ξ₁ Lm F hne]; ring

/-- Size of the integral on `Im ξ = -3`. -/
theorem WHData.scaled_invT3 (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ}
    {N : ℝ} (hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ξ‖ * ‖F ξ‖ ≤ N) (s : ℝ) :
    ‖invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3) s‖
      ≤ N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (6 * k) / (2 * 0.216)
        * Real.exp (-3 * s) := by
  have hk := W.kd.hk
  have hN : 0 ≤ N := by
    have := hF2 0 (by simp) (by simp)
    simpa using this
  refine invT_norm_le_scaled (by norm_num) (fun x => ?_) s
  refine (W.scaled_line3 hb hb2 hF2 x).trans ?_
  rw [div_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith [sq_nonneg x]

/-- **The plus part of the scaled force: pole term plus a small rest.**  For `Im ξ > -1`:
`gqA = (gF(-i)/2) · i/(ξ + i) + A₃`, `A₃` the transform of the integral on `Im ξ = -3`. -/
theorem WHData.gqA_pole (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ}
    {N : ℝ} (hF : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ F ξ)
    (hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ξ‖ * ‖F ξ‖ ≤ N) {ξ : ℂ} (hξ : -1 < ξ.im) :
    gqA (qU k b ξ₁) Lm F ξ
      = gF k b ξ₁ Lm F (-I) / 2 * (I / (ξ + I))
        + lap (invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3)) ξ := by
  set T := invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3) with hT
  set c := gF k b ξ₁ Lm F (-I) with hc
  have hTm : Measurable T := (invT_continuous (W.scaled_lineBdd hb hb2 hF hF2)).measurable
  have hTb : ExpBdd T (N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (6 * k) / (2 * 0.216)) (-1) := by
    intro s hs
    refine (W.scaled_invT3 hb hb2 hF2 s).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ?_
    exact (norm_nonneg _).trans (by simpa using W.scaled_invT3 (Lm := Lm) hb hb2 hF2 0)
  have hgm : Measurable fun s : ℝ => c * cexp (-(s : ℂ)) :=
    (by fun_prop : Continuous fun s : ℝ => c * cexp (-(s : ℂ))).measurable
  have hgb : ExpBdd (fun s : ℝ => c * cexp (-(s : ℂ))) ‖c‖ (-1) := by
    intro s _
    rw [norm_mul, Complex.norm_exp]
    simp
  have h1 := lap_add_div hTm hgm hTb hgb 2 hξ
  have h2 : lap (fun s : ℝ => c * cexp (-(s : ℂ))) ξ = c * (I / (ξ + I)) := by
    unfold lap
    have him : 0 < (ξ + I).im := by rw [add_im, I_im]; linarith
    rw [← integral_cexp_Ioi him, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    show c * cexp (-(s : ℂ)) * cexp (I * ξ * s) = c * cexp (I * (ξ + I) * s)
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    linear_combination (-(s : ℂ)) * I_mul_I
  have h3 : gqA (qU k b ξ₁) Lm F ξ = lap (fun s => T s + c * cexp (-(s : ℂ)) / 2) ξ := by
    unfold gqA splitP lap
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    show lamF (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) s * cexp (I * ξ * s)
      = (T s + c * cexp (-(s : ℂ)) / 2) * cexp (I * ξ * s)
    rw [W.lamF_scaled hb hb2 hF hF2 (le_of_lt hs)]
    ring
  rw [h3, h1, h2]; ring

/-- **The rest is small:** `‖A₃(ξ)‖ ≤ C₃/(Im ξ + 3)`. -/
theorem WHData.gqA_rest_le (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ}
    {N : ℝ} (hF2 : ∀ ξ : ℂ, -3 ≤ ξ.im → ξ.im ≤ 0 → ‖ξ‖ * ‖F ξ‖ ≤ N) {ξ : ℂ} (hξ : -3 < ξ.im) :
    ‖lap (invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3)) ξ‖
      ≤ N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (6 * k) / (2 * 0.216) / (ξ.im + 3) := by
  have hb' : ExpBdd (invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3))
      (N * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B / (6 * k) / (2 * 0.216)) (-3) :=
    fun s _ => W.scaled_invT3 hb hb2 hF2 s
  have := lap_norm_le hb' hξ
  rwa [sub_neg_eq_add] at this

end

end LatticeFracture

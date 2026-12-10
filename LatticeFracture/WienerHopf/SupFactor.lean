/-
# The Wiener–Hopf factor of the tip kernel of the supersonic crack

For `SupKData` (glue `k/10`, `0.81 k ≤ m w² ≤ 0.98 k`) the logarithm of the reduced kernel is
continued to a strip as `wS = log M + log R`, where `M` is the kernel of the general
factorization (`KernelData.kernel_strip`) and `R = (ξ² + 1)/(ξ² + β²)`.  On the real axis `wS`
is the real function `ellR` whose norms are bounded in `SupNorms`.
-/
import LatticeFracture.WienerHopf.SupNorms
import LatticeFracture.WienerHopf.Factor
import LatticeFracture.WienerHopf.SoftAdmissible3
import LatticeFracture.WienerHopf.WeakProfile

namespace LatticeFracture

open Complex MeasureTheory Set

/-- `‖log (1 + z)‖ ≤ 3 ‖z‖` in the right half-plane. -/
theorem norm_log_one_add_le_three {z : ℂ} (hz : 0 ≤ z.re) : ‖Complex.log (1 + z)‖ ≤ 3 * ‖z‖ := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = 1 + z := ⟨_, rfl⟩
  rw [← hw]
  have hre : 1 ≤ w.re := by rw [hw]; simpa using hz
  have hw1 : 1 ≤ ‖w‖ := hre.trans (Complex.re_le_norm w)
  have hw0 : 0 < ‖w‖ := by linarith
  have h1 : ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  rw [Complex.log_re, Complex.log_im] at h1
  have hzn : ‖w‖ ≤ 1 + ‖z‖ := by
    have := norm_add_le (1 : ℂ) z
    rwa [norm_one, ← hw] at this
  have h2 : |Real.log ‖w‖| ≤ ‖z‖ := by
    rw [abs_of_nonneg (Real.log_nonneg hw1)]
    have := Real.log_le_sub_one_of_pos hw0
    linarith
  have him : |w.im| ≤ ‖z‖ := by
    have : w.im = z.im := by rw [hw]; simp
    rw [this]; exact Complex.abs_im_le_norm z
  have hθ : |Complex.arg w| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hsin : Real.sin (Complex.arg w) = w.im / ‖w‖ := Complex.sin_arg w
  have hπ := Real.pi_pos
  have key : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / 2 → θ ≤ Real.pi / 2 * Real.sin θ := by
    intro θ h0 h1
    have := Real.mul_le_sin h0 h1
    have e : θ = Real.pi / 2 * (2 / Real.pi * θ) := by field_simp
    calc θ = Real.pi / 2 * (2 / Real.pi * θ) := e
      _ ≤ Real.pi / 2 * Real.sin θ := mul_le_mul_of_nonneg_left this (by positivity)
  have hsb : |Real.sin (Complex.arg w)| ≤ |w.im| := by
    rw [hsin, abs_div, abs_of_pos hw0]
    exact div_le_self (abs_nonneg _) hw1
  have h3 : |Complex.arg w| ≤ Real.pi / 2 * |w.im| := by
    rcases le_total 0 (Complex.arg w) with h | h
    · rw [abs_of_nonneg h] at hθ ⊢
      have := key _ h hθ
      have h5 : Real.sin (Complex.arg w) ≤ |w.im| := (le_abs_self _).trans hsb
      nlinarith
    · rw [abs_of_nonpos h] at hθ ⊢
      have := key (-Complex.arg w) (by linarith) hθ
      rw [Real.sin_neg] at this
      have h5 : -Real.sin (Complex.arg w) ≤ |w.im| := (neg_le_abs _).trans hsb
      nlinarith
  have h4 : Real.pi / 2 * |w.im| ≤ 2 * ‖z‖ := by
    nlinarith [Real.pi_le_four, abs_nonneg w.im, norm_nonneg z]
  linarith

/-- The rational factor between the two reduced kernels. -/
noncomputable def Rmob (β : ℝ) (ξ : ℂ) : ℂ := (ξ ^ 2 + 1) / (ξ ^ 2 + (β : ℂ) ^ 2)

theorem Rmob_props {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {ξ : ℂ} (h : |ξ.im| ≤ β / 2) :
    ξ ^ 2 + (β : ℂ) ^ 2 ≠ 0 ∧ Rmob β ξ ∈ slitPlane ∧
      ‖Complex.log (Rmob β ξ)‖ ≤ (4 / β ^ 2) / (1 + ξ.re ^ 2) := by
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = ξ ^ 2 + (β : ℂ) ^ 2 := ⟨_, rfl⟩
  have hy : ξ.im ^ 2 ≤ β ^ 2 / 4 := by
    have := abs_le.mp h
    nlinarith
  have eD : D.re = ξ.re ^ 2 - ξ.im ^ 2 + β ^ 2 := by
    rw [hD]
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hDre : ξ.re ^ 2 + 3 * β ^ 2 / 4 ≤ D.re := by rw [eD]; linarith
  have hDpos : 0 < D.re := by nlinarith [sq_nonneg ξ.re]
  have hD0 : D ≠ 0 := fun h0 => by rw [h0] at hDpos; simp at hDpos
  have hDn : D.re ≤ ‖D‖ := Complex.re_le_norm D
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 - β ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; nlinarith
  have hc1 : c ≤ 1 := by rw [hc]; nlinarith
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (c : ℂ) * D⁻¹ := ⟨_, rfl⟩
  have eR : Rmob β ξ = 1 + z := by
    unfold Rmob
    rw [hz, ← hD, hc]
    field_simp
    rw [hD]; push_cast; ring
  have hzre : 0 ≤ z.re := by
    rw [hz, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_nonneg hc0 (div_nonneg hDpos.le (Complex.normSq_nonneg D))
  have hzn : ‖z‖ = c / ‖D‖ := by
    rw [hz, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0,
      div_eq_mul_inv]
  rw [← hD]
  refine ⟨hD0, ?_, ?_⟩
  · rw [eR, Complex.mem_slitPlane_iff]
    left
    simp only [Complex.add_re, Complex.one_re]
    linarith
  · rw [eR]
    refine (norm_log_one_add_le_three hzre).trans ?_
    rw [hzn]
    have hDn0 : 0 < ‖D‖ := lt_of_lt_of_le hDpos hDn
    have hx : 0 ≤ ξ.re ^ 2 := sq_nonneg _
    have hβ2 : 0 < β ^ 2 := by positivity
    have hβ21 : β ^ 2 ≤ 1 := by nlinarith
    rw [show 3 * (c / ‖D‖) = 3 * c / ‖D‖ by ring, div_le_div_iff₀ hDn0 (by positivity)]
    have e1 : 4 / β ^ 2 * ‖D‖ = 4 * ‖D‖ / β ^ 2 := by ring
    rw [e1, le_div_iff₀ hβ2]
    have h5 : 3 * c * (1 + ξ.re ^ 2) ≤ 3 * (1 + ξ.re ^ 2) := by nlinarith
    have h6 : 3 * (1 + ξ.re ^ 2) * β ^ 2 ≤ 4 * (ξ.re ^ 2 + 3 * β ^ 2 / 4) := by nlinarith
    have h7 : 4 * (ξ.re ^ 2 + 3 * β ^ 2 / 4) ≤ 4 * ‖D‖ := by linarith
    nlinarith

/-- The logarithm of the reduced kernel, continued to a strip. -/
noncomputable def wS (k b kp ξ₁ ζ₁ β : ℝ) (ξ : ℂ) : ℂ :=
  Complex.log (Mfun k b kp ξ₁ ζ₁ ξ) + Complex.log (Rmob β ξ)

variable {k b kp ξ₁ ζ₁ β : ℝ}

section sup

variable (S : SupKData k b kp ξ₁ ζ₁ β)
include S

/-- **The logarithm of the reduced kernel on a strip.** -/
theorem SupKData.strip : ∃ σ K : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ σ ≤ β / 2 ∧ ∀ ξ : ℂ, |ξ.im| ≤ σ →
    H4 k b ξ₁ ξ ≠ 0 ∧ DifferentiableAt ℂ (wS k b kp ξ₁ ζ₁ β) ξ ∧
      ‖wS k b kp ξ₁ ζ₁ β ξ‖ ≤ K / (1 + ξ.re ^ 2) ∧
      cexp (wS k b kp ξ₁ ζ₁ β ξ) = Ered k b kp ξ₁ ζ₁ β ξ := by
  have hβ := S.hβ
  have hβ1 := S.beta_le_one
  obtain ⟨σ₁, K₁, h1, h2, hst⟩ := S.kd.kernel_strip
  refine ⟨min σ₁ (β / 2), K₁ + 4 / β ^ 2, lt_min h1 (by positivity), (min_le_left _ _).trans h2,
    min_le_right _ _, fun ξ hξ => ?_⟩
  obtain ⟨hH, hslit, hb1⟩ := hst ξ (hξ.trans (min_le_left _ _))
  obtain ⟨hD, hRs, hb2⟩ := Rmob_props hβ hβ1 (hξ.trans (min_le_right _ _))
  have hE := sq_add_one_ne_zero ((hξ.trans (min_le_left _ _)).trans h2)
  have hM : DifferentiableAt ℂ (Mfun k b kp ξ₁ ζ₁) ξ := by
    have hd : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 + 1) ξ := by fun_prop
    have hG2 : DifferentiableAt ℂ (G2 k b kp ζ₁) ξ := S.kd.G2_differentiable ξ
    have hH4 : DifferentiableAt ℂ (H4 k b ξ₁) ξ := S.kd.H4_differentiable ξ
    have e : Mfun k b kp ξ₁ ζ₁ = fun ξ : ℂ => G2 k b kp ζ₁ ξ / (H4 k b ξ₁ ξ * (ξ ^ 2 + 1)) :=
      funext fun _ => rfl
    rw [e]
    generalize G2 k b kp ζ₁ = g2 at hG2 ⊢
    generalize H4 k b ξ₁ = h4 at hH4 hH ⊢
    exact hG2.div (hH4.mul hd) (mul_ne_zero hH hE)
  have hR : DifferentiableAt ℂ (Rmob β) ξ := by
    have hn : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 + 1) ξ := by fun_prop
    have hd : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 + (β : ℂ) ^ 2) ξ := by fun_prop
    have e : Rmob β = fun ξ : ℂ => (ξ ^ 2 + 1) / (ξ ^ 2 + (β : ℂ) ^ 2) := funext fun _ => rfl
    rw [e]
    exact hn.div hd hD
  refine ⟨hH, (hM.clog hslit).add (hR.clog hRs), ?_, ?_⟩
  · unfold wS
    refine (norm_add_le _ _).trans ?_
    rw [add_div]
    exact add_le_add hb1 hb2
  · unfold wS
    rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero hslit),
      Complex.exp_log (slitPlane_ne_zero hRs)]
    have hG := (S.kd.G3_factor S.hβ S.root).2 ξ
    have eM : Mfun k b kp ξ₁ ζ₁ ξ = G2 k b kp ζ₁ ξ / (H4 k b ξ₁ ξ * (ξ ^ 2 + 1)) := rfl
    have eRm : Rmob β ξ = (ξ ^ 2 + 1) / (ξ ^ 2 + (β : ℂ) ^ 2) := rfl
    have eE : Ered k b kp ξ₁ ζ₁ β ξ = G3 k b kp ζ₁ β ξ / H4 k b ξ₁ ξ := rfl
    rw [eM, eRm, eE, hG]
    generalize G3 k b kp ζ₁ β ξ = g
    generalize H4 k b ξ₁ ξ = h at hH ⊢
    field_simp

theorem SupKData.ellR1_integrable : Integrable (ellR1 k kp ξ₁ ζ₁ β) := by
  have h := int_even_four (F := fun t => |ellR1 k kp ξ₁ ζ₁ β t|) S.ellR1_continuous.abs
    (fun t => by beta_reduce; rw [ellR1_neg, abs_neg]) (fun t => abs_nonneg _)
    (T₁ := 41 / 10) (T₂ := 9 / 2) (T₃ := 25 / 4) (by norm_num) (by norm_num) (by norm_num)
    (fun _ : Fin 1 => 0.005508) (fun _ => 1) (fun _ : Fin 1 => 0.01149) (fun _ => 1)
    ![1.83880422, 1.2706392, 31.303465656, 8.64034656, 208.345696128, 547.45737024] ![1, 2, 3, 4, 5, 7] ![1.83880422, 1.2706392, 31.303465656, 8.64034656, 208.345696128, 547.45737024] ![1, 2, 3, 4, 5, 7]
    (fun t h0 ht => by
      have := (S.ell_z1 h0 ht).2
      simpa using this)
    (fun t h1 ht => by
      have := (S.ell_z2 (by linarith) ht).2
      simpa using this)
    (fun t h1 ht => by
      have := (S.ell_z3 h1).2
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try ring)
    (fun t h1 => by
      have := (S.ell_z3 (t := t) (by linarith)).2
      refine this.trans (le_of_eq ?_)
      simp [Fin.sum_univ_succ]
      try ring)
  exact (integrable_norm_iff S.ellR1_continuous.aestronglyMeasurable).mp
    (h.1.congr (Filter.Eventually.of_forall fun t => (Real.norm_eq_abs _).symm))

/-- On the real axis the strip logarithm is the real function `ellR`. -/
theorem SupKData.wS_real (x : ℝ) :
    wS k b kp ξ₁ ζ₁ β (x : ℂ) = ((ellR k kp ξ₁ ζ₁ β x : ℝ) : ℂ) := by
  obtain ⟨σ, K, hσ, -, -, hst⟩ := S.strip
  obtain ⟨hH, -, -, -⟩ := hst (x : ℂ) (by simpa using hσ.le)
  have hβ := S.hβ
  have hp := S.one_add_eps_pos x
  have hG := (S.kd.G3_factor S.hβ S.root).2 (x : ℂ)
  have hE := S.kd.Ered_eq S.hβ S.root x
  have e : 1 - kp * Tf0 k (ξ₁ ^ 2) (-β ^ 2) (ζ₁ ^ 2) (x ^ 2) = 1 + epsR k kp ξ₁ ζ₁ β x := by
    unfold epsR Tk; ring
  rw [e] at hE
  have eE : Ered k b kp ξ₁ ζ₁ β (x : ℂ) = G3 k b kp ζ₁ β (x : ℂ) / H4 k b ξ₁ (x : ℂ) := rfl
  have h1 : (0 : ℝ) < x ^ 2 + 1 := by positivity
  have h2 : (0 : ℝ) < x ^ 2 + β ^ 2 := by positivity
  have eM : Mfun k b kp ξ₁ ζ₁ (x : ℂ)
      = (((1 + epsR k kp ξ₁ ζ₁ β x) * ((x ^ 2 + β ^ 2) / (x ^ 2 + 1)) : ℝ) : ℂ) := by
    have e0 : Mfun k b kp ξ₁ ζ₁ (x : ℂ)
        = G2 k b kp ζ₁ (x : ℂ) / (H4 k b ξ₁ (x : ℂ) * ((x : ℂ) ^ 2 + 1)) := rfl
    rw [e0, hG, Complex.ofReal_mul, ← hE, eE]
    have h1c : ((x : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast h1.ne'
    push_cast
    generalize G3 k b kp ζ₁ β (x : ℂ) = g
    generalize H4 k b ξ₁ (x : ℂ) = h at hH ⊢
    field_simp
  have eR : Rmob β (x : ℂ) = (((x ^ 2 + 1) / (x ^ 2 + β ^ 2) : ℝ) : ℂ) := by
    unfold Rmob; push_cast; rfl
  unfold wS
  rw [eM, eR, ← Complex.ofReal_log (mul_pos hp (div_pos h2 h1)).le,
    ← Complex.ofReal_log (div_pos h1 h2).le, ← Complex.ofReal_add]
  congr 1
  unfold ellR
  rw [← Real.log_mul (mul_pos hp (div_pos h2 h1)).ne' (div_pos h1 h2).ne']
  congr 1
  field_simp

end sup

theorem lap_upper_norm_le {f : ℝ → ℂ} (hf : IntegrableOn (fun s => ‖f s‖) (Ioi 0)) {ξ : ℂ}
    (h : 0 ≤ ξ.im) : ‖lap f ξ‖ ≤ ∫ s in Ioi (0 : ℝ), ‖f s‖ := by
  unfold lap
  refine norm_integral_le_of_norm_le hf ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs => ?_)
  rw [norm_mul, norm_cexp_I_mul]
  have : Real.exp (-(ξ.im * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg h (mem_Ioi.mp hs).le; linarith)
  exact mul_le_of_le_one_right (norm_nonneg _) this

/-- The plus factor of the tip kernel for glue `k/10`. -/
noncomputable def LpS (k b kp ξ₁ ζ₁ β : ℝ) (ξ : ℂ) : ℂ :=
  lap (lamF (wS k b kp ξ₁ ζ₁ β)) ξ + mobF β ξ

section sup2

variable (S : SupKData k b kp ξ₁ ζ₁ β)
include S

/-- **Explicit bound for the plus part of the logarithm of the reduced kernel**, on the closed
upper half plane. -/
theorem SupKData.lap_le {ξ : ℂ} (h : 0 ≤ ξ.im) :
    ‖lap (lamF (wS k b kp ξ₁ ζ₁ β)) ξ‖ ≤ 0.079 := by
  obtain ⟨σ, K, hσ, -, -, hst⟩ := S.strip
  have hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ (wS k b kp ξ₁ ζ₁ β) ξ :=
    fun ξ h => (hst ξ h).2.1
  have hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖wS k b kp ξ₁ ζ₁ β ξ‖ ≤ K / (1 + ξ.re ^ 2) :=
    fun ξ h => (hst ξ h).2.2.1
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => wS k b kp ξ₁ ζ₁ β (x : ℂ))
      ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) x := by
    intro x
    have e : (fun x : ℝ => wS k b kp ξ₁ ζ₁ β (x : ℂ))
        = fun x : ℝ => ((ellR k kp ξ₁ ζ₁ β x : ℝ) : ℂ) := funext S.wS_real
    rw [e]; exact (S.ellR_hasDerivAt x).ofReal_comp
  have hgc : Continuous fun x : ℝ => ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) :=
    continuous_ofReal.comp S.ellR1_continuous
  have hgi : Integrable fun x : ℝ => ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) :=
    S.ellR1_integrable.ofReal
  have e1 : (fun x : ℝ => ‖wS k b kp ξ₁ ζ₁ β (x : ℂ)‖) = fun x => |ellR k kp ξ₁ ζ₁ β x| := by
    funext x; rw [S.wS_real, Complex.norm_real, Real.norm_eq_abs]
  have e2 : (fun x : ℝ => ‖((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ)‖ ^ 2)
      = fun x => ellR1 k kp ξ₁ ζ₁ β x ^ 2 := by
    funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hP : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖wS k b kp ξ₁ ζ₁ β (x : ℂ)‖ ≤ 0.0653 := by
    rw [e1]; exact inv_two_pi_mul_le S.norm_A1.2 (by norm_num) (by norm_num)
  have hQ2 : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ)‖ ^ 2
      ≤ (0.0313 : ℝ) ^ 2 := by
    rw [e2]; exact inv_two_pi_mul_le S.norm_A2.2 (by norm_num) (by norm_num)
  obtain ⟨hi, hle⟩ := lamF_L1_bound hσ hd hb hg hgc hgi (S := 1 / 4) (by norm_num)
    (by norm_num : (0 : ℝ) < 0.0313) hP hQ2
  have hs : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [hs] at hle
  refine (lap_upper_norm_le hi h).trans (hle.trans ?_)
  norm_num

set_option maxHeartbeats 1000000 in
/-- **Explicit Wiener–Hopf data for the tip kernel at glue `k/10`.** -/
theorem SupKData.whData_le :
    ∃ (σ B : ℝ) (Lm : ℂ → ℂ), WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm ∧ σ ≤ β / 2 := by
  have hβ := S.hβ
  have hβ1 := S.beta_le_one
  obtain ⟨σ₀, K, hσ, hσh, hσβ, hst⟩ := S.strip
  have hd : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → DifferentiableAt ℂ (wS k b kp ξ₁ ζ₁ β) ξ :=
    fun ξ h => (hst ξ h).2.1
  have hb : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → ‖wS k b kp ξ₁ ζ₁ β ξ‖ ≤ K / (1 + ξ.re ^ 2) :=
    fun ξ h => (hst ξ h).2.2.1
  obtain ⟨Lp', Lm', hpd, hmd, hpb, hmb, hLp, hsum⟩ := additive_split hσ hd hb
  obtain ⟨Bm, hBm⟩ : ∃ Bm : ℝ, Bm = 4 + 4 / (3 * β) + Real.pi := ⟨_, rfl⟩
  have hLpe : ∀ ξ, LpS k b kp ξ₁ ζ₁ β ξ = Lp' ξ + mobF β ξ := fun ξ => by
    unfold LpS; rw [hLp]
  have hLpf : LpS k b kp ξ₁ ζ₁ β = fun ξ => Lp' ξ + mobF β ξ := funext hLpe
  refine ⟨σ₀, K / σ₀ + Bm, fun ξ => Lm' ξ + mobF β (-ξ), ?_, hσβ⟩
  exact
    { kd := S.kd
      hσ := hσ
      hσh := hσh
      Lp_diff := fun ξ h => by
        rw [hLpf]
        exact (hpd ξ (by linarith)).add (mob_diff hβ hβ1 (by linarith))
      Lm_diff := fun ξ h => by
        have h1 : DifferentiableAt ℂ (mobF β) (-ξ) :=
          mob_diff hβ hβ1 (by simp only [neg_im]; linarith)
        exact (hmd ξ (by linarith)).add
          (DifferentiableAt.comp (g := mobF β) (f := fun ξ : ℂ => -ξ) ξ h1 (by fun_prop))
      Lp_bdd := fun ξ h => by
        rw [hLpe]
        refine (norm_add_le _ _).trans (add_le_add (hpb ξ (by linarith)) ?_)
        rw [hBm]; exact mob_bdd hβ hβ1 (by linarith)
      Lm_bdd := fun ξ h => by
        beta_reduce
        refine (norm_add_le _ _).trans (add_le_add (hmb ξ (by linarith)) ?_)
        rw [hBm]; exact mob_bdd hβ hβ1 (by simp only [neg_im]; linarith)
      fac := fun ξ h => by
        obtain ⟨hH, -, -, hE⟩ := hst ξ h.le
        refine ⟨hH, ?_⟩
        have hs := hsum ξ h
        have a1 := abs_lt.mp h
        have m1 := exp_mob hβ hβ1 (ξ := ξ) (by linarith)
        have m2 := exp_mob hβ hβ1 (ξ := -ξ) (by simp only [neg_im]; linarith)
        have n1 : ξ + I ≠ 0 := mob_ne (by linarith)
        have n2 : -ξ + I ≠ 0 := mob_ne (by simp only [neg_im]; linarith)
        have hG := (S.kd.G3_factor S.hβ S.root).2 ξ
        have hEH : Ered k b kp ξ₁ ζ₁ β ξ * H4 k b ξ₁ ξ = G3 k b kp ζ₁ β ξ := by
          unfold Ered; exact div_mul_cancel₀ _ hH
        have hprod : cexp (Lp' ξ) * cexp (Lm' ξ) = Ered k b kp ξ₁ ζ₁ β ξ := by
          rw [← Complex.exp_add, ← hs, hE]
        have hmob : (ξ + β * I) / (ξ + I) * ((-ξ + β * I) / (-ξ + I)) * (ξ ^ 2 + 1)
            = ξ ^ 2 + (β : ℂ) ^ 2 := by
          rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero n1 n2)]
          linear_combination ((β : ℂ) ^ 2 * ξ ^ 2 - ξ ^ 2) * I_sq
        rw [hLpe]
        beta_reduce
        rw [Complex.exp_add, Complex.exp_add, m1, m2, hG, ← hEH, ← hprod]
        linear_combination (-(cexp (Lp' ξ) * cexp (Lm' ξ) * H4 k b ξ₁ ξ)) * hmob }

end sup2

end LatticeFracture

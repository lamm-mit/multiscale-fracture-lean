/-
# The strip estimates without smallness

* `WeakData.exists_strip`: for every weak-pinning datum (no smallness of `k_p`), the reduced
  kernel is zero-free with a logarithm of order `1/(1 + (Re ξ)²)` on some strip.  Far from the
  origin this is the explicit estimate `WeakData.far_T`; on the remaining compact part it
  follows from positivity of `E` on the real axis by compactness.  The constants are not
  explicit, and they do not enter the threshold of the admissibility theorem.
* `SoftData.weakData`: the explicit soft-glue regime provides weak-pinning data.
* `WeakStrip.mMu_diff`, `mMu_bdd`: the function `ξ (ℓ + a/(ξ²+μ²))` on the strip.
-/
import LatticeFracture.WienerHopf.SoftEnv
import LatticeFracture.WienerHopf.SoftMu

namespace LatticeFracture

open Complex Set Filter Topology Metric

variable {k b kp ξ₁ ζ₁ β A : ℝ}

set_option maxHeartbeats 1600000 in
/-- **A strip for every weak-pinning datum.** -/
theorem WeakData.exists_strip (W : WeakData k b kp ξ₁ ζ₁ β A) :
    ∃ σ₀ c : ℝ, WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c := by
  have hk := W.kd.hk
  have hb := W.kd.hb
  have hkp := W.kd.hkp
  have hξ := W.kd.hξ
  have hA := W.hA
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = aCoef b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 16 * farConst k b ξ₁ A / b ^ 2 := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; unfold farConst; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * |a| + kp * F := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = 2 + 2 * (ξ₁ + 1) ^ 2 + 16 * k / b + 2 * M := ⟨_, rfl⟩
  have hkb0 : 0 ≤ 16 * k / b := by positivity
  have hsq0 : 0 ≤ 2 * (ξ₁ + 1) ^ 2 := by positivity
  have hT2 : 2 ≤ T₀ := by rw [hT₀]; linarith
  -- far from the origin
  have far : ∀ ξ : ℂ, |ξ.im| ≤ 1 / 2 → T₀ ≤ ‖ξ‖ ^ 2 →
      H4 k b ξ₁ ξ ≠ 0 ∧ Ered k b kp ξ₁ ζ₁ β ξ ∈ slitPlane ∧
      ‖ellF k b kp ξ₁ ζ₁ β ξ‖ ≤ 3 * M / (1 + ξ.re ^ 2) ∧
      ‖mF k b kp ξ₁ ζ₁ β ξ‖ ≤ 2 * (M ^ 2 + kp * F) / (1 + ξ.re ^ 2) := by
    intro ξ him hT
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ‖ξ‖ ^ 2 := ⟨_, rfl⟩
    rw [← hτ] at hT
    have h2 : 2 ≤ τ := by linarith
    have hτ0 : 0 < τ := by linarith
    have hZ : 2 * (ξ₁ + 1) ^ 2 ≤ τ := by rw [hT₀] at hT; linarith
    have hkb : 16 * k ≤ b * τ := by
      have : 16 * k / b ≤ τ := by rw [hT₀] at hT; linarith
      rw [div_le_iff₀ hb] at this; linarith
    have h2M : 2 * M ≤ τ := by rw [hT₀] at hT; linarith
    obtain ⟨hH, hfar⟩ := W.far_T him (by rw [← hτ]; exact h2) (by rw [← hτ]; exact hZ)
      (by rw [← hτ]; exact hkb)
    rw [← ha, ← hF, ← hτ] at hfar
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z = Ered k b kp ξ₁ ζ₁ β ξ - 1 := ⟨_, rfl⟩
    have hEz : Ered k b kp ξ₁ ζ₁ β ξ = 1 + z := by rw [hz]; ring
    have hden : τ / 2 ≤ ‖ξ ^ 2 + 1‖ := by
      have := (norm_sq_add_bounds ξ 1).1
      rw [norm_one, ← hτ] at this; linarith
    have hden0 : 0 < ‖ξ ^ 2 + 1‖ := by linarith
    have hav : ‖(a : ℂ) / (ξ ^ 2 + 1)‖ ≤ 2 * |a| / τ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_div_iff₀ hden0 hτ0]
      nlinarith [abs_nonneg a]
    have hFτ : kp * F / τ ^ 2 ≤ kp * F / τ :=
      div_le_div_of_nonneg_left (by positivity) hτ0 (by nlinarith)
    have hz1 : ‖z‖ ≤ M / τ := by
      have e : z = (Ered k b kp ξ₁ ζ₁ β ξ - 1 + (a : ℂ) / (ξ ^ 2 + 1)) - (a : ℂ) / (ξ ^ 2 + 1) := by
        rw [hz]; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have e2 : M / τ = 2 * |a| / τ + kp * F / τ := by rw [hM]; ring
      rw [e2]; linarith
    have hzτ : ‖z‖ * τ ≤ M := by rwa [le_div_iff₀ hτ0] at hz1
    have hz2 : ‖z‖ ≤ 1 / 2 := by
      refine hz1.trans ?_
      rw [div_le_iff₀ hτ0]; linarith
    have hre : ξ.re ^ 2 ≤ τ := by
      rw [hτ]
      exact sq_le_sq' (by linarith [abs_le.mp (Complex.abs_re_le_norm ξ)])
        (le_trans (le_abs_self _) (Complex.abs_re_le_norm ξ))
    have hmono : 1 + ξ.re ^ 2 ≤ 2 * τ := by linarith
    have hpos : 0 < 1 + ξ.re ^ 2 := by positivity
    refine ⟨hH, ?_, ?_, ?_⟩
    · rw [hEz]; exact mem_slitPlane_of_norm_lt_one (by linarith)
    · unfold ellF
      rw [hEz]
      refine (Complex.norm_log_one_add_half_le_self hz2).trans ?_
      rw [le_div_iff₀ hpos]
      nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hmono)]
    · unfold mF psiF ellF
      rw [hEz, ← ha]
      have hlog : ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
        refine (Complex.norm_log_one_add_sub_self_le (by linarith)).trans ?_
        have h1 : (1 - ‖z‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖z‖)
        linarith
      have hz3 : ‖z‖ ^ 2 ≤ M ^ 2 / τ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg z) hz1 2
        rwa [div_pow] at this
      have hsum : ‖Complex.log (1 + z) + (a : ℂ) / (ξ ^ 2 + 1)‖ ≤ (M ^ 2 + kp * F) / τ ^ 2 := by
        have e : Complex.log (1 + z) + (a : ℂ) / (ξ ^ 2 + 1)
            = (Complex.log (1 + z) - z)
              + (Ered k b kp ξ₁ ζ₁ β ξ - 1 + (a : ℂ) / (ξ ^ 2 + 1)) := by
          rw [hz]; ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [add_div]; linarith
      rw [norm_mul]
      have h1 : 1 ≤ ‖ξ‖ := by
        by_contra hcon
        push_neg at hcon
        nlinarith [norm_nonneg ξ]
      have hn : ‖ξ‖ ≤ τ := by rw [hτ]; nlinarith
      have hC0 : 0 ≤ M ^ 2 + kp * F := by positivity
      calc ‖ξ‖ * ‖Complex.log (1 + z) + (a : ℂ) / (ξ ^ 2 + 1)‖
          ≤ τ * ((M ^ 2 + kp * F) / τ ^ 2) :=
            mul_le_mul hn hsum (norm_nonneg _) hτ0.le
        _ = (M ^ 2 + kp * F) / τ := by field_simp
        _ ≤ 2 * (M ^ 2 + kp * F) / (1 + ξ.re ^ 2) := by
            rw [div_le_div_iff₀ hτ0 hpos]
            nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hmono)]
  -- the compact part
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt T₀ := ⟨_, rfl⟩
  have hT₀0 : 0 ≤ T₀ := by linarith
  obtain ⟨K₀, hK₀d⟩ : ∃ K₀ : Set ℂ, K₀ = (fun x : ℝ => (x : ℂ)) '' Icc (-R) R := ⟨_, rfl⟩
  have hK₀ : IsCompact K₀ := by rw [hK₀d]; exact isCompact_Icc.image continuous_ofReal
  have hG3 := W.G3_factor.1
  have hH4 := W.kd.H4_differentiable
  obtain ⟨U, hUd⟩ : ∃ U : Set ℂ,
      U = {ξ | H4 k b ξ₁ ξ ≠ 0} ∩ (Ered k b kp ξ₁ ζ₁ β) ⁻¹' slitPlane := ⟨_, rfl⟩
  have hU1 : IsOpen {ξ : ℂ | H4 k b ξ₁ ξ ≠ 0} := isOpen_ne_fun hH4.continuous continuous_const
  have hEc : ContinuousOn (Ered k b kp ξ₁ ζ₁ β) {ξ : ℂ | H4 k b ξ₁ ξ ≠ 0} := by
    unfold Ered
    exact hG3.continuous.continuousOn.div hH4.continuous.continuousOn fun ξ h => h
  have hUo : IsOpen U := by rw [hUd]; exact hEc.isOpen_inter_preimage hU1 isOpen_slitPlane
  have hK₀U : K₀ ⊆ U := by
    rw [hK₀d, hUd]
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨v₁, hv₁, e₁⟩ := W.kd.H4_real x
    obtain ⟨v, hv, e⟩ := W.Efun_real x
    refine ⟨?_, ?_⟩
    · show H4 k b ξ₁ (x : ℂ) ≠ 0
      rw [e₁]; exact_mod_cast hv₁.ne
    · show Ered k b kp ξ₁ ζ₁ β (x : ℂ) ∈ slitPlane
      rw [e]; exact Complex.ofReal_mem_slitPlane.mpr hv
  obtain ⟨δ, hδ, hδU⟩ := hK₀.exists_cthickening_subset_open hUo hK₀U
  obtain ⟨σ₀, hσ₀d⟩ : ∃ σ₀ : ℝ, σ₀ = min δ (1 / 2) := ⟨_, rfl⟩
  have hσ₀ : 0 < σ₀ := by rw [hσ₀d]; exact lt_min hδ (by norm_num)
  have hσ₀h : σ₀ ≤ 1 / 2 := by rw [hσ₀d]; exact min_le_right _ _
  have hσ₀δ : σ₀ ≤ δ := by rw [hσ₀d]; exact min_le_left _ _
  have hre2 : ∀ ξ : ℂ, ξ.re ^ 2 ≤ ‖ξ‖ ^ 2 := fun ξ =>
    sq_le_sq' (by linarith [abs_le.mp (Complex.abs_re_le_norm ξ)])
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm ξ))
  have hin : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → ‖ξ‖ ^ 2 ≤ T₀ → ξ ∈ U := by
    intro ξ him hn
    apply hδU
    refine Metric.mem_cthickening_of_dist_le ξ (ξ.re : ℂ) δ K₀ ?_ ?_
    · rw [hK₀d]
      refine ⟨ξ.re, ?_, rfl⟩
      rw [mem_Icc, ← abs_le, hR]
      exact Real.abs_le_sqrt ((hre2 ξ).trans hn)
    · rw [Complex.dist_eq]
      have e : ξ - (ξ.re : ℂ) = (ξ.im : ℂ) * I := by apply Complex.ext <;> simp
      rw [e, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      exact him.trans hσ₀δ
  obtain ⟨N, hNd⟩ : ∃ N : Set ℂ, N = closedBall (0 : ℂ) R ∩ {ξ | |ξ.im| ≤ σ₀} := ⟨_, rfl⟩
  have hN : IsCompact N := by
    rw [hNd]
    exact (isCompact_closedBall 0 R).inter_right
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hNmem : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → ‖ξ‖ ^ 2 ≤ T₀ → ξ ∈ N := by
    intro ξ him hn
    rw [hNd]
    refine ⟨?_, him⟩
    rw [mem_closedBall, dist_zero_right, hR]
    have := Real.abs_le_sqrt hn
    rwa [abs_of_nonneg (norm_nonneg ξ)] at this
  have hNsub : ∀ ξ ∈ N, |ξ.im| ≤ σ₀ ∧ ‖ξ‖ ^ 2 ≤ T₀ := by
    intro ξ hξ
    rw [hNd] at hξ
    refine ⟨hξ.2, ?_⟩
    have h1 : ‖ξ‖ ≤ R := by simpa using hξ.1
    have h2 : R ^ 2 = T₀ := by rw [hR]; exact Real.sq_sqrt hT₀0
    nlinarith [norm_nonneg ξ]
  have hdℓ : ∀ ξ ∈ N, DifferentiableAt ℂ (ellF k b kp ξ₁ ζ₁ β) ξ := by
    intro ξ hξ
    obtain ⟨him, hn⟩ := hNsub ξ hξ
    have hU := hin ξ him hn
    rw [hUd] at hU
    have hE : DifferentiableAt ℂ (Ered k b kp ξ₁ ζ₁ β) ξ := (hG3 ξ).div (hH4 ξ) hU.1
    exact hE.clog hU.2
  have hdm : ∀ ξ ∈ N, DifferentiableAt ℂ (mF k b kp ξ₁ ζ₁ β) ξ := by
    intro ξ hξ
    obtain ⟨him, hn⟩ := hNsub ξ hξ
    have hne : ξ ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero (him.trans hσ₀h)
    have h2 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 + 1) ξ := by fun_prop
    have h1 : DifferentiableAt ℂ (fun ξ : ℂ => (a : ℂ) / (ξ ^ 2 + 1)) ξ :=
      (differentiableAt_const _).div h2 hne
    have e : mF k b kp ξ₁ ζ₁ β
        = fun ξ : ℂ => ξ * (ellF k b kp ξ₁ ζ₁ β ξ + (a : ℂ) / (ξ ^ 2 + 1)) := by
      funext z; rw [ha]; rfl
    rw [e]
    exact differentiableAt_id.mul ((hdℓ ξ hξ).add h1)
  obtain ⟨C₁, hC₁⟩ := hN.exists_bound_of_continuousOn
    (fun ξ hξ => (hdℓ ξ hξ).continuousAt.continuousWithinAt)
  obtain ⟨C₂, hC₂⟩ := hN.exists_bound_of_continuousOn
    (fun ξ hξ => (hdm ξ hξ).continuousAt.continuousWithinAt)
  obtain ⟨Ct, hCt⟩ : ∃ Ct : ℝ,
      Ct = (|C₁| + |C₂|) * (1 + T₀) + 3 * M + 2 * (M ^ 2 + kp * F) + 1 := ⟨_, rfl⟩
  have hfar0 : 0 ≤ 2 * (M ^ 2 + kp * F) := by positivity
  have hnear0 : 0 ≤ (|C₁| + |C₂|) * (1 + T₀) := by positivity
  have hCt0 : 0 < Ct := by rw [hCt]; linarith
  refine ⟨σ₀, Ct / kp, W, hσ₀, hσ₀h, by positivity, fun ξ him => ?_⟩
  have hck : Ct / kp * kp = Ct := div_mul_cancel₀ _ hkp.ne'
  rw [hck]
  have hpos : 0 < 1 + ξ.re ^ 2 := by positivity
  rcases le_total (‖ξ‖ ^ 2) T₀ with hn | hn
  · have hU := hin ξ him hn
    rw [hUd] at hU
    have hmem := hNmem ξ him hn
    have hre : ξ.re ^ 2 ≤ T₀ := (hre2 ξ).trans hn
    have key : ∀ C : ℝ, C ≤ |C₁| + |C₂| → C ≤ Ct / (1 + ξ.re ^ 2) := by
      intro C hC
      rw [le_div_iff₀ hpos]
      have h1 : C * (1 + ξ.re ^ 2) ≤ (|C₁| + |C₂|) * (1 + T₀) := by
        have hs : 0 ≤ |C₁| + |C₂| := by positivity
        nlinarith [mul_nonneg hs (sub_nonneg.mpr hre), mul_le_mul_of_nonneg_right hC hpos.le]
      rw [hCt]; linarith
    refine ⟨hU.1, hU.2, ?_, ?_⟩
    · exact key _ ((hC₁ ξ hmem).trans (by linarith [le_abs_self C₁, abs_nonneg C₂]))
    · exact key _ ((hC₂ ξ hmem).trans (by linarith [le_abs_self C₂, abs_nonneg C₁]))
  · obtain ⟨hH, hs, h1, h2⟩ := far ξ (him.trans hσ₀h) hn
    refine ⟨hH, hs, h1.trans ?_, h2.trans ?_⟩
    · exact div_le_div_of_nonneg_right (by rw [hCt]; linarith) hpos.le
    · exact div_le_div_of_nonneg_right (by rw [hCt]; nlinarith) hpos.le

section mu

variable {σ₀ c : ℝ} (S : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c)
include S

theorem lorentz_den {ξ : ℂ} (him : |ξ.im| ≤ 1 / 2) {μ : ℝ} (hμ : 1 ≤ μ) :
    ξ.re ^ 2 + 3 / 4 ≤ ‖ξ ^ 2 + (μ : ℂ) ^ 2‖ := by
  have h1 : (ξ ^ 2 + (μ : ℂ) ^ 2).re = ξ.re ^ 2 - ξ.im ^ 2 + μ ^ 2 := by
    simp [sq, Complex.mul_re]
  have h2 := Complex.re_le_norm (ξ ^ 2 + (μ : ℂ) ^ 2)
  have h3 : ξ.im ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp him
    nlinarith
  rw [h1] at h2
  nlinarith

set_option maxHeartbeats 1600000 in
theorem WeakStrip.mMu_diff {μ : ℝ} (hμ : 1 ≤ μ) : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ →
    DifferentiableAt ℂ (mMu (ellF k b kp ξ₁ ζ₁ β) (aCoef b kp ξ₁ ζ₁ β) μ) ξ := by
  intro ξ hξ
  have him : |ξ.im| ≤ 1 / 2 := hξ.trans S.hσh
  have hne : ξ ^ 2 + (μ : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have := lorentz_den S him hμ
    rw [h0, norm_zero] at this
    nlinarith [sq_nonneg ξ.re]
  have h2 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 + (μ : ℂ) ^ 2) ξ :=
    (differentiableAt_fun_id.pow 2).add (differentiableAt_const _)
  have h1 : DifferentiableAt ℂ (fun ξ : ℂ => (1 : ℂ) / (ξ ^ 2 + (μ : ℂ) ^ 2)) ξ :=
    (differentiableAt_const _).div h2 hne
  have h0 : DifferentiableAt ℂ (fun ξ : ℂ => ξ) ξ := differentiableAt_fun_id
  have h3 : DifferentiableAt ℂ (fun ξ : ℂ => ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ)
      * ((1 : ℂ) / (ξ ^ 2 + (μ : ℂ) ^ 2))) ξ := (differentiableAt_const _).mul h1
  have h4 : DifferentiableAt ℂ (fun ξ : ℂ => ellF k b kp ξ₁ ζ₁ β ξ) ξ := S.ell_diff ξ hξ
  have h5 := h0.mul (h4.add h3)
  have e : mMu (ellF k b kp ξ₁ ζ₁ β) (aCoef b kp ξ₁ ζ₁ β) μ
      = fun ξ : ℂ => ξ * (ellF k b kp ξ₁ ζ₁ β ξ + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ)
      * ((1 : ℂ) / (ξ ^ 2 + (μ : ℂ) ^ 2))) := by
    funext z; rfl
  rw [e]
  exact h5

theorem WeakStrip.mMu_bdd {μ : ℝ} (hμ : 1 ≤ μ) : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ →
    ‖mMu (ellF k b kp ξ₁ ζ₁ β) (aCoef b kp ξ₁ ζ₁ β) μ ξ‖
      ≤ (c * kp + |aCoef b kp ξ₁ ζ₁ β| * (8 / 3 * μ ^ 2)) / (1 + ξ.re ^ 2) := by
  intro ξ hξ
  have him : |ξ.im| ≤ 1 / 2 := hξ.trans S.hσh
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = aCoef b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  rw [← ha]
  have d1 := lorentz_den S him hμ
  have d2 := lorentz_den S him (le_refl (1 : ℝ))
  have e1 : ((1 : ℝ) : ℂ) ^ 2 = 1 := by norm_num
  rw [e1] at d2
  have hx0 : 0 ≤ ξ.re ^ 2 := sq_nonneg _
  have n1 : ξ ^ 2 + (μ : ℂ) ^ 2 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at d1; linarith
  have n2 : ξ ^ 2 + 1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at d2; linarith
  have e : mMu (ellF k b kp ξ₁ ζ₁ β) a μ ξ = mF k b kp ξ₁ ζ₁ β ξ
      + (a : ℂ) * (ξ * (((1 : ℂ) - (μ : ℂ) ^ 2) / ((ξ ^ 2 + (μ : ℂ) ^ 2) * (ξ ^ 2 + 1)))) := by
    unfold mMu mF psiF
    rw [← ha]
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hm := S.m_bdd ξ hξ
  have hpos : 0 < 1 + ξ.re ^ 2 := by positivity
  have hnξ : ‖ξ‖ ≤ |ξ.re| + 1 / 2 := (Complex.norm_le_abs_re_add_abs_im ξ).trans (by linarith)
  have hnum : ‖(1 : ℂ) - (μ : ℂ) ^ 2‖ ≤ μ ^ 2 := by
    have e2 : (1 : ℂ) - (μ : ℂ) ^ 2 = ((1 - μ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hsecond : ‖ξ * (((1 : ℂ) - (μ : ℂ) ^ 2) / ((ξ ^ 2 + (μ : ℂ) ^ 2) * (ξ ^ 2 + 1)))‖
      ≤ 8 / 3 * μ ^ 2 / (1 + ξ.re ^ 2) := by
    rw [norm_mul, norm_div, norm_mul]
    have hD : 0 < ‖ξ ^ 2 + (μ : ℂ) ^ 2‖ * ‖ξ ^ 2 + 1‖ :=
      mul_pos (by linarith) (by linarith)
    rw [← mul_div_assoc, div_le_div_iff₀ hD hpos]
    have hab : |ξ.re| ≤ ξ.re ^ 2 + 1 / 4 := by
      have := sq_nonneg (|ξ.re| - 1 / 2)
      rw [sub_sq, sq_abs] at this
      linarith
    have b1 : ‖ξ‖ ≤ 2 * (ξ.re ^ 2 + 3 / 4) := by linarith
    have b2 : ‖ξ‖ ≤ 2 * ‖ξ ^ 2 + (μ : ℂ) ^ 2‖ := by linarith
    have b3 : 3 / 4 * (1 + ξ.re ^ 2) ≤ ‖ξ ^ 2 + 1‖ := by linarith
    have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg _
    calc ‖ξ‖ * ‖(1 : ℂ) - (μ : ℂ) ^ 2‖ * (1 + ξ.re ^ 2)
        ≤ (2 * ‖ξ ^ 2 + (μ : ℂ) ^ 2‖) * μ ^ 2 * (4 / 3 * ‖ξ ^ 2 + 1‖) := by
          have := mul_le_mul b2 hnum (norm_nonneg _) (by positivity)
          exact mul_le_mul this (by linarith) hpos.le (by positivity)
      _ = 8 / 3 * μ ^ 2 * (‖ξ ^ 2 + (μ : ℂ) ^ 2‖ * ‖ξ ^ 2 + 1‖) := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_div]
  have h3 := mul_le_mul_of_nonneg_left hsecond (abs_nonneg a)
  have e3 : |a| * (8 / 3 * μ ^ 2 / (1 + ξ.re ^ 2)) = |a| * (8 / 3 * μ ^ 2) / (1 + ξ.re ^ 2) := by
    ring
  rw [e3] at h3
  linarith

end mu

/-! ### Weak-pinning data in the explicit regime -/

section soft

variable (S : SoftData k b kp ξ₁ ζ₁ β)
include S

theorem SoftData.weakData : WeakData k b kp ξ₁ ζ₁ β (1 / kp) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hq := S.beta_sq_le
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  obtain ⟨hC0, hC1⟩ := S.Psi0_c_bounds
  have e2 := S.kd.Dt0_c S.root
  have e1 := S.Psi0_c
  have hκ : kp / k ≤ 1 / 200 := by
    rw [div_le_div_iff₀ hk (by norm_num)]; linarith [S.hN]
  have hkD : kp * Dc k ξ₁ ζ₁ β ≤ 7.32 / 200 := by
    calc kp * Dc k ξ₁ ζ₁ β ≤ kp * (7.32 / k) := mul_le_mul_of_nonneg_left hD1 hkp.le
      _ = 7.32 * (kp / k) := by ring
      _ ≤ 7.32 / 200 := by linarith
  have hkD0 : 0 ≤ kp * Dc k ξ₁ ζ₁ β := mul_nonneg hkp.le hD0
  have hca : ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 = kp * Dc k ξ₁ ζ₁ β := by unfold Dc; linarith
  have hone : 1 / kp * kp = 1 := div_mul_cancel₀ _ hkp.ne'
  refine ⟨S.kd, S.hβ, ?_, S.root, ?_, by positivity, by rw [hone], ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    nlinarith
  · have hξ := S.kd.hξ
    have hζ := S.kd.hζ
    by_contra hcon
    push_neg at hcon
    nlinarith
  · rw [hone, hca, abs_of_nonneg hkD0]; linarith
  · rw [hone]
    have e3 : ζ₁ ^ 2 * β ^ 2 = kp * (Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) - ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β) := by
      unfold Dc; linear_combination ζ₁ ^ 2 * e2 - e1
    rw [e3]
    have hcD : 0 ≤ ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β := mul_nonneg (sq_nonneg _) hD0
    calc kp * (Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) - ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β)
        ≤ kp * (50.8 / k) := mul_le_mul_of_nonneg_left (by linarith) hkp.le
      _ = 50.8 * (kp / k) := by ring
      _ ≤ 1 := by linarith

/-- `|a| ≤ 7.32 k_p / k` for the coefficient of the `1/ξ²` tail. -/
theorem SoftData.aCoef_abs : |aCoef (b := b) kp ξ₁ ζ₁ β| ≤ 7.32 * (kp / k) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hb := S.kd.hb
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  have e2 := S.kd.Dt0_c S.root
  have hca : ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 = kp * Dc k ξ₁ ζ₁ β := by unfold Dc; linarith
  have h1 : kp / b ≤ 4 * (kp / k) := by
    rw [div_le_iff₀ hb]
    have : kp / k * (k / 4) ≤ kp / k * b :=
      mul_le_mul_of_nonneg_left S.hb4 (by positivity)
    have e : kp / k * (k / 4) = kp / 4 := by field_simp
    nlinarith
  have h2 : kp * Dc k ξ₁ ζ₁ β ≤ 7.32 * (kp / k) := by
    calc kp * Dc k ξ₁ ζ₁ β ≤ kp * (7.32 / k) := mul_le_mul_of_nonneg_left hD1 hkp.le
      _ = 7.32 * (kp / k) := by ring
  have h3 : 0 ≤ kp * Dc k ξ₁ ζ₁ β := mul_nonneg hkp.le hD0
  have h4 : 0 ≤ kp / b := by positivity
  have h5 : 0 ≤ kp / k := by positivity
  unfold aCoef
  rw [hca, abs_le]
  constructor <;> linarith

end soft

end LatticeFracture

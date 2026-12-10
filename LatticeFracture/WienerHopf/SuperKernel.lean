/-
# The kernel of the supersonic (intersonic) crack

Bilinear chain with small-stretch stiffness `k` and large-stretch stiffness `k₁`, at a
speed with `k₁ < b = m w² < k`.  Ahead of the tip the chain is stiff and glued (symbol
`gC k b kp = (ξ² - ζ₁²) G2`, with the real bonded roots `±ζ₁`); behind it the bonds are soft
and the crack is faster than their sound speed, so the symbol `hC k₁ b = ξ² qF k₁ b` has no
real zero except the double zero at the origin: no wave can follow the tip.

The normalised kernel `G2 / qF k₁ b` is positive on the real axis, tends to `1` at infinity,
and has a logarithm bounded by `K / (1 + (Re ξ)²)` on a strip; hence it factorizes.
-/
import LatticeFracture.WienerHopf.Factor
import LatticeFracture.WienerHopf.Profile

namespace LatticeFracture

open Complex Set Filter Topology

/-- A function that is positive on the real axis and close to `1` far away has a bounded
logarithm on a strip. -/
theorem strip_log_gen {M : ℂ → ℂ} {U₀ : Set ℂ} (hU : IsOpen U₀) (hM : ContinuousOn M U₀)
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ U₀ ∧ ∃ v : ℝ, 0 < v ∧ M (x : ℂ) = (v : ℂ))
    {X K₁ : ℝ} (hX1 : 1 ≤ X)
    (hfar : ∀ ξ : ℂ, |ξ.im| ≤ 1 / 2 → X ≤ |ξ.re| →
      ξ ∈ U₀ ∧ ‖M ξ - 1‖ ≤ K₁ / ξ.re ^ 2 ∧ ‖M ξ - 1‖ ≤ 1 / 2) :
    ∃ σ K : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ ∀ ξ : ℂ, |ξ.im| ≤ σ →
      ξ ∈ U₀ ∧ M ξ ∈ slitPlane ∧ ‖Complex.log (M ξ)‖ ≤ K / (1 + ξ.re ^ 2) := by
  set O : Set ℂ := U₀ ∩ M ⁻¹' slitPlane with hO
  have hOopen : IsOpen O := hM.isOpen_inter_preimage hU isOpen_slitPlane
  set Kset : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (-X) X with hKset
  have hKc : IsCompact Kset := isCompact_Icc.image continuous_ofReal
  have hKO : Kset ⊆ O := by
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨hx, v, hv, ev⟩ := hreal x
    refine ⟨hx, ?_⟩
    show M (x : ℂ) ∈ slitPlane
    rw [ev]; exact ofReal_mem_slitPlane.mpr hv
  obtain ⟨δ, hδ, hδO⟩ := hKc.exists_cthickening_subset_open hOopen hKO
  set σ : ℝ := min δ (1 / 2) with hσ
  have hσ0 : 0 < σ := lt_min hδ (by norm_num)
  have hσδ : σ ≤ δ := min_le_left _ _
  have hσh : σ ≤ 1 / 2 := min_le_right _ _
  set R : Set ℂ := Icc (-X) X ×ℂ Icc (-σ) σ with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRO : R ⊆ O := by
    intro ξ hξ
    apply hδO
    have hre : ξ.re ∈ Icc (-X) X := hξ.1
    have him : ξ.im ∈ Icc (-σ) σ := hξ.2
    refine Metric.mem_cthickening_of_dist_le ξ (ξ.re : ℂ) δ Kset ⟨ξ.re, hre, rfl⟩ ?_
    rw [Complex.dist_eq]
    have e : ξ - (ξ.re : ℂ) = (ξ.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨him.1, him.2⟩).trans hσδ
  have hlogc : ContinuousOn (fun ξ => Complex.log (M ξ)) R :=
    (hM.mono fun ξ hξ => (hRO hξ).1).clog fun ξ hξ => (hRO hξ).2
  obtain ⟨B, hB⟩ := hRc.exists_bound_of_continuousOn hlogc
  refine ⟨σ, max (B * (1 + X ^ 2)) (3 * K₁), hσ0, hσh, fun ξ him => ?_⟩
  by_cases hre : X ≤ |ξ.re|
  · obtain ⟨hH, hb1, hb2⟩ := hfar ξ (him.trans hσh) hre
    refine ⟨hH, ?_, ?_⟩
    · have : M ξ = 1 + (M ξ - 1) := by ring
      rw [this]
      exact mem_slitPlane_of_norm_lt_one (by linarith)
    · have hlog := Complex.norm_log_one_add_half_le_self hb2
      have e : (1 : ℂ) + (M ξ - 1) = M ξ := by ring
      rw [e] at hlog
      have hx2 : 1 ≤ ξ.re ^ 2 := by
        have : 1 ≤ |ξ.re| := hX1.trans hre
        rw [← sq_abs]; nlinarith
      have hK₁ : 0 ≤ K₁ := by
        have := (norm_nonneg _).trans hb1
        have h2 : 0 < ξ.re ^ 2 := by linarith
        by_contra hneg
        have : K₁ / ξ.re ^ 2 < 0 := div_neg_of_neg_of_pos (not_le.mp hneg) h2
        linarith
      have h1 : K₁ / ξ.re ^ 2 ≤ 2 * K₁ / (1 + ξ.re ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc ‖Complex.log (M ξ)‖ ≤ 3 / 2 * ‖M ξ - 1‖ := hlog
        _ ≤ 3 / 2 * (2 * K₁ / (1 + ξ.re ^ 2)) := by
            gcongr; exact hb1.trans h1
        _ = 3 * K₁ / (1 + ξ.re ^ 2) := by ring
        _ ≤ max (B * (1 + X ^ 2)) (3 * K₁) / (1 + ξ.re ^ 2) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hre' : |ξ.re| < X := not_le.mp hre
    have hξR : ξ ∈ R :=
      ⟨⟨(abs_lt.mp hre').1.le, (abs_lt.mp hre').2.le⟩, ⟨(abs_le.mp him).1, (abs_le.mp him).2⟩⟩
    have hξO := hRO hξR
    refine ⟨hξO.1, hξO.2, ?_⟩
    have hx2 : ξ.re ^ 2 ≤ X ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre'.le 2
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ξ hξR)
    calc ‖Complex.log (M ξ)‖ ≤ B := hB ξ hξR
      _ ≤ B * (1 + X ^ 2) / (1 + ξ.re ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ max (B * (1 + X ^ 2)) (3 * K₁) / (1 + ξ.re ^ 2) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Above its sound speed the free chain symbol is negative on the real axis. -/
theorem qF_real_neg {k₁ b : ℝ} (hk₁ : 0 < k₁) (hkb : k₁ < b) (x : ℝ) :
    ∃ v : ℝ, v < 0 ∧ qF k₁ b (x : ℂ) = (v : ℂ) := by
  by_cases hx : x = 0
  · refine ⟨k₁ - b, by linarith, ?_⟩
    rw [hx, ofReal_zero, qF_zero]; push_cast; ring
  · have hx2 : 0 < x ^ 2 := by positivity
    have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    have hneg : 2 * k₁ * (1 - Real.cos x) - b * x ^ 2 < 0 := by nlinarith
    refine ⟨(2 * k₁ * (1 - Real.cos x) - b * x ^ 2) / x ^ 2, div_neg_of_neg_of_pos hneg hx2, ?_⟩
    have h1 := hC_eq k₁ b (x : ℂ)
    rw [hC_ofReal] at h1
    have hxc : (x : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hx)
    apply mul_left_cancel₀ hxc
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
    rw [← h1, ofReal_div, ofReal_pow, mul_div_cancel₀ _ hxc]

/-- The normalised kernel of the supersonic crack. -/
noncomputable def Ksup (k k₁ b kp ζ₁ : ℝ) (ξ : ℂ) : ℂ := G2 k b kp ζ₁ ξ / qF k₁ b ξ

section data

variable {k b kp ξ₁ ζ₁ k₁ : ℝ} (h : KernelData k b kp ξ₁ ζ₁)
include h

set_option maxHeartbeats 1000000 in
/-- Far from the origin the supersonic kernel is close to `1`. -/
theorem KernelData.super_far (hk₁ : 0 < k₁) (hle : k₁ ≤ k) :
    ∃ X K₁ : ℝ, 1 ≤ X ∧ ∀ ξ : ℂ, |ξ.im| ≤ 1 / 2 → X ≤ |ξ.re| →
      qF k₁ b ξ ≠ 0 ∧ ‖Ksup k k₁ b kp ζ₁ ξ - 1‖ ≤ K₁ / ξ.re ^ 2 ∧
        ‖Ksup k k₁ b kp ζ₁ ξ - 1‖ ≤ 1 / 2 := by
  have hb := h.hb
  have hkp := h.hkp
  set Kn : ℝ := 4 * (kp + 8 * (k - k₁) + ζ₁ ^ 2 * (2 * b)) / b with hKn
  have hKn0 : 0 ≤ Kn := by
    have : 0 ≤ k - k₁ := by linarith
    positivity
  set X : ℝ := 1 + 16 * k₁ / b + 2 * ζ₁ ^ 2 + 2 * Kn with hX
  have hkb : 0 ≤ 16 * k₁ / b := by positivity
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith [sq_nonneg ζ₁]
  refine ⟨X, Kn, hX1, fun ξ him hre => ?_⟩
  set n : ℝ := ‖ξ‖ with hn
  have hren : |ξ.re| ≤ n := Complex.abs_re_le_norm ξ
  have hXn : X ≤ n := hre.trans hren
  have hn1 : 1 ≤ n := hX1.trans hXn
  have hN : X ≤ n ^ 2 := by nlinarith
  have hre2 : 0 < ξ.re ^ 2 := by
    have : 0 < |ξ.re| := by linarith
    have := abs_pos.mp this
    positivity
  have hre2n : ξ.re ^ 2 ≤ n ^ 2 := by
    rw [← sq_abs ξ.re]
    exact pow_le_pow_left₀ (abs_nonneg _) hren 2
  have hN1 : 16 * k₁ / b ≤ n ^ 2 := by rw [hX] at hN; nlinarith [sq_nonneg ζ₁]
  have hN1' : 16 * k₁ ≤ b * n ^ 2 := by
    rw [div_le_iff₀ hb] at hN1; linarith
  have hN2 : 2 * ζ₁ ^ 2 ≤ n ^ 2 := by rw [hX] at hN; nlinarith [sq_nonneg ζ₁]
  have hN5 : 2 * Kn ≤ n ^ 2 := by rw [hX] at hN; nlinarith [sq_nonneg ζ₁]
  have hn2 : 0 < n ^ 2 := by positivity
  have nsq : ‖ξ ^ 2‖ = n ^ 2 := by rw [norm_pow]
  have h3 : ‖1 - Complex.cos ξ‖ ≤ 4 := by
    have := norm_sub_le (1 : ℂ) (Complex.cos ξ)
    have := norm_cos_le_three him
    simp only [norm_one] at *
    linarith
  have hcosb : ‖2 * (k₁ : ℂ) * (1 - Complex.cos ξ)‖ ≤ 8 * k₁ := by
    rw [norm_mul, norm_mul]
    have h1 : ‖(2 : ℂ)‖ = 2 := by simp
    have h2 : ‖(k₁ : ℂ)‖ = k₁ := Complex.norm_of_nonneg hk₁.le
    rw [h1, h2]
    nlinarith
  have hbξ : ‖(b : ℂ) * ξ ^ 2‖ = b * n ^ 2 := by
    rw [norm_mul, nsq, Complex.norm_of_nonneg hb.le]
  have hC_lo : b / 2 * n ^ 2 ≤ ‖hC k₁ b ξ‖ := hC_lower hk₁ hb him hN1'
  have hC_hi : ‖hC k₁ b ξ‖ ≤ 2 * b * n ^ 2 := by
    have : ‖hC k₁ b ξ‖ ≤ ‖2 * (k₁ : ℂ) * (1 - Complex.cos ξ)‖ + ‖(b : ℂ) * ξ ^ 2‖ := by
      unfold hC; exact norm_sub_le _ _
    rw [hbξ] at this
    nlinarith
  have hq := hC_eq k₁ b ξ
  have hqn : ‖hC k₁ b ξ‖ = n ^ 2 * ‖qF k₁ b ξ‖ := by rw [hq, norm_mul, nsq]
  have hq_lo : b / 2 ≤ ‖qF k₁ b ξ‖ := by
    rw [hqn] at hC_lo
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hn2]
  have hq_hi : ‖qF k₁ b ξ‖ ≤ 2 * b := by
    rw [hqn] at hC_hi
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hn2]
  have hq0 : qF k₁ b ξ ≠ 0 := by
    rw [← norm_pos_iff]; linarith
  have hA_lo : n ^ 2 / 2 ≤ ‖ξ ^ 2 - (ζ₁ : ℂ) ^ 2‖ := by
    have := norm_sub_norm_le (ξ ^ 2) ((ζ₁ : ℂ) ^ 2)
    rw [nsq, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    linarith
  have hA : ξ ^ 2 - (ζ₁ : ℂ) ^ 2 ≠ 0 := by
    rw [← norm_pos_iff]; linarith
  have hfacG := h.gC_factor ξ
  unfold gC at hfacG
  have hden : (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * qF k₁ b ξ ≠ 0 := mul_ne_zero hA hq0
  have hM : Ksup k k₁ b kp ζ₁ ξ - 1
      = ((kp : ℂ) + (hC k b ξ - hC k₁ b ξ) + (ζ₁ : ℂ) ^ 2 * qF k₁ b ξ)
          / ((ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * qF k₁ b ξ) := by
    unfold Ksup
    rw [eq_div_iff hden, div_sub_one hq0, div_mul_eq_mul_div, div_eq_iff hq0]
    linear_combination (qF k₁ b ξ) * (hq - hfacG)
  have hdiff : hC k b ξ - hC k₁ b ξ = 2 * ((k - k₁ : ℝ) : ℂ) * (1 - Complex.cos ξ) := by
    unfold hC; push_cast; ring
  have hdn : ‖hC k b ξ - hC k₁ b ξ‖ ≤ 8 * (k - k₁) := by
    rw [hdiff, norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith)]
    have h1 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h1]
    have : 0 ≤ k - k₁ := by linarith
    nlinarith
  have hnum : ‖(kp : ℂ) + (hC k b ξ - hC k₁ b ξ) + (ζ₁ : ℂ) ^ 2 * qF k₁ b ξ‖
      ≤ kp + 8 * (k - k₁) + ζ₁ ^ 2 * (2 * b) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hdn)) ?_)
    · rw [Complex.norm_of_nonneg hkp.le]
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left hq_hi (sq_nonneg _)
  have hnum0 : 0 ≤ kp + 8 * (k - k₁) + ζ₁ ^ 2 * (2 * b) := (norm_nonneg _).trans hnum
  have hbound : ‖Ksup k k₁ b kp ζ₁ ξ - 1‖ ≤ Kn / n ^ 2 := by
    rw [hM, norm_div, norm_mul]
    calc _ ≤ (kp + 8 * (k - k₁) + ζ₁ ^ 2 * (2 * b)) / (n ^ 2 / 2 * (b / 2)) :=
          div_le_div₀ hnum0 hnum (by positivity) (mul_le_mul hA_lo hq_lo (by positivity)
            (norm_nonneg _))
      _ = Kn / n ^ 2 := by rw [hKn]; field_simp; ring
  refine ⟨hq0, hbound.trans (div_le_div_of_nonneg_left hKn0 hre2 hre2n), hbound.trans ?_⟩
  rw [div_le_iff₀ hn2]; linarith

/-- **Factorization of the supersonic kernel.** -/
theorem KernelData.super_factorization (hk₁ : 0 < k₁) (hkb : k₁ < b) :
    ∃ (σ B : ℝ) (Lp Lm : ℂ → ℂ), 0 < σ ∧ σ ≤ 1 / 2 ∧
      (∀ ξ : ℂ, -σ < ξ.im → DifferentiableAt ℂ Lp ξ) ∧
      (∀ ξ : ℂ, ξ.im < σ → DifferentiableAt ℂ Lm ξ) ∧
      (∀ ξ : ℂ, -(σ / 2) ≤ ξ.im → ‖Lp ξ‖ ≤ B) ∧
      (∀ ξ : ℂ, ξ.im ≤ σ / 2 → ‖Lm ξ‖ ≤ B) ∧
      ∀ ξ : ℂ, |ξ.im| < σ → qF k₁ b ξ ≠ 0 ∧
        G2 k b kp ζ₁ ξ = qF k₁ b ξ * cexp (Lp ξ) * cexp (Lm ξ) := by
  have hle : k₁ ≤ k := by linarith [h.hbk]
  obtain ⟨X, K₁, hX1, hfar⟩ := h.super_far hk₁ hle
  have hqc : Continuous (qF k₁ b) := (qF_differentiable k₁ b).continuous
  have hU : IsOpen {ξ : ℂ | qF k₁ b ξ ≠ 0} := isOpen_ne_fun hqc continuous_const
  have hMc : ContinuousOn (Ksup k k₁ b kp ζ₁) {ξ : ℂ | qF k₁ b ξ ≠ 0} := by
    unfold Ksup
    exact h.G2_differentiable.continuous.continuousOn.div hqc.continuousOn fun ξ hξ => hξ
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ {ξ : ℂ | qF k₁ b ξ ≠ 0} ∧
      ∃ v : ℝ, 0 < v ∧ Ksup k k₁ b kp ζ₁ (x : ℂ) = (v : ℂ) := by
    intro x
    obtain ⟨vq, hvq, eq⟩ := qF_real_neg hk₁ hkb x
    obtain ⟨vg, hvg, eg⟩ := h.G2_real x
    refine ⟨?_, vg / vq, div_pos_of_neg_of_neg hvg hvq, ?_⟩
    · show qF k₁ b (x : ℂ) ≠ 0
      rw [eq, ofReal_ne_zero]; exact hvq.ne
    · unfold Ksup; rw [eq, eg]; push_cast; ring
  obtain ⟨σ, K, hσ, hσh, hstrip⟩ := strip_log_gen hU hMc hreal hX1 hfar
  have hd : ∀ ξ : ℂ, |ξ.im| ≤ σ →
      DifferentiableAt ℂ (fun ξ => Complex.log (Ksup k k₁ b kp ζ₁ ξ)) ξ := by
    intro ξ hξ
    obtain ⟨hH, hslit, -⟩ := hstrip ξ hξ
    have hM : DifferentiableAt ℂ (Ksup k k₁ b kp ζ₁) ξ := by
      unfold Ksup
      exact (h.G2_differentiable ξ).div (qF_differentiable k₁ b ξ) hH
    exact hM.clog hslit
  obtain ⟨Lp, Lm, hLp, hLm, hbp, hbm, -, hsum⟩ :=
    additive_split hσ hd (fun ξ hξ => (hstrip ξ hξ).2.2)
  refine ⟨σ, K / σ, Lp, Lm, hσ, hσh, hLp, hLm, hbp, hbm, fun ξ hξ => ?_⟩
  obtain ⟨hH, hslit, -⟩ := hstrip ξ hξ.le
  refine ⟨hH, ?_⟩
  have h1 : cexp (Lp ξ) * cexp (Lm ξ) = Ksup k k₁ b kp ζ₁ ξ := by
    rw [← Complex.exp_add, ← hsum ξ hξ, Complex.exp_log (slitPlane_ne_zero hslit)]
  rw [mul_assoc, h1]
  unfold Ksup
  rw [mul_comm, div_mul_cancel₀ _ hH]

end data

end LatticeFracture

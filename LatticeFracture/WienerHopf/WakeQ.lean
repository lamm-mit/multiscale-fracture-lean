/-
# The response behind the tip to a general plus function

For a function `Q` analytic and bounded above the line `Im ξ = -σ`, the transform
`PhiQ = -kp Q / hC` (the harmonic crack is `Q = Up`) is inverted behind the tip: line plus
wave with explicit coefficients (values of `NQ = -kp Q / H4` at `0`, `±ξ₁` and its slope at
`0`) plus the line integral at height `3`, which is at most `kp C₃ / (2.592 k) · e^{3η}`.
-/
import LatticeFracture.WienerHopf.WakeShift3
import LatticeFracture.WienerHopf.ForceRight

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- `pole_split` with the coefficient of the simple pole at `0` displayed. -/
theorem pole_split_explicit {N : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hN : DifferentiableOn ℂ N S) {c : ℂ} (hc : c ≠ 0) (h0 : (0 : ℂ) ∈ S) (h1 : c ∈ S)
    (h2 : -c ∈ S) :
    ∃ Ω : ℂ → ℂ, DifferentiableOn ℂ Ω S ∧ ∀ ξ : ℂ, ξ ≠ 0 → ξ ≠ c → ξ ≠ -c →
      N ξ / (ξ ^ 2 * (ξ ^ 2 - c ^ 2)) = Ω ξ + (-(N 0) / c ^ 2) / ξ ^ 2
        + (-(dslope N 0 0) / c ^ 2) / ξ
        + (N c / (2 * c ^ 3)) / (ξ - c) + (-(N (-c)) / (2 * c ^ 3)) / (ξ + c) := by
  set a : ℂ := -(N 0) / c ^ 2 with ha
  set α₁ : ℂ := -(dslope N 0 0) / c ^ 2 with hα
  set β₁ : ℂ := N c / (2 * c ^ 3) with hβ₁
  set β₂ : ℂ := -(N (-c)) / (2 * c ^ 3) with hβ₂
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc3 : (2 : ℂ) * c ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hc)
  set Q : ℂ → ℂ := fun ξ => a * ξ + α₁ * (ξ ^ 2 - c ^ 2) + β₁ * ξ * (ξ + c) + β₂ * ξ * (ξ - c)
    with hQ
  set g1 : ℂ → ℂ := fun ξ => dslope N 0 ξ - Q ξ with hg1
  set g2 : ℂ → ℂ := dslope g1 0 with hg2
  set g3 : ℂ → ℂ := dslope g2 c with hg3
  set Ω : ℂ → ℂ := dslope g3 (-c) with hΩ
  have hQd : Differentiable ℂ Q := by rw [hQ]; fun_prop
  have d0 : DifferentiableOn ℂ (dslope N 0) S :=
    (Complex.differentiableOn_dslope (hS.mem_nhds h0)).mpr hN
  have d1 : DifferentiableOn ℂ g1 S := d0.sub hQd.differentiableOn
  have d2 : DifferentiableOn ℂ g2 S := (Complex.differentiableOn_dslope (hS.mem_nhds h0)).mpr d1
  have d3 : DifferentiableOn ℂ g3 S := (Complex.differentiableOn_dslope (hS.mem_nhds h1)).mpr d2
  have d4 : DifferentiableOn ℂ Ω S := (Complex.differentiableOn_dslope (hS.mem_nhds h2)).mpr d3
  -- the chain of divisions
  have e0 : ∀ ξ, ξ * dslope N 0 ξ = N ξ - N 0 := by
    intro ξ; have := mul_dslope N 0 ξ; rwa [sub_zero] at this
  have g10 : g1 0 = 0 := by
    have hαc : α₁ * c ^ 2 = -(dslope N 0 0) := by rw [hα]; field_simp
    show dslope N 0 0 - (a * 0 + α₁ * ((0 : ℂ) ^ 2 - c ^ 2) + β₁ * 0 * (0 + c)
      + β₂ * 0 * (0 - c)) = 0
    linear_combination hαc
  have e1 : ∀ ξ, ξ * g2 ξ = g1 ξ := by
    intro ξ; have := mul_dslope g1 0 ξ; rwa [sub_zero, g10, sub_zero] at this
  -- `N - P₃ = ξ² g2`
  have key : ∀ ξ, ξ ^ 2 * g2 ξ = N ξ - (a * (ξ ^ 2 - c ^ 2) + α₁ * ξ * (ξ ^ 2 - c ^ 2)
      + β₁ * ξ ^ 2 * (ξ + c) + β₂ * ξ ^ 2 * (ξ - c)) := by
    intro ξ
    have h := e1 ξ
    have h' := e0 ξ
    have hN0 : N 0 = -(a * c ^ 2) := by rw [ha]; field_simp
    have : g1 ξ = dslope N 0 ξ - Q ξ := rfl
    rw [this, hQ] at h; beta_reduce at h
    linear_combination ξ * h + h' - hN0
  have g2c : g2 c = 0 := by
    have h := key c
    have : N c = β₁ * (2 * c ^ 3) := by rw [hβ₁]; field_simp
    have h3 : c ^ 2 * g2 c = 0 := by rw [h, this]; ring
    exact (mul_eq_zero.mp h3).resolve_left hc2
  have e2 : ∀ ξ, (ξ - c) * g3 ξ = g2 ξ := by
    intro ξ; have := mul_dslope g2 c ξ; rwa [g2c, sub_zero] at this
  have g3c : g3 (-c) = 0 := by
    have h := key (-c)
    have : N (-c) = -(β₂ * (2 * c ^ 3)) := by rw [hβ₂]; field_simp
    have h3 : (-c) ^ 2 * g2 (-c) = 0 := by rw [h, this]; ring
    have h4 : g2 (-c) = 0 := (mul_eq_zero.mp h3).resolve_left (by rw [neg_sq]; exact hc2)
    have h5 := e2 (-c)
    rw [h4] at h5
    have hne : (-c - c) ≠ 0 := by
      intro h
      apply hc
      have : -(2 : ℂ) * c = 0 := by linear_combination h
      simpa using this
    exact (mul_eq_zero.mp h5).resolve_left hne
  have e3 : ∀ ξ, (ξ + c) * Ω ξ = g3 ξ := by
    intro ξ; have := mul_dslope g3 (-c) ξ; rwa [g3c, sub_zero, sub_neg_eq_add] at this
  refine ⟨Ω, d4, fun ξ hξ0 hξc hξc' => ?_⟩
  have n1 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ0
  have n2 : ξ - c ≠ 0 := sub_ne_zero.mpr hξc
  have n3 : ξ + c ≠ 0 := by
    intro h; exact hξc' (eq_neg_of_add_eq_zero_left h)
  have n4 : ξ ^ 2 - c ^ 2 ≠ 0 := by
    have : ξ ^ 2 - c ^ 2 = (ξ - c) * (ξ + c) := by ring
    rw [this]; exact mul_ne_zero n2 n3
  have hfull : N ξ = ξ ^ 2 * (ξ - c) * (ξ + c) * Ω ξ + (a * (ξ ^ 2 - c ^ 2)
      + α₁ * ξ * (ξ ^ 2 - c ^ 2) + β₁ * ξ ^ 2 * (ξ + c) + β₂ * ξ ^ 2 * (ξ - c)) := by
    have := key ξ
    rw [← e2 ξ, ← e3 ξ] at this
    linear_combination -this
  rw [hfull]
  field_simp
  ring

/-- Transform of the response to the plus function `Q`. -/
noncomputable def PhiQ (k b kp : ℝ) (Q : ℂ → ℂ) (ξ : ℂ) : ℂ := -(kp * Q ξ) / hC k b ξ

/-- Its numerator after the poles on the real axis are divided out. -/
noncomputable def NQ (k b kp ξ₁ : ℝ) (Q : ℂ → ℂ) (ξ : ℂ) : ℂ := -(kp * Q ξ) / H4 k b ξ₁ ξ

theorem Phi_eq_PhiQ (k b kp : ℝ) (Lp : ℂ → ℂ) : Phi k b kp Lp = PhiQ k b kp (Up Lp) := rfl

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

/-- Far field of `PhiQ` for a bounded `Q`. -/
theorem WHData.PhiQ_far {Q : ℂ → ℂ} {Cq : ℝ} {ξ : ℂ} (hQ : ‖Q ξ‖ ≤ Cq) (h3 : |ξ.im| ≤ 3)
    (hre : 1 + 50 * k / b ≤ |ξ.re|) : ‖PhiQ k b kp Q ξ‖ ≤ (2 * kp * Cq / b) / |ξ.re| ^ 2 := by
  have hk := W.kd.hk
  have hb := W.kd.hb
  have hkp := W.kd.hkp
  have h50 : 0 ≤ 50 * k / b := by positivity
  have hx0 : 0 < |ξ.re| := by linarith
  have hlow := hC_far_band hk hb h3 hre
  have hH0 : 0 < ‖hC k b ξ‖ := lt_of_lt_of_le (by positivity) hlow
  have hCq : 0 ≤ Cq := (norm_nonneg _).trans hQ
  unfold PhiQ
  rw [norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg hkp.le,
    div_le_div_iff₀ hH0 (by positivity)]
  calc kp * ‖Q ξ‖ * |ξ.re| ^ 2 ≤ kp * Cq * |ξ.re| ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hkp.le) (by positivity)
    _ = 2 * kp * Cq / b * (b / 2 * |ξ.re| ^ 2) := by field_simp
    _ ≤ 2 * kp * Cq / b * ‖hC k b ξ‖ := mul_le_mul_of_nonneg_left hlow (by positivity)

set_option maxHeartbeats 1000000 in
/-- **Behind the tip: line plus wave plus the integral at height `3`.** -/
theorem WHData.wakeQ (hb1 : 81 / 100 * k ≤ b) {Q : ℂ → ℂ} {Cq : ℝ}
    (hQd : ∀ ξ : ℂ, -σ < ξ.im → DifferentiableAt ℂ Q ξ)
    (hQb : ∀ ξ : ℂ, -σ < ξ.im → ξ.im ≤ 3 → ‖Q ξ‖ ≤ Cq) {η : ℝ} (hη : η < 0) :
    invT (PhiQ k b kp Q) (-(σ / 4)) η
      = -(NQ k b kp ξ₁ Q 0) / (ξ₁ : ℂ) ^ 2 * η
        + -(dslope (NQ k b kp ξ₁ Q) 0 0) / (ξ₁ : ℂ) ^ 2 * I
        + NQ k b kp ξ₁ Q ξ₁ / (2 * (ξ₁ : ℂ) ^ 3) * (I * cexp (-(I * ξ₁ * η)))
        + -(NQ k b kp ξ₁ Q (-(ξ₁ : ℂ))) / (2 * (ξ₁ : ℂ) ^ 3)
          * (I * cexp (-(I * (-ξ₁ : ℝ) * η)))
        + invT (PhiQ k b kp Q) 3 η := by
  have hσ := W.hσ
  have hσh := W.hσh
  have hk := W.kd.hk
  have hb := W.kd.hb
  have hkp := W.kd.hkp
  have hξ₁ := W.kd.hξ
  have hτ : (0 : ℝ) < σ / 4 := by linarith
  set S : Set ℂ := {ξ : ℂ | -σ < ξ.im ∧ ξ.im < σ} with hSdef
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have hmem : ∀ x : ℝ, (x : ℂ) ∈ S := fun x => by
    show -σ < (x : ℂ).im ∧ (x : ℂ).im < σ
    simp only [ofReal_im]; constructor <;> linarith
  have hSabs : ∀ ξ : ℂ, ξ ∈ S → |ξ.im| < σ := fun ξ h => abs_lt.mpr h
  have hc : (ξ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hξ₁.ne'
  have hNd : DifferentiableOn ℂ (NQ k b kp ξ₁ Q) S := by
    intro ξ hξ
    have a1 : DifferentiableAt ℂ (fun ξ : ℂ => -((kp : ℂ) * Q ξ)) ξ :=
      ((differentiableAt_const _).mul (hQd ξ hξ.1)).neg
    exact (a1.div (W.kd.H4_differentiable ξ) (W.fac ξ (hSabs ξ hξ)).1).differentiableWithinAt
  obtain ⟨Ω, hΩ, hsplit⟩ := pole_split_explicit hSo hNd hc
    (by simpa using hmem 0) (hmem ξ₁) (by simpa using hmem (-ξ₁))
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = -(NQ k b kp ξ₁ Q 0) / (ξ₁ : ℂ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨α₁, hα₁⟩ : ∃ α : ℂ, α = -(dslope (NQ k b kp ξ₁ Q) 0 0) / (ξ₁ : ℂ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨β₁, hβ₁⟩ : ∃ β : ℂ, β = NQ k b kp ξ₁ Q ξ₁ / (2 * (ξ₁ : ℂ) ^ 3) := ⟨_, rfl⟩
  obtain ⟨β₂, hβ₂⟩ : ∃ β : ℂ, β = -(NQ k b kp ξ₁ Q (-(ξ₁ : ℂ))) / (2 * (ξ₁ : ℂ) ^ 3) :=
    ⟨_, rfl⟩
  rw [← ha, ← hα₁, ← hβ₁, ← hβ₂] at hsplit ⊢
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℂ → ℂ, Ψ = fun ξ => Ω ξ + SregF ξ₁ a α₁ β₁ β₂ ξ := ⟨_, rfl⟩
  have hΨd : ∀ ξ : ℂ, ξ ∈ S → DifferentiableAt ℂ Ψ ξ := by
    intro ξ h
    have hI : ξ + I ≠ 0 := W.add_I_ne_zero (by linarith [h.1])
    rw [hΨ]
    exact (hΩ.differentiableAt (hSo.mem_nhds h)).add (SregF_differentiableAt ξ₁ a α₁ β₁ β₂ hI)
  have hPhi : ∀ ξ : ℂ, ξ ∈ S → ξ ≠ 0 → ξ ≠ ξ₁ → ξ ≠ -(ξ₁ : ℂ) →
      PhiQ k b kp Q ξ = Ψ ξ + RhatF ξ₁ a α₁ β₁ β₂ ξ := by
    intro ξ h h0 h1 h2
    have e : PhiQ k b kp Q ξ = NQ k b kp ξ₁ Q ξ / (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) := by
      unfold PhiQ NQ
      rw [W.kd.hC_factor, div_div, mul_comm (H4 k b ξ₁ ξ)]
    rw [e, hsplit ξ h0 h1 h2, hΨ]
    have := poles_eq ξ₁ a α₁ β₁ β₂ ξ
    beta_reduce
    linear_combination this
  have hne1 : ∀ ξ : ℂ, ξ.im ≠ 0 → ξ ≠ 0 ∧ ξ ≠ ξ₁ ∧ ξ ≠ -(ξ₁ : ℂ) := by
    intro ξ him
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at him <;> simp at him
  have hne2 : ∀ ξ : ℂ, ξ₁ < |ξ.re| → ξ ≠ 0 ∧ ξ ≠ ξ₁ ∧ ξ ≠ -(ξ₁ : ℂ) := by
    intro ξ hlt
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h] at hlt; simp at hlt; linarith
    · rw [h, ofReal_re, abs_of_pos hξ₁] at hlt; exact lt_irrefl _ hlt
    · rw [h, neg_re, ofReal_re, abs_neg, abs_of_pos hξ₁] at hlt; exact lt_irrefl _ hlt
  have hmemτ : ∀ ξ : ℂ, |ξ.im| ≤ σ / 4 → ξ ∈ S := fun ξ h => by
    obtain ⟨h1, h2⟩ := abs_le.mp h
    exact ⟨by linarith, by linarith⟩
  have hCq : 0 ≤ Cq := (norm_nonneg _).trans (hQb 0 (by simpa using hσ) (by simp))
  -- far field
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = max (1 + 50 * k / b) (2 * |ξ₁| + 1) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]; exact le_trans (by linarith [abs_nonneg ξ₁]) (le_max_right _ _)
  have hPfar : ∀ ξ : ℂ, -σ < ξ.im → ξ.im ≤ 3 → X ≤ |ξ.re| →
      ‖PhiQ k b kp Q ξ‖ ≤ (2 * kp * Cq / b) / |ξ.re| ^ 2 := by
    intro ξ h1 h2 hre
    exact W.PhiQ_far (hQb ξ h1 h2) (by rw [abs_le]; constructor <;> linarith)
      (by rw [hX] at hre; exact (le_max_left _ _).trans hre)
  have hfar : ∀ ξ : ℂ, -(σ / 4) ≤ ξ.im → ξ.im ≤ σ / 4 → X ≤ |ξ.re| → ‖Ψ ξ‖
      ≤ (2 * kp * Cq / b
        + (4 * ‖a‖ + 2 * ‖α₁‖ + 2 * (|ξ₁| + 1) ^ 2 * (‖β₁‖ + ‖β₂‖))) / |ξ.re| ^ 2 := by
    intro ξ hl hu hre
    have him : |ξ.im| ≤ σ / 4 := abs_le.mpr ⟨hl, hu⟩
    have hre2 : 2 * |ξ₁| + 1 ≤ |ξ.re| := by rw [hX] at hre; exact (le_max_right _ _).trans hre
    have hlt : ξ₁ < |ξ.re| := by rw [abs_of_pos hξ₁] at hre2; linarith
    have hx1 : 1 ≤ |ξ.re| := hX1.trans hre
    obtain ⟨n0, n1, n2⟩ := hne2 ξ hlt
    have hP := hPhi ξ (hmemτ ξ him) n0 n1 n2
    have e : Ψ ξ = PhiQ k b kp Q ξ - RhatF ξ₁ a α₁ β₁ β₂ ξ := by rw [hP]; ring
    rw [e]
    have t1 := hPfar ξ (by linarith) (by linarith) hre
    have t2 := RhatF_far ξ₁ a α₁ β₁ β₂ (ξ := ξ) (by linarith) hre2
    have t2' : (4 * ‖a‖ + 2 * ‖α₁‖ + 2 * (|ξ₁| + 1) ^ 2 * (‖β₁‖ + ‖β₂‖)) / |ξ.re| ^ 3
        ≤ (4 * ‖a‖ + 2 * ‖α₁‖ + 2 * (|ξ₁| + 1) ^ 2 * (‖β₁‖ + ‖β₂‖)) / |ξ.re| ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hx1 (by norm_num))
    have := norm_sub_le (PhiQ k b kp Q ξ) (RhatF ξ₁ a α₁ β₁ β₂ ξ)
    rw [add_div]; linarith
  obtain ⟨K, hK⟩ := band_bound_of_far hX1
    (fun ξ h1 h2 => (hΨd ξ (hmemτ ξ (abs_le.mpr ⟨h1, h2⟩))).continuousAt) hfar
  -- the transform itself
  have hΦd : ∀ ξ : ℂ, -σ < ξ.im → ξ.im ≤ 3 → ξ.im ≠ 0 → DifferentiableAt ℂ (PhiQ k b kp Q) ξ := by
    intro ξ h1 h2 h0
    have hz : hC k b ξ ≠ 0 :=
      hC_ne_zero_strip hk hb1 W.kd.hbk h0 (by rw [abs_le]; constructor <;> linarith)
    have a1 : DifferentiableAt ℂ (fun ξ : ℂ => -((kp : ℂ) * Q ξ)) ξ :=
      ((differentiableAt_const _).mul (hQd ξ h1)).neg
    exact a1.div (hC_differentiable k b ξ) hz
  obtain ⟨CΦ, hCΦ⟩ := band_bound_of_far (Ψ := PhiQ k b kp Q) (y₁ := -(σ / 4)) (y₂ := -(σ / 4)) hX1
    (fun ξ h1 h2 => (hΦd ξ (by linarith) (by linarith) (by linarith)).continuousAt)
    (fun ξ h1 h2 hre => hPfar ξ (by linarith) (by linarith) hre)
  have hΦL : LineBdd (PhiQ k b kp Q) (-(σ / 4)) CΦ := by
    refine ⟨line_continuous fun ξ hξ =>
      hΦd ξ (by linarith) (by linarith) (by linarith), fun x => ?_⟩
    have := hCΦ ((x : ℂ) + ((-(σ / 4) : ℝ) : ℂ) * I) (by rw [line_im]) (by rw [line_im])
    rwa [line_re] at this
  obtain ⟨K3, hK3⟩ := band_bound_of_far (Ψ := PhiQ k b kp Q) (y₁ := σ / 4) (y₂ := 3) hX1
    (fun ξ h1 h2 => (hΦd ξ (by linarith) h2 (by linarith)).continuousAt)
    (fun ξ h1 h2 hre => hPfar ξ (by linarith) h2 hre)
  have key := wake_shift3 (Φ := PhiQ k b kp Q) (Ψ := Ψ) (ξ₁ := ξ₁) (a := a) (α₁ := α₁)
    (β₁ := β₁) (β₂ := β₂) hτ (by linarith)
    (fun ξ h => hΨd ξ (hmemτ ξ h))
    (fun ξ h => hK ξ (abs_le.mp h).1 (abs_le.mp h).2)
    (fun ξ h h0 => by
      obtain ⟨n0, n1, n2⟩ := hne1 ξ h0
      exact hPhi ξ (hmemτ ξ h) n0 n1 n2)
    hΦL (fun ξ h1 h2 => hΦd ξ (by linarith) h2 (by linarith)) hK3 hη
  exact key

/-- **The integral at height `3` is small.** -/
theorem WHData.PhiQ_line3 (hb1 : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {Q : ℂ → ℂ}
    {C3 : ℝ} (hQ3 : ∀ x : ℝ, ‖Q ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖ ≤ C3) (η : ℝ) :
    ‖invT (PhiQ k b kp Q) 3 η‖ ≤ kp * C3 / (6 * k) / (2 * 0.216) * Real.exp (3 * η) := by
  have hk := W.kd.hk
  have hkp := W.kd.hkp
  have hC3 : 0 ≤ C3 := (norm_nonneg _).trans (hQ3 0)
  refine invT_norm_le_scaled (by norm_num) (fun x => ?_) η
  have hl := hC_line3_lower hk hb1 hb2 x
  have hc0 : 0 < k * (6 + 0.28 * x ^ 2) := by positivity
  have hH0 : 0 < ‖hC k b ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖ := lt_of_lt_of_le hc0 hl
  unfold PhiQ
  rw [norm_div, norm_neg, norm_mul, Complex.norm_of_nonneg hkp.le, div_div]
  calc kp * ‖Q ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖ / ‖hC k b ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖
      ≤ kp * C3 / (k * (6 + 0.28 * x ^ 2)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hQ3 x) hkp.le) hc0 hl
    _ ≤ kp * C3 / (6 * k * (1 + (0.216 * x) ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by nlinarith [sq_nonneg x])

end

end LatticeFracture

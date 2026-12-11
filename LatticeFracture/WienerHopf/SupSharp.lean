/-
# Sharp Wiener–Hopf data for the tip kernel at glue `k/10`

The abstract data of `SupKData.whData_le` carry a bound `B` of the two logarithmic factors
that is not explicit.  Here the same plus factor `LpS` is paired with the explicit minus
factor, on a thinner strip, with the explicit bound `B = 0.08 + mobB β` (about `0.18` for
`β ≈ 0.9`).  All bounds of the tip response that contain `e^B` become explicit numbers.
-/
import LatticeFracture.WienerHopf.SupWake
import LatticeFracture.WienerHopf.ViscSplit
import LatticeFracture.WienerHopf.WaveAmp
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- A Laplace transform slightly below the real axis: `L¹` norm plus a small explicit term. -/
theorem lap_strip_le {f : ℝ → ℂ} {C a τ : ℝ}
    (hfi : IntegrableOn (fun s => ‖f s‖) (Ioi 0)) (hC : 0 ≤ C)
    (hf : ∀ s, 0 ≤ s → ‖f s‖ ≤ C * Real.exp (-a * s)) (hτ : 0 < τ) (hτa : τ < a) {ξ : ℂ}
    (h : -τ ≤ ξ.im) :
    ‖lap f ξ‖ ≤ (∫ s in Ioi (0 : ℝ), ‖f s‖) + C * (1 / (a - τ) - 1 / a) := by
  have i1 := integrableOn_exp_mul_Ioi (a := -(a - τ)) (by linarith) 0
  have i2 := integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
  have hg : IntegrableOn (fun s : ℝ => ‖f s‖
      + C * (Real.exp (-(a - τ) * s) - Real.exp (-a * s))) (Ioi 0) :=
    hfi.add ((i1.sub i2).const_mul C)
  unfold lap
  refine (norm_integral_le_of_norm_le hg ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    have hs0 : 0 < s := mem_Ioi.mp hs
    rw [norm_mul, norm_cexp_I_mul]
    have h1 : Real.exp (-(ξ.im * s)) ≤ Real.exp (τ * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : 1 ≤ Real.exp (τ * s) := Real.one_le_exp (by positivity)
    have h3 := hf s hs0.le
    have e : Real.exp (-(a - τ) * s) = Real.exp (-a * s) * Real.exp (τ * s) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have h4 : ‖f s‖ * (Real.exp (τ * s) - 1) ≤ C * Real.exp (-a * s) * (Real.exp (τ * s) - 1) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (f s))
    nlinarith
  · have e1 : (∫ s in Ioi (0 : ℝ), Real.exp (-(a - τ) * s)) = 1 / (a - τ) := by
      rw [integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero, neg_div_neg_eq]
    have e2 : (∫ s in Ioi (0 : ℝ), Real.exp (-a * s)) = 1 / a := by
      rw [integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero, neg_div_neg_eq]
    calc ∫ s in Ioi (0 : ℝ), (‖f s‖ + C * (Real.exp (-(a - τ) * s) - Real.exp (-a * s)))
        = (∫ s in Ioi (0 : ℝ), ‖f s‖)
          + ∫ s in Ioi (0 : ℝ), C * (Real.exp (-(a - τ) * s) - Real.exp (-a * s)) :=
          integral_add hfi ((i1.sub i2).const_mul C)
      _ = (∫ s in Ioi (0 : ℝ), ‖f s‖) + C * (1 / (a - τ) - 1 / a) := by
          rw [integral_const_mul, integral_sub i1 i2, e1, e2]

/-- Explicit bound of the Möbius logarithm near the upper half plane. -/
noncomputable def mobB (β : ℝ) : ℝ :=
  ((1 - β) * (1000 / 999)) ^ 2 * (1 - (1 - β) * (1000 / 999))⁻¹ / 2 + (1 - β) * (1000 / 999)

theorem mob_sharp {β : ℝ} (hβ : 1 / 4 ≤ β) (hβ1 : β ≤ 1) {ξ : ℂ} (h : -(1 / 1000) ≤ ξ.im) :
    ‖mobF β ξ‖ ≤ mobB β := by
  have hn : 999 / 1000 ≤ ‖ξ + I‖ := by
    have := Complex.abs_im_le_norm (ξ + I)
    simp only [add_im, I_im] at this
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  have hne : ξ + I ≠ 0 := by rw [← norm_pos_iff]; linarith
  have e : (ξ + β * I) / (ξ + I) = 1 + -((1 - β : ℝ) : ℂ) * I / (ξ + I) := by
    field_simp; push_cast; ring
  have hz : ‖-((1 - β : ℝ) : ℂ) * I / (ξ + I)‖ ≤ (1 - β) * (1000 / 999) := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  have hz1 : (1 - β) * (1000 / 999) < 1 := by nlinarith
  have hlt : ‖-((1 - β : ℝ) : ℂ) * I / (ξ + I)‖ < 1 := lt_of_le_of_lt hz hz1
  unfold mobF mobB
  rw [e]
  refine (Complex.norm_log_one_add_le hlt).trans ?_
  have h0 := norm_nonneg (-((1 - β : ℝ) : ℂ) * I / (ξ + I))
  have hi : (1 - ‖-((1 - β : ℝ) : ℂ) * I / (ξ + I)‖)⁻¹ ≤ (1 - (1 - β) * (1000 / 999))⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  have hi0 : 0 ≤ (1 - ‖-((1 - β : ℝ) : ℂ) * I / (ξ + I)‖)⁻¹ := inv_nonneg.mpr (by linarith)
  have hsq : ‖-((1 - β : ℝ) : ℂ) * I / (ξ + I)‖ ^ 2 ≤ ((1 - β) * (1000 / 999)) ^ 2 :=
    pow_le_pow_left₀ h0 hz 2
  have hm := mul_le_mul hsq hi hi0 (by positivity)
  linarith

variable {k b kp ξ₁ ζ₁ β : ℝ}

section sharp

variable (S : SupKData k b kp ξ₁ ζ₁ β)
include S

set_option maxHeartbeats 1000000 in
/-- The `L¹` norm of the logarithm's inverse transform on the half line. -/
theorem SupKData.lamF_L1 :
    IntegrableOn (fun s => ‖lamF (wS k b kp ξ₁ ζ₁ β) s‖) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), ‖lamF (wS k b kp ξ₁ ζ₁ β) s‖ ≤ 0.079 := by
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
  exact ⟨hi, hle.trans (by norm_num)⟩

theorem SupKData.wS_even (x : ℝ) : wS k b kp ξ₁ ζ₁ β (-(x : ℂ)) = wS k b kp ξ₁ ζ₁ β x := by
  rw [← Complex.ofReal_neg, S.wS_real, S.wS_real, ellR_neg]

theorem SupKData.splitM_eq (ξ : ℂ) :
    splitM (wS k b kp ξ₁ ζ₁ β) ξ = lap (lamF (wS k b kp ξ₁ ζ₁ β)) (-ξ) := by
  have e : (fun s : ℝ => lamF (wS k b kp ξ₁ ζ₁ β) (-s)) = lamF (wS k b kp ξ₁ ζ₁ β) :=
    funext (lamF_even S.wS_even)
  unfold splitM
  rw [e]

set_option maxHeartbeats 1000000 in
/-- **Sharp Wiener–Hopf data for the tip kernel at glue `k/10`**: the bound of the two
logarithmic factors is the explicit number `0.08 + mobB β`. -/
theorem SupKData.whData_sharp (hβq : 1 / 4 ≤ β) :
    ∃ (σ : ℝ) (Lm : ℂ → ℂ),
      WHData k b kp ξ₁ ζ₁ σ (0.08 + mobB β) (LpS k b kp ξ₁ ζ₁ β) Lm ∧ σ ≤ β / 2 := by
  have hβ := S.hβ
  have hβ1 := S.beta_le_one
  obtain ⟨σ₀, K, hσ, hσh, hσβ, hst⟩ := S.strip
  have hd : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → DifferentiableAt ℂ (wS k b kp ξ₁ ζ₁ β) ξ :=
    fun ξ h => (hst ξ h).2.1
  have hb : ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → ‖wS k b kp ξ₁ ζ₁ β ξ‖ ≤ K / (1 + ξ.re ^ 2) :=
    fun ξ h => (hst ξ h).2.2.1
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb 0 (by simpa using hσ.le))
    simpa using this
  obtain ⟨hpd, hmd, -, -, hsum⟩ := additive_split_explicit hσ hd hb
  obtain ⟨hi, hL1⟩ := S.lamF_L1
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min σ₀ (min (σ₀ ^ 2 / (500 * (K + 1))) (1 / 500)) := ⟨_, rfl⟩
  have hq : 0 < σ₀ ^ 2 / (500 * (K + 1)) := by positivity
  have hσ0 : 0 < σ := by rw [hσdef]; exact lt_min hσ (lt_min hq (by norm_num))
  have hσ1 : σ ≤ σ₀ := by rw [hσdef]; exact min_le_left _ _
  have hσ2 : σ ≤ σ₀ ^ 2 / (500 * (K + 1)) := by
    rw [hσdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hσ3 : σ ≤ 1 / 500 := by rw [hσdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hσ2' : σ * (500 * (K + 1)) ≤ σ₀ ^ 2 := (le_div_iff₀ (by positivity)).mp hσ2
  have hsmall : K / 2 * (1 / (σ₀ - σ / 2) - 1 / σ₀) ≤ 1 / 1000 := by
    have ne1 : σ₀ - σ / 2 ≠ 0 := by linarith
    have e : 1 / (σ₀ - σ / 2) - 1 / σ₀ = σ / 2 / ((σ₀ - σ / 2) * σ₀) := by
      rw [div_sub_div _ _ ne1 hσ.ne']
      congr 1; ring
    rw [e, ← mul_div_assoc, div_le_iff₀ (by nlinarith)]
    nlinarith
  have hlap : ∀ ξ : ℂ, -(σ / 2) ≤ ξ.im → ‖lap (lamF (wS k b kp ξ₁ ζ₁ β)) ξ‖ ≤ 0.08 := by
    intro ξ h
    have := lap_strip_le (f := lamF (wS k b kp ξ₁ ζ₁ β)) (C := K / 2) (a := σ₀) (τ := σ / 2)
      hi (by positivity)
      (fun s _ => lamF_bound hd hb s (y := -σ₀) (by rw [abs_neg, abs_of_pos hσ]))
      (by linarith) (by linarith) h
    linarith
  have hLpe : ∀ ξ, LpS k b kp ξ₁ ζ₁ β ξ = splitP (wS k b kp ξ₁ ζ₁ β) ξ + mobF β ξ :=
    fun ξ => rfl
  have hLpf : LpS k b kp ξ₁ ζ₁ β = fun ξ => splitP (wS k b kp ξ₁ ζ₁ β) ξ + mobF β ξ :=
    funext hLpe
  refine ⟨σ, fun ξ => splitM (wS k b kp ξ₁ ζ₁ β) ξ + mobF β (-ξ), ?_, hσ1.trans hσβ⟩
  exact
    { kd := S.kd
      hσ := hσ0
      hσh := hσ1.trans hσh
      Lp_diff := fun ξ h => by
        rw [hLpf]
        exact (hpd ξ (by linarith)).add (mob_diff hβ hβ1 (by linarith))
      Lm_diff := fun ξ h => by
        have h1 : DifferentiableAt ℂ (mobF β) (-ξ) :=
          mob_diff hβ hβ1 (by simp only [neg_im]; linarith)
        exact (hmd ξ (by linarith)).add
          (DifferentiableAt.comp (g := mobF β) (f := fun ξ : ℂ => -ξ) ξ h1 (by fun_prop))
      Lp_bdd := fun ξ h => by
        unfold LpS
        exact (norm_add_le _ _).trans
          (add_le_add (hlap ξ h) (mob_sharp hβq hβ1 (by linarith)))
      Lm_bdd := fun ξ h => by
        rw [S.splitM_eq]
        exact (norm_add_le _ _).trans
          (add_le_add (hlap (-ξ) (by simp only [neg_im]; linarith))
            (mob_sharp hβq hβ1 (by simp only [neg_im]; linarith)))
      fac := fun ξ h => by
        have hξ0 : |ξ.im| < σ₀ := lt_of_lt_of_le h hσ1
        obtain ⟨hH, -, -, hE⟩ := hst ξ hξ0.le
        refine ⟨hH, ?_⟩
        have hs := hsum ξ hξ0
        have a1 := abs_lt.mp h
        have m1 := exp_mob hβ hβ1 (ξ := ξ) (by linarith)
        have m2 := exp_mob hβ hβ1 (ξ := -ξ) (by simp only [neg_im]; linarith)
        have n1 : ξ + I ≠ 0 := mob_ne (by linarith)
        have n2 : -ξ + I ≠ 0 := mob_ne (by simp only [neg_im]; linarith)
        have hG := (S.kd.G3_factor S.hβ S.root).2 ξ
        have hEH : Ered k b kp ξ₁ ζ₁ β ξ * H4 k b ξ₁ ξ = G3 k b kp ζ₁ β ξ := by
          unfold Ered; exact div_mul_cancel₀ _ hH
        have hprod : cexp (splitP (wS k b kp ξ₁ ζ₁ β) ξ) * cexp (splitM (wS k b kp ξ₁ ζ₁ β) ξ)
            = Ered k b kp ξ₁ ζ₁ β ξ := by
          rw [← Complex.exp_add, ← hs, hE]
        have hmob : (ξ + β * I) / (ξ + I) * ((-ξ + β * I) / (-ξ + I)) * (ξ ^ 2 + 1)
            = ξ ^ 2 + (β : ℂ) ^ 2 := by
          rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero n1 n2)]
          linear_combination ((β : ℂ) ^ 2 * ξ ^ 2 - ξ ^ 2) * I_sq
        rw [hLpe]
        rw [Complex.exp_add, Complex.exp_add, m1, m2, hG, ← hEH, ← hprod]
        linear_combination (-(cexp (splitP (wS k b kp ξ₁ ζ₁ β) ξ)
          * cexp (splitM (wS k b kp ξ₁ ζ₁ β) ξ) * H4 k b ξ₁ ξ)) * hmob }

end sharp

end LatticeFracture

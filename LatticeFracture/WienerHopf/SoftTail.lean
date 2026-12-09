/-
# L¹ bound for the inverse transform from real-axis norms

For a function `m` analytic and `O(1/(1+x²))` on a strip, the inverse transform `lamF m`
satisfies

  `∫₀^∞ ‖lamF m‖ ≤ S · P + Q / √S`     for every `S > 0`,

where `P ≥ (1/2π) ∫ ‖m‖` and `Q² ≥ (1/2π) ∫ ‖m'‖²` are norms on the real axis only
(`lamF_L1_bound`).  The strip is used qualitatively; the constants come from the real axis.
-/
import LatticeFracture.WienerHopf.SoftPhase
import LatticeFracture.WienerHopf.Factor
import LatticeFracture.WienerHopf.LineTransform

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

theorem lamF_norm_le (G : ℂ → ℂ) (s : ℝ) :
    ‖lamF G s‖ ≤ 1 / (2 * Real.pi) * ∫ x : ℝ, ‖G x‖ := by
  unfold lamF
  rw [norm_mul, norm_inv_two_pi]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [norm_mul, norm_cexp_neg_I_mul' x s, mul_one]

theorem exp_cubic {t : ℝ} (ht : 0 ≤ t) : t * (1 + t ^ 2) ≤ 8 * Real.exp t := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t / 2 by positivity)
  have e : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 := mul_self_le_mul_self (by positivity) h
  rw [e]
  nlinarith [pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 2]

section

variable {m : ℂ → ℂ} {σ K : ℝ}

theorem lamF_bound_abs (hσ : 0 < σ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ m ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖m ξ‖ ≤ K / (1 + ξ.re ^ 2)) (s : ℝ) :
    ‖lamF m s‖ ≤ K / 2 * Real.exp (-(σ * |s|)) := by
  rcases le_total 0 s with h | h
  · have := lamF_bound hd hb s (y := -σ) (by rw [abs_neg, abs_of_pos hσ])
    rwa [abs_of_nonneg h, ← neg_mul]
  · have := lamF_bound hd hb s (y := σ) (by rw [abs_of_pos hσ])
    rwa [abs_of_nonpos h, mul_neg, neg_neg]

theorem integrable_cexp_mul {f : ℝ → ℂ} (hf : Integrable f) (hc : Continuous f) (s : ℝ) :
    Integrable fun x : ℝ => cexp (-(I * x * s)) * f x := by
  refine hf.norm.mono' ((by fun_prop : Continuous fun x : ℝ => cexp (-(I * x * s))).mul
    hc).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_cexp_neg_I_mul' x s, one_mul]

/-- Weighted `L²` identity: `∫ (s ‖lamF m s‖)² ds = (1/2π) ∫ ‖m'‖²`. -/
theorem lamF_weighted_L2 (hσ : 0 < σ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ m ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖m ξ‖ ≤ K / (1 + ξ.re ^ 2)) {g : ℝ → ℂ}
    (hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => m x) (g x) x) (hgc : Continuous g)
    (hgi : Integrable g) :
    Integrable (fun s : ℝ => (s * ‖lamF m s‖) ^ 2) ∧
      ∫ s : ℝ, (s * ‖lamF m s‖) ^ 2 = 1 / (2 * Real.pi) * ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hπ := Real.pi_pos
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb 0 (by simpa using hσ.le))
    simpa using this
  have hmc : Continuous fun x : ℝ => m x := real_line_continuous hσ.le hd
  have hmi : Integrable fun x : ℝ => m x := real_line_integrable hσ.le hd hb
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → ℂ,
      μ = fun s : ℝ => 1 / (2 * Real.pi) * ∫ x : ℝ, g x * cexp (-(I * x * s)) := ⟨_, rfl⟩
  have hμeq : ∀ s : ℝ, μ s = I * s * lamF m s := by
    intro s
    have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => cexp (-(I * x * s)))
        (-(I * s) * cexp (-(I * x * s))) x := by
      intro x
      have h2 : HasDerivAt (fun x : ℝ => -(I * (x : ℂ) * s)) (-(I * s)) x := by
        have h3 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
        have h4 := ((h3.const_mul I).mul_const (s : ℂ)).fun_neg
        simpa using h4
      exact h2.cexp.congr_deriv (by ring)
    have i1 : Integrable ((fun x : ℝ => cexp (-(I * x * s))) * g) :=
      integrable_cexp_mul hgi hgc s
    have i2 : Integrable ((fun x : ℝ => -(I * s) * cexp (-(I * x * s))) * fun x : ℝ => m x) := by
      have := (integrable_cexp_mul hmi hmc s).const_mul (-(I * s))
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring
    have i3 : Integrable ((fun x : ℝ => cexp (-(I * x * s))) * fun x : ℝ => m x) :=
      integrable_cexp_mul hmi hmc s
    have key := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x : ℝ => cexp (-(I * x * s))) (v := fun x : ℝ => m x)
      (u' := fun x : ℝ => -(I * s) * cexp (-(I * x * s))) (v' := g)
      (fun x _ => hu x) (fun x _ => hg x) i1 i2 i3
    rw [hμ]
    beta_reduce
    have e1 : (∫ x : ℝ, g x * cexp (-(I * x * s))) = ∫ x : ℝ, cexp (-(I * x * s)) * g x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    have e2 : (∫ x : ℝ, -(I * s) * cexp (-(I * x * s)) * m x)
        = -(I * s) * ∫ x : ℝ, m x * cexp (-(I * x * s)) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e1, key, e2]
    unfold lamF
    ring
  have hlc : Continuous (lamF m) := lamF_continuous hσ.le hd hb
  have hμc : Continuous μ := by
    have : μ = fun s : ℝ => I * s * lamF m s := funext hμeq
    rw [this]
    exact (continuous_const.mul continuous_ofReal).mul hlc
  have hμn : ∀ s : ℝ, ‖μ s‖ = |s| * ‖lamF m s‖ := by
    intro s
    rw [hμeq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hμb : ∀ s : ℝ, ‖μ s‖ ≤ 4 * K / σ * (1 + (σ * s) ^ 2)⁻¹ := by
    intro s
    rw [hμn]
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = σ * |s| := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have ht2 : (σ * s) ^ 2 = t ^ 2 := by rw [ht, mul_pow, mul_pow, sq_abs]
    have h1 := lamF_bound_abs hσ hd hb s
    rw [← ht] at h1
    have h2 : |s| = t / σ := by rw [ht]; field_simp
    have h3 : t * Real.exp (-t) ≤ 8 * (1 + t ^ 2)⁻¹ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos t)
        (by positivity)]
      linarith [exp_cubic ht0]
    rw [ht2, h2]
    calc t / σ * ‖lamF m s‖ ≤ t / σ * (K / 2 * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K / (2 * σ) * (t * Real.exp (-t)) := by field_simp
      _ ≤ K / (2 * σ) * (8 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * K / σ * (1 + t ^ 2)⁻¹ := by field_simp; ring
  have hbase : Integrable fun s : ℝ => (1 + (σ * s) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' hσ.ne'
  have hμi : Integrable μ :=
    (hbase.const_mul (4 * K / σ)).mono' hμc.aestronglyMeasurable (Eventually.of_forall hμb)
  have hsq : ∀ s : ℝ, (s * ‖lamF m s‖) ^ 2 = ‖μ s‖ ^ 2 := by
    intro s; rw [hμn, mul_pow, mul_pow, sq_abs]
  have hint : Integrable fun s : ℝ => ‖μ s‖ ^ 2 := by
    refine (hbase.const_mul ((4 * K / σ) ^ 2)).mono' (hμc.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h0 : 0 ≤ (1 + (σ * s) ^ 2)⁻¹ := by positivity
    have h1 : (1 + (σ * s) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (σ * s)])
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hμb s) 2
    have h3 : (4 * K / σ * (1 + (σ * s) ^ 2)⁻¹) ^ 2
        ≤ (4 * K / σ) ^ 2 * (1 + (σ * s) ^ 2)⁻¹ := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    linarith
  have hpl := plancherel_inv hgc hgi (fun s => by rw [hμ]) hμi
  have c1 : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.mul_conj']; push_cast; rfl
  simp only [c1] at hpl
  rw [integral_complex_ofReal, integral_complex_ofReal] at hpl
  have hreal : ∫ x : ℝ, ‖g x‖ ^ 2 = 2 * Real.pi * ∫ s : ℝ, ‖μ s‖ ^ 2 := by exact_mod_cast hpl
  refine ⟨hint.congr (Eventually.of_forall fun s => (hsq s).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hsq), hreal]
  field_simp

/-- **L¹ bound for the inverse transform from real-axis norms.** -/
theorem lamF_L1_bound (hσ : 0 < σ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ m ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖m ξ‖ ≤ K / (1 + ξ.re ^ 2)) {g : ℝ → ℂ}
    (hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => m x) (g x) x) (hgc : Continuous g)
    (hgi : Integrable g) {S P Q : ℝ} (hS : 0 < S) (hQ : 0 < Q)
    (hP : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖m x‖ ≤ P)
    (hQ2 : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖g x‖ ^ 2 ≤ Q ^ 2) :
    IntegrableOn (fun s => ‖lamF m s‖) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), ‖lamF m s‖ ≤ S * P + Q / Real.sqrt S := by
  obtain ⟨hi, he⟩ := lamF_weighted_L2 hσ hd hb hg hgc hgi
  refine integral_norm_le_split (lamF_continuous hσ.le hd hb) hS hQ
    (fun s _ => (lamF_norm_le m s).trans hP) hi.integrableOn ?_
  calc ∫ s in Ioi S, (s * ‖lamF m s‖) ^ 2 ≤ ∫ s : ℝ, (s * ‖lamF m s‖) ^ 2 :=
        setIntegral_le_integral hi (Eventually.of_forall fun s => by positivity)
    _ = 1 / (2 * Real.pi) * ∫ x : ℝ, ‖g x‖ ^ 2 := he
    _ ≤ Q ^ 2 := hQ2

end

end LatticeFracture

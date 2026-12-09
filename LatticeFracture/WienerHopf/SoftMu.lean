/-
# The plus part on the real axis: identity with a wide Lorentzian, and an `L²` bound

For `ℓ` analytic and `O(1/(1+x²))` on a strip, `a` real and `μ ≥ 1`, with
`m(ξ) = ξ (ℓ(ξ) + a/(ξ²+μ²))`:

  `x ℓ₊(x) = i (λ(0) + a/(2μ)) + lap (lamF m)(x) - a x · i/(2μ (x + iμ))`   (`mul_lap_identity`),

where `λ = lamF ℓ`, `ℓ₊ = lap λ`.  For large `μ` the two Lorentzian terms are negligible, and
`lap (lamF m)` is bounded through the `L²` norms of `m` and `m'` on the real axis
(`lamF_L1_bound_L2`).
-/
import LatticeFracture.WienerHopf.WeakFactor
import LatticeFracture.WienerHopf.SoftTail

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- `e^{-μ s}/(2μ)`. -/
noncomputable def uM (μ s : ℝ) : ℝ := Real.exp (-μ * s) / (2 * μ)

theorem lap_uM {μ : ℝ} (hμ : 0 < μ) {ξ : ℂ} (hξ : -μ < ξ.im) :
    lap (fun s => (uM μ s : ℂ)) ξ = 1 / (2 * (μ : ℂ)) * (I / (ξ + μ * I)) := by
  unfold lap
  have e : ∀ s : ℝ, (uM μ s : ℂ) * cexp (I * ξ * s)
      = 1 / (2 * (μ : ℂ)) * cexp (I * (ξ + μ * I) * s) := by
    intro s
    unfold uM
    have : I * (ξ + μ * I) * s = -(μ : ℂ) * s + I * ξ * s := by
      linear_combination ((μ : ℂ) * s) * I_mul_I
    rw [this, Complex.exp_add]; push_cast; ring
  simp only [e]
  rw [integral_const_mul, integral_cexp_Ioi (by simp; linarith)]

theorem uM_bdd {μ : ℝ} (hμ : 0 < μ) :
    ∀ s, 0 ≤ s → |uM μ s| ≤ 1 / (2 * μ) * Real.exp (-μ * s) := by
  intro s _
  unfold uM
  rw [abs_of_nonneg (by positivity)]
  apply le_of_eq; ring

theorem uM_continuous (μ : ℝ) : Continuous (uM μ) := by unfold uM; fun_prop

theorem norm_lorentz (μ x : ℝ) (hμ : 0 < μ) :
    ‖(1 : ℂ) / ((x : ℂ) ^ 2 + (μ : ℂ) ^ 2)‖ = 1 / (μ ^ 2 + x ^ 2) := by
  have e : ((x : ℂ) ^ 2 + (μ : ℂ) ^ 2) = ((μ ^ 2 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_div, norm_one, e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

set_option maxHeartbeats 800000 in
/-- The inverse transform of `1/(x²+μ²)` is `e^{-μ|s|}/(2μ)`. -/
theorem lamF_lorentzM {μ : ℝ} (hμ : 0 < μ) (s : ℝ) :
    lamF (fun ξ => 1 / (ξ ^ 2 + (μ : ℂ) ^ 2)) s = (uM μ |s| : ℂ) := by
  have hF : ∀ x : ℝ, (1 / ((x : ℂ) ^ 2 + (μ : ℂ) ^ 2))
      = ∫ s : ℝ, (uM μ |s| : ℂ) * cexp (I * x * s) := by
    intro x
    rw [even_ext_transform (uM_continuous μ) hμ (uM_bdd hμ) x, lap_uM hμ (by simp; linarith)]
    have hne : ((x : ℂ) + μ * I) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      exact hμ.ne' this
    have hx : ((x : ℂ) ^ 2 + (μ : ℂ) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < x ^ 2 + μ ^ 2 := by positivity
      exact_mod_cast this.ne'
    have e0 : I / ((x : ℂ) + μ * I) = (μ + x * I) / ((x : ℂ) ^ 2 + (μ : ℂ) ^ 2) := by
      rw [div_eq_div_iff hne hx]; linear_combination (-(x : ℂ) * μ) * I_mul_I
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = μ / (x ^ 2 + μ ^ 2) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = x / (x ^ 2 + μ ^ 2) := ⟨_, rfl⟩
    have e1 : ((μ : ℂ) + (x : ℂ) * I) / ((x : ℂ) ^ 2 + (μ : ℂ) ^ 2) = (a : ℂ) + (c : ℂ) * I := by
      rw [ha, hc]; push_cast; field_simp
    have ec : (1 / (2 * (μ : ℂ))) = ((1 / (2 * μ) : ℝ) : ℂ) := by push_cast; ring
    have hre : (1 / (2 * (μ : ℂ)) * (I / ((x : ℂ) + μ * I))).re = 1 / (2 * μ) * a := by
      rw [e0, e1, ec, Complex.re_ofReal_mul]; simp
    rw [hre, ha, show 1 / (2 * μ) * (μ / (x ^ 2 + μ ^ 2)) = 1 / (x ^ 2 + μ ^ 2) / 2 by
      field_simp]
    push_cast; ring
  have hFi : Integrable fun x : ℝ => (1 / ((x : ℂ) ^ 2 + (μ : ℂ) ^ 2)) := by
    have hne : ∀ x : ℝ, ((x : ℂ) ^ 2 + (μ : ℂ) ^ 2) ≠ 0 := fun x => by
      have : (0 : ℝ) < x ^ 2 + μ ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hc : Continuous fun x : ℝ => (1 / ((x : ℂ) ^ 2 + (μ : ℂ) ^ 2)) :=
      Continuous.div continuous_const (by fun_prop) hne
    have h1 : Integrable fun x : ℝ => (1 + 1 / μ ^ 2) / (1 + x ^ 2) := integrable_bound_inv _
    refine h1.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_lorentz μ x hμ, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (1 + 1 / μ ^ 2) * (μ ^ 2 + x ^ 2) = μ ^ 2 + x ^ 2 + 1 + x ^ 2 / μ ^ 2 := by
      field_simp; ring
    rw [e]
    have : 0 ≤ x ^ 2 / μ ^ 2 := by positivity
    nlinarith [sq_nonneg μ]
  have hinv := fourier_inversion' (f := fun s : ℝ => (uM μ |s| : ℂ))
    (F := fun x : ℝ => (1 / ((x : ℂ) ^ 2 + (μ : ℂ) ^ 2)))
    (continuous_ofReal.comp ((uM_continuous μ).comp continuous_abs))
    (integrable_even_ext (uM_continuous μ) hμ (uM_bdd hμ)) hF hFi s
  rw [hinv]; rfl

/-- `ξ (ℓ + a/(ξ²+μ²))`. -/
noncomputable def mMu (ℓ : ℂ → ℂ) (a μ : ℝ) (ξ : ℂ) : ℂ :=
  ξ * (ℓ ξ + (a : ℂ) * (1 / (ξ ^ 2 + (μ : ℂ) ^ 2)))

set_option maxHeartbeats 1600000 in
/-- **The identity for `x ℓ₊(x)`** with a Lorentzian of width `μ`. -/
theorem mul_lap_identity {ℓ : ℂ → ℂ} {σ K K₁ a μ : ℝ} (hσ : 0 < σ) (hσh : σ ≤ 1 / 2)
    (hμ : 1 ≤ μ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ ℓ ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2))
    (hdm : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ (mMu ℓ a μ) ξ)
    (hbm : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖mMu ℓ a μ ξ‖ ≤ K₁ / (1 + ξ.re ^ 2)) (x : ℝ) :
    (x : ℂ) * lap (lamF ℓ) x = I * (lamF ℓ 0 + (a : ℂ) * (1 / (2 * (μ : ℂ))))
      + lap (lamF (mMu ℓ a μ)) x
      - a * ((x : ℂ) * (1 / (2 * (μ : ℂ)) * (I / ((x : ℂ) + μ * I)))) := by
  have hμ0 : 0 < μ := by linarith
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb 0 (by simpa using hσ.le))
    simpa using this
  have hK1 : 0 ≤ K₁ := by
    have := (norm_nonneg _).trans (hbm 0 (by simpa using hσ.le))
    simpa using this
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → ℂ, φ = fun ξ => 1 / (ξ ^ 2 + (μ : ℂ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℂ → ℂ, ψ = fun ξ => ℓ ξ + (a : ℂ) * φ ξ := ⟨_, rfl⟩
  obtain ⟨mm, hmm⟩ : ∃ mm : ℂ → ℂ, mm = mMu ℓ a μ := ⟨_, rfl⟩
  rw [← hmm] at hdm hbm ⊢
  have hlc := lamF_continuous hσ.le hd hb
  have hmc := lamF_continuous hσ.le hdm hbm
  have ebℓ : ExpBdd (lamF ℓ) (K / 2) (-σ) := fun s _ =>
    lamF_bound hd hb s (y := -σ) (by rw [abs_neg, abs_of_pos hσ])
  have ebm : ExpBdd (lamF mm) (K₁ / 2) (-σ) := fun s _ =>
    lamF_bound hdm hbm s (y := -σ) (by rw [abs_neg, abs_of_pos hσ])
  have hiℓ : Integrable fun x : ℝ => ℓ x := real_line_integrable hσ.le hd hb
  have hcℓ : Continuous fun x : ℝ => ℓ x := real_line_continuous hσ.le hd
  have hφne : ∀ x : ℝ, ((x : ℂ) ^ 2 + (μ : ℂ) ^ 2) ≠ 0 := fun x => by
    have : (0 : ℝ) < x ^ 2 + μ ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hcφ : Continuous fun x : ℝ => φ x := by
    rw [hφ]
    exact Continuous.div continuous_const (by fun_prop) hφne
  have hnφ : ∀ x : ℝ, ‖φ x‖ ≤ 1 / (1 + x ^ 2) := by
    intro x
    rw [hφ]
    beta_reduce
    rw [norm_lorentz μ x hμ0]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hiφ : Integrable fun x : ℝ => φ x :=
    (integrable_bound_inv 1).mono' hcφ.aestronglyMeasurable (Eventually.of_forall hnφ)
  have hψ : ∀ ξ, ψ ξ = ℓ ξ + a * φ ξ := fun ξ => by rw [hψdef]
  have hcψ : Continuous fun x : ℝ => ψ x := by
    simp only [hψ]
    exact hcℓ.add (continuous_const.mul hcφ)
  have hsplit : ∀ s, lamF ψ s = lamF ℓ s + a * (uM μ |s| : ℂ) := by
    intro s
    rw [← lamF_lorentzM hμ0 s, ← hφ]
    unfold lamF
    have h1 := integrable_mul_cexp hiℓ hcℓ s
    have h2 := (integrable_mul_cexp hiφ hcφ s).const_mul (a : ℂ)
    rw [show (a : ℂ) * (1 / (2 * Real.pi) * ∫ x : ℝ, φ x * cexp (-(I * x * s)))
      = 1 / (2 * Real.pi) * ∫ x : ℝ, (a : ℂ) * (φ x * cexp (-(I * x * s))) by
        rw [integral_const_mul]; ring, ← mul_add, ← integral_add h1 h2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce; rw [hψ]; ring
  -- the derivative of `lamF ψ`
  have e0 : ∀ x : ℝ, ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = x := fun x => by simp
  have hLψ : LineBdd ψ 0 (K + |a|) :=
    ⟨by simp only [e0]; exact hcψ, fun x => by
      rw [e0, hψ]
      refine (norm_add_le _ _).trans ?_
      rw [add_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hb (x : ℂ) (by simpa using hσ.le)
      simp only [ofReal_re] at h1
      have h2 := mul_le_mul_of_nonneg_left (hnφ x) (abs_nonneg a)
      have e : |a| * (1 / (1 + x ^ 2)) = |a| / (1 + x ^ 2) := by ring
      rw [e] at h2; linarith⟩
  have hmx : ∀ z : ℂ, -(I * z) * ψ z = -I * mm z := by
    intro z; rw [hmm, hψ, hφ]; unfold mMu; ring
  have hLm : LineBdd (fun ξ => -(I * ξ) * ψ ξ) 0 K₁ :=
    ⟨by
      simp only [e0]
      exact ((continuous_const.mul continuous_ofReal).neg).mul hcψ,
     fun x => by
      rw [e0, hmx, norm_mul, norm_neg, Complex.norm_I, one_mul]
      have h1 := hbm (x : ℂ) (by simpa using hσ.le)
      simpa using h1⟩
  have hder : ∀ s : ℝ, HasDerivAt (lamF ψ) (-I * lamF mm s) s := by
    intro s
    have h := invT_hasDerivAt hLψ hLm s
    have e1 : invT ψ 0 = lamF ψ := funext fun s => (lamF_eq_invT ψ s).symm
    have e2 : invT (fun ξ => -(I * ξ) * ψ ξ) 0 s = -I * lamF mm s := by
      rw [lamF_eq_invT, ← invT_const_mul]
      exact invT_congr (fun x => hmx _) s
    rw [e1, e2] at h; exact h
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = K / 2 + K₁ / 2 + |a| / 2 := ⟨_, rfl⟩
  have ebψ : ExpBdd (lamF ψ) C (-σ) := by
    intro s hs
    rw [hsplit, hC, add_mul, add_mul]
    refine (norm_add_le _ _).trans ?_
    have h0 := ebℓ s hs
    have h3 : ‖(a : ℂ) * (uM μ |s| : ℂ)‖ ≤ |a| / 2 * Real.exp (-σ * s) := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hs]
      unfold uM
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.exp (-μ * s) / (2 * μ))]
      have h1 : Real.exp (-μ * s) ≤ Real.exp (-σ * s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 : Real.exp (-μ * s) / (2 * μ) ≤ Real.exp (-σ * s) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.exp_pos (-μ * s), Real.exp_pos (-σ * s)]
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
      linarith
    have h4 : 0 ≤ K₁ / 2 * Real.exp (-σ * s) := by positivity
    linarith
  have ebm' : ExpBdd (fun s => -I * lamF mm s) C (-σ) := by
    intro s hs
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (ebm s hs).trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith [abs_nonneg a]) (Real.exp_nonneg _)
  have hx : -σ < ((x : ℝ) : ℂ).im := by simpa using hσ
  have hd1 := lap_deriv hder (continuous_const.mul hmc) ebψ ebm' hx
  have hl1 : lap (fun s => -I * lamF mm s) x = -I * lap (lamF mm) x := by
    unfold lap
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce; ring
  have hl2 : lap (lamF ψ) x
      = lap (lamF ℓ) x + a * (1 / (2 * (μ : ℂ)) * (I / ((x : ℂ) + μ * I))) := by
    rw [← lap_uM hμ0 (ξ := (x : ℂ)) (by simp; linarith)]
    unfold lap
    have i1 := lap_integrableOn hlc ebℓ hx
    have i2 := (lap_integrableOn (f := fun s => (uM μ s : ℂ)) (C := 1 / (2 * μ)) (a := -μ)
      (continuous_ofReal.comp (uM_continuous μ))
      (fun s hs => by rw [Complex.norm_real, Real.norm_eq_abs]; exact uM_bdd hμ0 s hs)
      (by simp; linarith : (-μ : ℝ) < ((x : ℝ) : ℂ).im)).const_mul (a : ℂ)
    beta_reduce at i2 ⊢
    rw [← integral_const_mul, ← integral_add i1 i2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    beta_reduce
    rw [hsplit, abs_of_pos hs]; ring
  obtain ⟨L, hL⟩ : ∃ L : ℂ, L = lap (lamF ℓ) x := ⟨_, rfl⟩
  obtain ⟨Lm, hLm'⟩ : ∃ Lm : ℂ, Lm = lap (lamF mm) x := ⟨_, rfl⟩
  obtain ⟨φp, hφp⟩ : ∃ φp : ℂ, φp = 1 / (2 * (μ : ℂ)) * (I / ((x : ℂ) + μ * I)) := ⟨_, rfl⟩
  rw [hl1, hl2, ← hL, ← hLm', ← hφp] at hd1
  have key : (x : ℂ) * L = I * lamF ψ 0 + Lm - a * ((x : ℂ) * φp) := by
    linear_combination (-I) * hd1 + ((x : ℂ) * (L + a * φp) - Lm) * I_mul_I
  have h00 : lamF ψ 0 = lamF ℓ 0 + (a : ℂ) * (1 / (2 * (μ : ℂ))) := by
    rw [hsplit]
    unfold uM
    simp
  rw [← hL, key, h00, hLm', hφp]

/-- `L²` version of the splitting bound: `∫₀^∞ ‖f‖ ≤ √S N + Q/√S`. -/
theorem integral_norm_le_split_L2 {f : ℝ → ℂ} {S N Q : ℝ} (hf : Continuous f) (hS : 0 < S)
    (hN : 0 < N) (hQ : 0 < Q) (hN2 : ∫ s in Ioc 0 S, ‖f s‖ ^ 2 ≤ N ^ 2)
    (hi : IntegrableOn (fun s => (s * ‖f s‖) ^ 2) (Ioi S))
    (hle : ∫ s in Ioi S, (s * ‖f s‖) ^ 2 ≤ Q ^ 2) :
    IntegrableOn (fun s => ‖f s‖) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), ‖f s‖ ≤ Real.sqrt S * N + Q / Real.sqrt S := by
  obtain ⟨ht, hQb⟩ := integral_tail_le hf hS hQ hi hle
  have hsq : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hSs : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
  have hc : IntegrableOn (fun s => ‖f s‖) (Ioc 0 S) :=
    (hf.norm.integrableOn_Icc (a := 0) (b := S)).mono_set Ioc_subset_Icc_self
  have hc2 : IntegrableOn (fun s => ‖f s‖ ^ 2) (Ioc 0 S) :=
    ((hf.norm.pow 2).integrableOn_Icc (a := 0) (b := S)).mono_set Ioc_subset_Icc_self
  have hU : Ioc 0 S ∪ Ioi S = Ioi 0 := Ioc_union_Ioi_eq_Ioi hS.le
  have hall : IntegrableOn (fun s => ‖f s‖) (Ioi 0) := by rw [← hU]; exact hc.union ht
  refine ⟨hall, ?_⟩
  rw [← hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hc ht]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = N / Real.sqrt S := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have h1 : ∫ s in Ioc 0 S, ‖f s‖ ≤ ∫ s in Ioc 0 S, (‖f s‖ ^ 2 / (2 * θ) + θ / 2) := by
    refine setIntegral_mono_on hc ((hc2.div_const _).add (integrableOn_const (by simp)))
      measurableSet_Ioc fun s _ => ?_
    have h2 : 0 ≤ (‖f s‖ - θ) ^ 2 := sq_nonneg _
    rw [← sub_nonneg]
    have e : ‖f s‖ ^ 2 / (2 * θ) + θ / 2 - ‖f s‖ = (‖f s‖ - θ) ^ 2 / (2 * θ) := by
      field_simp; ring
    rw [e]; positivity
  have h3 : ∫ s in Ioc 0 S, (‖f s‖ ^ 2 / (2 * θ) + θ / 2)
      = (∫ s in Ioc 0 S, ‖f s‖ ^ 2) / (2 * θ) + S * (θ / 2) := by
    rw [integral_add (hc2.div_const _) (integrableOn_const (by simp)), integral_div,
      setIntegral_const]
    simp [hS.le]
  have h4 : (∫ s in Ioc 0 S, ‖f s‖ ^ 2) / (2 * θ) ≤ N ^ 2 / (2 * θ) :=
    div_le_div_of_nonneg_right hN2 (by positivity)
  have h5 : N ^ 2 / (2 * θ) + S * (θ / 2) = Real.sqrt S * N := by
    rw [hθ]
    field_simp
    nlinarith
  linarith

variable {m : ℂ → ℂ} {σ K : ℝ}

/-- Plancherel for the inverse transform: `∫ ‖lamF m‖² = (1/2π) ∫ ‖m‖²`. -/
theorem lamF_L2 (hσ : 0 < σ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ m ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖m ξ‖ ≤ K / (1 + ξ.re ^ 2)) :
    Integrable (fun s : ℝ => ‖lamF m s‖ ^ 2) ∧
      ∫ s : ℝ, ‖lamF m s‖ ^ 2 = 1 / (2 * Real.pi) * ∫ x : ℝ, ‖m x‖ ^ 2 := by
  have hπ := Real.pi_pos
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb 0 (by simpa using hσ.le))
    simpa using this
  have hmc : Continuous fun x : ℝ => m x := real_line_continuous hσ.le hd
  have hmi : Integrable fun x : ℝ => m x := real_line_integrable hσ.le hd hb
  have hlc : Continuous (lamF m) := lamF_continuous hσ.le hd hb
  have hli : Integrable (lamF m) := lamF_integrable hσ hd hb
  have hbd : ∀ s : ℝ, ‖lamF m s‖ ≤ K / 2 := by
    intro s
    refine (lamF_bound_abs hσ hd hb s).trans ?_
    have : Real.exp (-(σ * |s|)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hσ.le (abs_nonneg s); linarith)
    nlinarith
  have hint : Integrable fun s : ℝ => ‖lamF m s‖ ^ 2 := by
    refine (hli.norm.const_mul (K / 2)).mono' (hlc.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (hbd s) (norm_nonneg _)
  have hpl := plancherel_inv (g := fun x : ℝ => m x) (μ := lamF m) hmc hmi (fun s => rfl) hli
  have c1 : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.mul_conj']; push_cast; rfl
  simp only [c1] at hpl
  rw [integral_complex_ofReal, integral_complex_ofReal] at hpl
  have hreal : ∫ x : ℝ, ‖m x‖ ^ 2 = 2 * Real.pi * ∫ s : ℝ, ‖lamF m s‖ ^ 2 := by
    exact_mod_cast hpl
  refine ⟨hint, ?_⟩
  rw [hreal]
  field_simp

/-- **`L¹` bound for the inverse transform from `L²` norms on the real axis.** -/
theorem lamF_L1_bound_L2 (hσ : 0 < σ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ m ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖m ξ‖ ≤ K / (1 + ξ.re ^ 2)) {g : ℝ → ℂ}
    (hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => m x) (g x) x) (hgc : Continuous g)
    (hgi : Integrable g) {S N Q : ℝ} (hS : 0 < S) (hN : 0 < N) (hQ : 0 < Q)
    (hN2 : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖m x‖ ^ 2 ≤ N ^ 2)
    (hQ2 : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖g x‖ ^ 2 ≤ Q ^ 2) :
    ∫ s in Ioi (0 : ℝ), ‖lamF m s‖ ≤ Real.sqrt S * N + Q / Real.sqrt S := by
  obtain ⟨hi, he⟩ := lamF_weighted_L2 hσ hd hb hg hgc hgi
  obtain ⟨hi0, he0⟩ := lamF_L2 hσ hd hb
  refine (integral_norm_le_split_L2 (lamF_continuous hσ.le hd hb) hS hN hQ ?_
    hi.integrableOn ?_).2
  · calc ∫ s in Ioc 0 S, ‖lamF m s‖ ^ 2 ≤ ∫ s : ℝ, ‖lamF m s‖ ^ 2 :=
          setIntegral_le_integral hi0 (Eventually.of_forall fun s => by positivity)
      _ = 1 / (2 * Real.pi) * ∫ x : ℝ, ‖m x‖ ^ 2 := he0
      _ ≤ N ^ 2 := hN2
  · calc ∫ s in Ioi S, (s * ‖lamF m s‖) ^ 2 ≤ ∫ s : ℝ, (s * ‖lamF m s‖) ^ 2 :=
          setIntegral_le_integral hi (Eventually.of_forall fun s => by positivity)
      _ = 1 / (2 * Real.pi) * ∫ x : ℝ, ‖g x‖ ^ 2 := he
      _ ≤ Q ^ 2 := hQ2

end LatticeFracture

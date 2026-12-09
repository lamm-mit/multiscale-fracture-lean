/-
# Weak pinning: the kernel is uniformly close to one

For small `k_p` the bonded symbol has the imaginary roots `±iβ` (`β ~ √k_p`).  Dividing them
out as well, `G2 ξ = (ξ² + β²) G3 ξ`, the reduced kernel `E = G3 / H4` is close to `1` on a
strip whose width does not depend on `k_p`:

  `‖E ξ - 1‖ ≤ c k_p / (1 + ‖ξ‖²)`,

with `c` depending on `k, b, ξ₁` only.  The proof bounds the entire function `G3 - H4` on a
ball by the maximum modulus principle and uses explicit algebra outside the ball.
-/
import LatticeFracture.WienerHopf.WeakRoots
import LatticeFracture.WienerHopf.Profile
import Mathlib.Analysis.Complex.AbsMax

namespace LatticeFracture

open Complex Set Filter Topology Metric

variable {k b kp ξ₁ ζ₁ β A : ℝ}

/-- The bonded symbol with the real roots `±ζ₁` and the imaginary roots `±iβ` divided out. -/
noncomputable def G3 (k b kp ζ₁ β : ℝ) : ℂ → ℂ :=
  dslope (dslope (G2 k b kp ζ₁) ((β : ℂ) * I)) (-((β : ℂ) * I))

/-- The reduced kernel. -/
noncomputable def Ered (k b kp ξ₁ ζ₁ β : ℝ) (ξ : ℂ) : ℂ := G3 k b kp ζ₁ β ξ / H4 k b ξ₁ ξ

/-- The data of the weak-pinning regime: an imaginary root `iβ` of the bonded symbol, and the
smallness of the two coefficients `ζ₁² - ξ₁² - β²` and `ζ₁² β²`, measured by `A k_p`. -/
structure WeakData (k b kp ξ₁ ζ₁ β A : ℝ) : Prop where
  kd : KernelData k b kp ξ₁ ζ₁
  hβ : 0 < β
  hβ1 : β ≤ 1
  root : kp = 2 * k * (Real.cosh β - 1) - b * β ^ 2
  hζ : ζ₁ ≤ ξ₁ + 1
  hA : 0 ≤ A
  hAk : A * kp ≤ 1
  hp : |ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2| ≤ A * kp
  hs : ζ₁ ^ 2 * β ^ 2 ≤ A * kp

theorem WeakData.G3_factor (W : WeakData k b kp ξ₁ ζ₁ β A) :
    Differentiable ℂ (G3 k b kp ζ₁ β) ∧
      ∀ ξ, G2 k b kp ζ₁ ξ = (ξ ^ 2 + (β : ℂ) ^ 2) * G3 k b kp ζ₁ β ξ := by
  have hg : ∀ s : ℂ, s = β * I ∨ s = -(β * I) → G2 k b kp ζ₁ s = 0 := by
    intro s hs
    have hcos : Complex.cos s = (Real.cosh β : ℂ) := by
      rcases hs with rfl | rfl
      · rw [Complex.cos_mul_I, Complex.ofReal_cosh]
      · rw [Complex.cos_neg, Complex.cos_mul_I, Complex.ofReal_cosh]
    have hsq : s ^ 2 = -(β : ℂ) ^ 2 := by
      rcases hs with rfl | rfl
      · rw [mul_pow, I_sq]; ring
      · rw [neg_sq, mul_pow, I_sq]; ring
    have hg0 : gC k b kp s = 0 := by
      unfold gC hC
      rw [hcos, hsq]
      have e : ((kp : ℝ) : ℂ) = ((2 * k * (Real.cosh β - 1) - b * β ^ 2 : ℝ) : ℂ) := by
        rw [← W.root]
      rw [e]; push_cast; ring
    have hf := W.kd.gC_factor s
    rw [hg0, hsq] at hf
    have hne : -(β : ℂ) ^ 2 - (ζ₁ : ℂ) ^ 2 ≠ 0 := by
      have e : (-(β : ℂ) ^ 2 - (ζ₁ : ℂ) ^ 2) = ((-(β ^ 2) - ζ₁ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      have : -(β ^ 2) - ζ₁ ^ 2 ≠ 0 := by nlinarith [W.kd.hζ, sq_nonneg β]
      exact_mod_cast this
    exact (mul_eq_zero.mp hf.symm).resolve_left hne
  have hβI : (β : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast W.hβ.ne') I_ne_zero
  obtain ⟨hd, hfac⟩ := factor_pair W.kd.G2_differentiable hβI (hg _ (Or.inl rfl))
    (hg _ (Or.inr rfl))
  refine ⟨hd, fun ξ => ?_⟩
  rw [hfac ξ]
  unfold G3
  have : ((β : ℂ) * I) ^ 2 = -(β : ℂ) ^ 2 := by rw [mul_pow, I_sq]; ring
  rw [this]; ring

/-- The polynomial identity behind all the estimates. -/
theorem WeakData.D_identity (W : WeakData k b kp ξ₁ ζ₁ β A) (ξ : ℂ) :
    (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) * (ξ ^ 2 + (β : ℂ) ^ 2) * (G3 k b kp ζ₁ β ξ - H4 k b ξ₁ ξ)
      = kp + H4 k b ξ₁ ξ * (((ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 : ℝ) : ℂ) * ξ ^ 2
          + ((ζ₁ ^ 2 * β ^ 2 : ℝ) : ℂ)) := by
  have e1 := W.kd.gC_factor ξ
  have e2 := W.G3_factor.2 ξ
  have e3 := W.kd.hC_factor ξ
  have e4 : gC k b kp ξ = kp + hC k b ξ := rfl
  push_cast
  linear_combination (-(ξ ^ 2 - (ζ₁ : ℂ) ^ 2)) * e2 - e1 + e4 + e3

theorem norm_sq_add_bounds (ξ w : ℂ) :
    ‖ξ‖ ^ 2 - ‖w‖ ≤ ‖ξ ^ 2 + w‖ ∧ ‖ξ ^ 2 + w‖ ≤ ‖ξ‖ ^ 2 + ‖w‖ := by
  constructor
  · have := norm_sub_norm_le (ξ ^ 2) (-w)
    rw [norm_pow, norm_neg, sub_neg_eq_add] at this
    exact this
  · have := norm_add_le (ξ ^ 2) w
    rwa [norm_pow] at this

theorem norm_real_sq (c : ℝ) : ‖(c : ℂ) ^ 2‖ = c ^ 2 := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Maximum modulus: `G3 - H4` is of order `k_p` on a ball. -/
theorem WeakData.D_ball (W : WeakData k b kp ξ₁ ζ₁ β A) {R M : ℝ} (hR0 : 0 < R)
    (hR2 : 2 ≤ R ^ 2) (hRZ : 2 * (ξ₁ + 1) ^ 2 ≤ R ^ 2)
    (hM : ∀ ξ : ℂ, ‖ξ‖ ≤ R → ‖H4 k b ξ₁ ξ‖ ≤ M) :
    ∀ ξ : ℂ, ‖ξ‖ ≤ R →
      ‖G3 k b kp ζ₁ β ξ - H4 k b ξ₁ ξ‖ ≤ kp * ((1 + M * (A * (R ^ 2 + 1))) * 4 / R ^ 4) := by
  intro ξ hξ
  have hkp := W.kd.hkp
  have hζ0 := W.kd.hζ
  have hξ0 := W.kd.hξ
  have hdiff : Differentiable ℂ fun ξ => G3 k b kp ζ₁ β ξ - H4 k b ξ₁ ξ :=
    W.G3_factor.1.sub W.kd.H4_differentiable
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R) isBounded_ball
    hdiff.diffContOnCl (fun z hz => ?_) (by rw [closure_ball _ hR0.ne']; simpa using hξ)
  rw [frontier_ball _ hR0.ne', mem_sphere_zero_iff_norm] at hz
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz.le)
  have id := W.D_identity z
  have hζ2 : ζ₁ ^ 2 ≤ (ξ₁ + 1) ^ 2 := pow_le_pow_left₀ hζ0.le W.hζ 2
  have hβ2 : β ^ 2 ≤ 1 := by nlinarith [W.hβ, W.hβ1]
  have n1 : R ^ 2 / 2 ≤ ‖z ^ 2 - (ζ₁ : ℂ) ^ 2‖ := by
    have := (norm_sq_add_bounds z (-(ζ₁ : ℂ) ^ 2)).1
    rw [norm_neg, norm_real_sq, hz, ← sub_eq_add_neg] at this
    linarith
  have n2 : R ^ 2 / 2 ≤ ‖z ^ 2 + (β : ℂ) ^ 2‖ := by
    have := (norm_sq_add_bounds z ((β : ℂ) ^ 2)).1
    rw [norm_real_sq, hz] at this
    linarith
  have n3 : ‖(kp : ℂ) + H4 k b ξ₁ z * (((ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 : ℝ) : ℂ) * z ^ 2
      + ((ζ₁ ^ 2 * β ^ 2 : ℝ) : ℂ))‖ ≤ kp * (1 + M * (A * (R ^ 2 + 1))) := by
    have a1 : ‖((ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 : ℝ) : ℂ) * z ^ 2 + ((ζ₁ ^ 2 * β ^ 2 : ℝ) : ℂ)‖
        ≤ A * kp * R ^ 2 + A * kp := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, hz, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ζ₁ ^ 2 * β ^ 2)]
      exact add_le_add (mul_le_mul_of_nonneg_right W.hp (by positivity)) W.hs
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg hkp.le]
    have := mul_le_mul (hM z hz.le) a1 (norm_nonneg _) hM0
    nlinarith
  have hprod : ‖z ^ 2 - (ζ₁ : ℂ) ^ 2‖ * ‖z ^ 2 + (β : ℂ) ^ 2‖
      * ‖G3 k b kp ζ₁ β z - H4 k b ξ₁ z‖ ≤ kp * (1 + M * (A * (R ^ 2 + 1))) := by
    rw [← norm_mul, ← norm_mul, id]; exact n3
  have hR4 : 0 < R ^ 4 := by positivity
  have hlow : R ^ 4 / 4 * ‖G3 k b kp ζ₁ β z - H4 k b ξ₁ z‖
      ≤ kp * (1 + M * (A * (R ^ 2 + 1))) := by
    refine le_trans ?_ hprod
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := mul_le_mul n1 n2 (by positivity) (norm_nonneg _)
    nlinarith
  rw [show kp * ((1 + M * (A * (R ^ 2 + 1))) * 4 / R ^ 4)
    = kp * (1 + M * (A * (R ^ 2 + 1))) / (R ^ 4 / 4) by field_simp, le_div_iff₀ (by positivity)]
  linarith

/-- `H4` is bounded below near the real axis on a ball. -/
theorem KernelData.H4_lower_box (h : KernelData k b kp ξ₁ ζ₁) {R : ℝ} (hR : 0 ≤ R) :
    ∃ σ₀ cH : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 2 ∧ 0 < cH ∧
      ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → ‖ξ‖ ≤ R → cH ≤ ‖H4 k b ξ₁ ξ‖ := by
  have hc : Continuous fun ξ : ℂ => ‖H4 k b ξ₁ ξ‖ := h.H4_differentiable.continuous.norm
  have hcr : Continuous fun x : ℝ => ‖H4 k b ξ₁ (x : ℂ)‖ := hc.comp continuous_ofReal
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : -R ≤ R)) hcr.continuousOn
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = ‖H4 k b ξ₁ (x₀ : ℂ)‖ := ⟨_, rfl⟩
  have hm : 0 < m := by
    obtain ⟨v, hv, e⟩ := h.H4_real x₀
    rw [hmdef, e, norm_pos_iff]
    exact_mod_cast hv.ne
  have huc := (isCompact_closedBall (0 : ℂ) (R + 1)).uniformContinuousOn_of_continuous
    hc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (m / 2) (by positivity)
  refine ⟨min (δ / 2) (1 / 2), m / 2, by positivity, min_le_right _ _, by positivity,
    fun ξ him hn => ?_⟩
  have hre : |ξ.re| ≤ R := (Complex.abs_re_le_norm ξ).trans hn
  have h1 : ξ ∈ closedBall (0 : ℂ) (R + 1) := by rw [mem_closedBall_zero_iff]; linarith
  have h2 : ((ξ.re : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (R + 1) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have h3 : dist ξ ((ξ.re : ℝ) : ℂ) < δ := by
    rw [dist_eq_norm]
    have e : ξ - ((ξ.re : ℝ) : ℂ) = ((ξ.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have := min_le_left (δ / 2) (1 / 2 : ℝ)
    linarith
  have h4 := hδ' ξ h1 _ h2 h3
  have h5 := isMinOn_iff.mp hmin ξ.re (mem_Icc.mpr (abs_le.mp hre))
  rw [Real.dist_eq] at h4
  have h6 := abs_lt.mp h4
  beta_reduce at h5 h6
  rw [← hmdef] at h5
  linarith [h6.1]

/-- The constant of the far-field estimate. -/
noncomputable def farConst (k b ξ₁ A : ℝ) : ℝ :=
  b * (3 + ξ₁ ^ 2) + b ^ 2 * A * (5 + (ξ₁ + 1) ^ 2) + 8 * k * (8 * b * A + 4)

/-- The coefficient of `1/ξ²` in the expansion of `1 - E` at infinity. -/
noncomputable def aCoef (b kp ξ₁ ζ₁ β : ℝ) : ℝ := kp / b - (ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2)

theorem norm_two_k_cos {k : ℝ} (hk : 0 < k) {ξ : ℂ} (him : |ξ.im| ≤ 1 / 2) :
    ‖2 * (k : ℂ) * (1 - Complex.cos ξ)‖ ≤ 8 * k := by
  rw [norm_mul, norm_mul]
  have h1 : ‖(2 : ℂ)‖ = 2 := by simp
  have h2 : ‖(k : ℂ)‖ = k := Complex.norm_of_nonneg hk.le
  have h3 : ‖1 - Complex.cos ξ‖ ≤ 4 := by
    have := norm_sub_le (1 : ℂ) (Complex.cos ξ)
    have := norm_cos_le_three him
    simp only [norm_one] at *
    linarith
  rw [h1, h2]
  nlinarith

set_option maxHeartbeats 1600000 in
/-- Far from the origin: `E - 1 + a/(ξ²+1)` is of order `k_p / ‖ξ‖⁴`. -/
theorem WeakData.far_T (W : WeakData k b kp ξ₁ ζ₁ β A) {ξ : ℂ} (him : |ξ.im| ≤ 1 / 2)
    (h2 : 2 ≤ ‖ξ‖ ^ 2) (hZ : 2 * (ξ₁ + 1) ^ 2 ≤ ‖ξ‖ ^ 2) (hkb : 16 * k ≤ b * ‖ξ‖ ^ 2) :
    H4 k b ξ₁ ξ ≠ 0 ∧
      ‖Ered k b kp ξ₁ ζ₁ β ξ - 1 + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1)‖
        ≤ kp * (16 * farConst k b ξ₁ A / b ^ 2) / (‖ξ‖ ^ 2) ^ 2 := by
  have hk := W.kd.hk
  have hb := W.kd.hb
  have hkp := W.kd.hkp
  have hζ0 := W.kd.hζ
  have hξ0 := W.kd.hξ
  have hA := W.hA
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ‖ξ‖ ^ 2 := ⟨_, rfl⟩
  rw [← hT] at h2 hZ hkb ⊢
  have hT0 : 0 < T := by linarith
  obtain ⟨Z, hZd⟩ : ∃ Z : ℝ, Z = (ξ₁ + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hZd] at hZ
  have hZ0 : 0 ≤ Z := by rw [hZd]; positivity
  have hζ2 : ζ₁ ^ 2 ≤ Z := by rw [hZd]; exact pow_le_pow_left₀ hζ0.le W.hζ 2
  have hξ2 : ξ₁ ^ 2 ≤ Z := by rw [hZd]; nlinarith
  have hβ2 : β ^ 2 ≤ 1 := by nlinarith [W.hβ, W.hβ1]
  have hβ20 : 0 ≤ β ^ 2 := sq_nonneg β
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ζ₁ ^ 2 * β ^ 2 := ⟨_, rfl⟩
  obtain ⟨Ak, hAk⟩ : ∃ Ak : ℝ, Ak = A * kp := ⟨_, rfl⟩
  have hAk0 : 0 ≤ Ak := by rw [hAk]; positivity
  have hAk1 : Ak ≤ 1 := by rw [hAk]; exact W.hAk
  have hpA : |p| ≤ Ak := by rw [hp, hAk]; exact W.hp
  have hsA : s ≤ Ak := by rw [hs, hAk]; exact W.hs
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℂ, X = ξ ^ 2 := ⟨_, rfl⟩
  have hXn : ‖X‖ = T := by rw [hX, hT, norm_pow]
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = qF k b ξ := ⟨_, rfl⟩
  obtain ⟨Qa, hQa⟩ : ∃ Qa : ℂ, Qa = X - (ζ₁ : ℂ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Qb, hQb⟩ : ∃ Qb : ℂ, Qb = X + (β : ℂ) ^ 2 := ⟨_, rfl⟩
  -- size of the pieces
  have nQa : T / 2 ≤ ‖Qa‖ ∧ ‖Qa‖ ≤ 2 * T := by
    have := norm_sq_add_bounds ξ (-(ζ₁ : ℂ) ^ 2)
    rw [norm_neg, norm_real_sq, ← sub_eq_add_neg, ← hX, ← hQa, ← hT] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have nQb : T / 2 ≤ ‖Qb‖ ∧ ‖Qb‖ ≤ 2 * T := by
    have := norm_sq_add_bounds ξ ((β : ℂ) ^ 2)
    rw [norm_real_sq, ← hX, ← hQb, ← hT] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have nX1 : T / 2 ≤ ‖X + 1‖ ∧ ‖X + 1‖ ≤ 2 * T := by
    have := norm_sq_add_bounds ξ 1
    rw [norm_one, ← hX, ← hT] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have nXξ : T / 2 ≤ ‖X - (ξ₁ : ℂ) ^ 2‖ := by
    have := norm_sq_add_bounds ξ (-(ξ₁ : ℂ) ^ 2)
    rw [norm_neg, norm_real_sq, ← sub_eq_add_neg, ← hX, ← hT] at this
    linarith [this.1]
  have eC : hC k b ξ = X * q := by rw [hX, hq]; exact hC_eq k b ξ
  have nq : b / 2 ≤ ‖q‖ := by
    have := hC_lower hk hb him (by rw [← hT]; exact hkb)
    rw [eC, norm_mul, hXn, ← hT] at this
    by_contra hcon
    push Not at hcon
    nlinarith
  have hu : ‖q + b‖ * T ≤ 8 * k := by
    have e : X * (q + b) = 2 * (k : ℂ) * (1 - Complex.cos ξ) := by
      rw [mul_add, ← eC, hX]; unfold hC; ring
    have := norm_two_k_cos hk him
    rw [← e, norm_mul, hXn] at this
    linarith
  have hq0 : q ≠ 0 := by rw [← norm_pos_iff]; linarith
  have hQa0 : Qa ≠ 0 := by rw [← norm_pos_iff]; linarith [nQa.1]
  have hQb0 : Qb ≠ 0 := by rw [← norm_pos_iff]; linarith [nQb.1]
  have hX10 : X + 1 ≠ 0 := by rw [← norm_pos_iff]; linarith [nX1.1]
  have eq : q = (X - (ξ₁ : ℂ) ^ 2) * H4 k b ξ₁ ξ := by rw [hq, hX]; exact W.kd.qF_factor ξ
  have hH : H4 k b ξ₁ ξ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at eq
    exact hq0 eq
  refine ⟨hH, ?_⟩
  have e1 := W.kd.gC_factor ξ
  have e2 := W.G3_factor.2 ξ
  have e4 : gC k b kp ξ = kp + hC k b ξ := rfl
  rw [← hX] at e1 e2
  have hG : Qa * Qb * G3 k b kp ζ₁ β ξ = kp + X * q := by
    rw [hQa, hQb]
    linear_combination (-(X - (ζ₁ : ℂ) ^ 2)) * e2 - e1 + e4 + eC
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = Ered k b kp ξ₁ ζ₁ β ξ := ⟨_, rfl⟩
  have hE0 : E * H4 k b ξ₁ ξ = G3 k b kp ζ₁ β ξ := by
    rw [hE]; unfold Ered; exact div_mul_cancel₀ _ hH
  have hEq : E * q * (Qa * Qb) = (kp + X * q) * (X - (ξ₁ : ℂ) ^ 2) := by
    linear_combination (E * (Qa * Qb)) * eq + ((X - (ξ₁ : ℂ) ^ 2) * (Qa * Qb)) * hE0
      + (X - (ξ₁ : ℂ) ^ 2) * hG
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = aCoef b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  rw [← hX, ← hE, ← ha]
  have ha1 : (a : ℂ) / (X + 1) * (X + 1) = a := div_mul_cancel₀ _ hX10
  have hab : (a : ℂ) * b = kp - b * p := by
    have : a * b = kp - b * p := by rw [ha, hp]; unfold aCoef; field_simp
    exact_mod_cast this
  obtain ⟨N, hN⟩ : ∃ N : ℂ, N = (b : ℂ) * kp * (X * ((1 + p : ℝ) : ℂ) + ((s - ξ₁ ^ 2 : ℝ) : ℂ))
      - (b : ℂ) ^ 2 * (X * ((p + s - p * (β ^ 2 - ζ₁ ^ 2) : ℝ) : ℂ) + ((s * (1 + p) : ℝ) : ℂ))
      + (q + b) * ((b : ℂ) * (X + 1) * (((p : ℝ) : ℂ) * X + (s : ℂ))
          + ((kp - b * p : ℝ) : ℂ) * (Qa * Qb)) := ⟨_, rfl⟩
  have hTN : (E - 1 + (a : ℂ) / (X + 1)) * ((b : ℂ) * q * (Qa * Qb) * (X + 1)) = N := by
    rw [hN, hQa, hQb, hp, hs]
    rw [hQa, hQb] at hEq
    rw [hp] at hab
    push_cast
    push_cast at hab
    linear_combination ((b : ℂ) * (X + 1)) * hEq
      + ((b : ℂ) * q * ((X - (ζ₁ : ℂ) ^ 2) * (X + (β : ℂ) ^ 2))) * ha1
      + (q * ((X - (ζ₁ : ℂ) ^ 2) * (X + (β : ℂ) ^ 2))) * hab
  -- the numerator
  have hp1 : |p| ≤ 1 := hpA.trans hAk1
  have na : ‖X * ((1 + p : ℝ) : ℂ) + ((s - ξ₁ ^ 2 : ℝ) : ℂ)‖ ≤ (3 + ξ₁ ^ 2) * T := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hXn, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |1 + p| ≤ 2 := by
      have := abs_le.mp hp1
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have h3 : |s - ξ₁ ^ 2| ≤ 1 + ξ₁ ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ξ₁]
    nlinarith [sq_nonneg ξ₁]
  have nb : ‖X * ((p + s - p * (β ^ 2 - ζ₁ ^ 2) : ℝ) : ℂ) + ((s * (1 + p) : ℝ) : ℂ)‖
      ≤ Ak * (5 + Z) * T := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hXn, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hpβ : |p * (β ^ 2 - ζ₁ ^ 2)| ≤ Ak * (1 + Z) := by
      rw [abs_mul]
      have : |β ^ 2 - ζ₁ ^ 2| ≤ 1 + Z := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg ζ₁]
      exact mul_le_mul hpA this (abs_nonneg _) hAk0
    have h1 : |p + s - p * (β ^ 2 - ζ₁ ^ 2)| ≤ Ak * (3 + Z) := by
      have := abs_sub (p + s) (p * (β ^ 2 - ζ₁ ^ 2))
      have h' := abs_add_le p s
      rw [abs_of_nonneg hs0] at h'
      nlinarith
    have h3 : |s * (1 + p)| ≤ 2 * Ak := by
      rw [abs_mul, abs_of_nonneg hs0]
      have : |1 + p| ≤ 2 := by
        have := abs_le.mp hp1
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
      nlinarith [abs_nonneg (1 + p)]
    nlinarith [abs_nonneg (p + s - p * (β ^ 2 - ζ₁ ^ 2))]
  have nc : ‖(b : ℂ) * (X + 1) * (((p : ℝ) : ℂ) * X + (s : ℂ))
      + ((kp - b * p : ℝ) : ℂ) * (Qa * Qb)‖ ≤ kp * (8 * b * A + 4) * T ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖((p : ℝ) : ℂ) * X + (s : ℂ)‖ ≤ 2 * Ak * T := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hXn, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith
    have t2 : ‖(b : ℂ) * (X + 1) * (((p : ℝ) : ℂ) * X + (s : ℂ))‖ ≤ b * (2 * T) * (2 * Ak * T) := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hb.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left nX1.2 hb.le) t1 (norm_nonneg _)
        (by positivity)
    have t3 : ‖((kp - b * p : ℝ) : ℂ)‖ ≤ kp + b * Ak := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub kp (b * p)
      rw [abs_of_pos hkp, abs_mul, abs_of_pos hb] at this
      nlinarith
    have t4 : ‖((kp - b * p : ℝ) : ℂ) * (Qa * Qb)‖ ≤ (kp + b * Ak) * ((2 * T) * (2 * T)) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul t3 (mul_le_mul nQa.2 nQb.2 (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)
    rw [hAk] at t2 t4
    nlinarith
  have nN : ‖N‖ ≤ kp * farConst k b ξ₁ A * T := by
    rw [hN]
    refine (norm_add_le _ _).trans ?_
    have s1 := norm_sub_le ((b : ℂ) * kp * (X * ((1 + p : ℝ) : ℂ) + ((s - ξ₁ ^ 2 : ℝ) : ℂ)))
      ((b : ℂ) ^ 2 * (X * ((p + s - p * (β ^ 2 - ζ₁ ^ 2) : ℝ) : ℂ) + ((s * (1 + p) : ℝ) : ℂ)))
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hb.le, Complex.norm_of_nonneg hkp.le,
      norm_mul, norm_pow, Complex.norm_of_nonneg hb.le] at s1
    have s2 : ‖(q + b) * ((b : ℂ) * (X + 1) * (((p : ℝ) : ℂ) * X + (s : ℂ))
        + ((kp - b * p : ℝ) : ℂ) * (Qa * Qb))‖ ≤ 8 * k * (kp * (8 * b * A + 4)) * T := by
      rw [norm_mul]
      have h1 := mul_le_mul_of_nonneg_left nc (norm_nonneg (q + b))
      have h2 : ‖q + b‖ * (kp * (8 * b * A + 4) * T ^ 2)
          = (‖q + b‖ * T) * (kp * (8 * b * A + 4) * T) := by ring
      rw [h2] at h1
      refine h1.trans ?_
      have : 0 ≤ kp * (8 * b * A + 4) * T := by positivity
      nlinarith
    have s3 : b * kp * ((3 + ξ₁ ^ 2) * T) + b ^ 2 * (Ak * (5 + Z) * T)
        + 8 * k * (kp * (8 * b * A + 4)) * T = kp * farConst k b ξ₁ A * T := by
      rw [hAk, hZd]; unfold farConst; ring
    have s4 := mul_le_mul_of_nonneg_left na (by positivity : 0 ≤ b * kp)
    have s5 := mul_le_mul_of_nonneg_left nb (by positivity : 0 ≤ b ^ 2)
    linarith
  -- the denominator
  have nD : b ^ 2 * T ^ 3 / 16 ≤ ‖(b : ℂ) * q * (Qa * Qb) * (X + 1)‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hb.le]
    have d1 : b * (b / 2) ≤ b * ‖q‖ := mul_le_mul_of_nonneg_left nq hb.le
    have d2 : T / 2 * (T / 2) ≤ ‖Qa‖ * ‖Qb‖ :=
      mul_le_mul nQa.1 nQb.1 (by positivity) (norm_nonneg _)
    have d3 : b * (b / 2) * (T / 2 * (T / 2)) ≤ b * ‖q‖ * (‖Qa‖ * ‖Qb‖) :=
      mul_le_mul d1 d2 (by positivity) (by positivity)
    have d4 : b * (b / 2) * (T / 2 * (T / 2)) * (T / 2) ≤ b * ‖q‖ * (‖Qa‖ * ‖Qb‖) * ‖X + 1‖ :=
      mul_le_mul d3 nX1.1 (by positivity) (by positivity)
    linarith
  have hprod : ‖E - 1 + (a : ℂ) / (X + 1)‖ * (b ^ 2 * T ^ 3 / 16) ≤ kp * farConst k b ξ₁ A * T := by
    have := congrArg norm hTN
    rw [norm_mul] at this
    have h1 := mul_le_mul_of_nonneg_left nD (norm_nonneg (E - 1 + (a : ℂ) / (X + 1)))
    linarith
  rw [show kp * (16 * farConst k b ξ₁ A / b ^ 2) / T ^ 2
    = kp * farConst k b ξ₁ A * T / (b ^ 2 * T ^ 3 / 16) by field_simp, le_div_iff₀ (by positivity)]
  exact hprod

theorem WeakData.aCoef_abs (W : WeakData k b kp ξ₁ ζ₁ β A) :
    |aCoef b kp ξ₁ ζ₁ β| ≤ (1 / b + A) * kp := by
  unfold aCoef
  have h1 := W.hp
  have hb := W.kd.hb
  have hkp := W.kd.hkp
  have h2 : |kp / b| = kp / b := abs_of_nonneg (by positivity)
  have h3 := abs_sub (kp / b) (ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2)
  have e : (1 / b + A) * kp = kp / b + A * kp := by ring
  rw [e]; linarith

theorem norm_sq_add_one_ge {ξ : ℂ} (h : |ξ.im| ≤ 1 / 2) : 1 / 4 ≤ ‖ξ ^ 2 + 1‖ := by
  have e : ξ ^ 2 + 1 = (ξ + I) * (-(-ξ + I)) := by
    have : (ξ + I) * (-(-ξ + I)) = ξ ^ 2 - I ^ 2 := by ring
    rw [this, I_sq]; ring
  have h1 := half_le_norm_add_I (ξ := ξ) (by linarith [(abs_le.mp h).1])
  have h2 := half_le_norm_add_I (ξ := -ξ) (by simp only [neg_im]; linarith [(abs_le.mp h).2])
  rw [e, norm_mul, norm_neg]
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **The reduced kernel is uniformly close to one.**  The strip and the constant depend on
`k, b, ξ₁` (and the bound `A`), not on `k_p`. -/
theorem KernelData.weak_kernel {kp₀ ζ₀ : ℝ} (h₀ : KernelData k b kp₀ ξ₁ ζ₀) {A : ℝ}
    (hA : 0 ≤ A) :
    ∃ σ₀ c : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 2 ∧ 0 < c ∧ ∀ kp ζ₁ β : ℝ, WeakData k b kp ξ₁ ζ₁ β A →
      ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → H4 k b ξ₁ ξ ≠ 0 ∧
        ‖Ered k b kp ξ₁ ζ₁ β ξ - 1‖ ≤ c * kp / (1 + ‖ξ‖ ^ 2) ∧
        ‖Ered k b kp ξ₁ ζ₁ β ξ - 1 + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1)‖
          ≤ c * kp / (1 + ‖ξ‖ ^ 2) ^ 2 := by
  have hk := h₀.hk
  have hb := h₀.hb
  have hξ := h₀.hξ
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 + 2 * (ξ₁ + 1) + 16 * k / b := ⟨_, rfl⟩
  have hkb0 : 0 ≤ 16 * k / b := by positivity
  have hR2 : 2 ≤ R := by rw [hR]; linarith
  have hR0 : 0 < R := by linarith
  have hRsq2 : 4 ≤ R ^ 2 := by nlinarith
  have hRZ : 2 * (ξ₁ + 1) ^ 2 ≤ R ^ 2 := by
    have : 2 * (ξ₁ + 1) ≤ R := by rw [hR]; linarith
    nlinarith
  have hRk : 16 * k ≤ b * R ^ 2 := by
    have h1 : 16 * k / b ≤ R := by rw [hR]; linarith
    have h2 : 16 * k ≤ R * b := by rwa [div_le_iff₀ hb] at h1
    nlinarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    h₀.H4_differentiable.continuous.continuousOn
  have hM' : ∀ ξ : ℂ, ‖ξ‖ ≤ R → ‖H4 k b ξ₁ ξ‖ ≤ M := fun ξ h =>
    hM ξ (by rw [mem_closedBall_zero_iff]; exact h)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0 (by simpa using hR0.le))
  obtain ⟨σ₀, cH, hσ₀, hσ₀h, hcH, hlow⟩ := h₀.H4_lower_box hR0.le
  obtain ⟨cD, hcD⟩ : ∃ cD : ℝ, cD = (1 + M * (A * (R ^ 2 + 1))) * 4 / R ^ 4 := ⟨_, rfl⟩
  have hcD0 : 0 ≤ cD := by rw [hcD]; positivity
  obtain ⟨cF, hcF⟩ : ∃ cF : ℝ, cF = 16 * farConst k b ξ₁ A / b ^ 2 := ⟨_, rfl⟩
  have hcF0 : 0 ≤ cF := by rw [hcF]; unfold farConst; positivity
  obtain ⟨aB, haB⟩ : ∃ aB : ℝ, aB = 1 / b + A := ⟨_, rfl⟩
  have haB0 : 0 ≤ aB := by rw [haB]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = cD / cH := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 1 + R ^ 2 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [hY]; nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (g + 4 * aB) * Y ^ 2 + 4 * cF + 4 * aB + 1 := ⟨_, rfl⟩
  have hYY : Y ≤ Y ^ 2 := by nlinarith
  have hc2 : (g + 4 * aB) * Y ^ 2 ≤ c := by rw [hc]; linarith
  have hc1 : g * Y ≤ c := by
    have h1 := mul_le_mul_of_nonneg_left hYY hg0
    have h2 : 0 ≤ 4 * aB * Y ^ 2 := by positivity
    nlinarith
  have hc0 : 0 < c := by
    have : 0 ≤ (g + 4 * aB) * Y ^ 2 := by positivity
    rw [hc]; linarith
  have hc3 : 4 * cF ≤ c := by
    have : 0 ≤ (g + 4 * aB) * Y ^ 2 := by positivity
    rw [hc]; linarith
  have hc4 : 2 * (cF + 2 * aB) ≤ c := by
    have : 0 ≤ (g + 4 * aB) * Y ^ 2 := by positivity
    rw [hc]; linarith
  refine ⟨σ₀, c, hσ₀, hσ₀h, hc0, fun kp ζ₁ β W ξ him => ?_⟩
  have hkp := W.kd.hkp
  have ha := W.aCoef_abs
  rw [← haB] at ha
  have him' : |ξ.im| ≤ 1 / 2 := him.trans hσ₀h
  have hX1 := norm_sq_add_one_ge him'
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = Ered k b kp ξ₁ ζ₁ β ξ := ⟨_, rfl⟩
  obtain ⟨av, hav⟩ : ∃ av : ℂ, av = ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1) := ⟨_, rfl⟩
  rw [← hE, ← hav]
  have haX : ‖av‖ * ‖ξ ^ 2 + 1‖ ≤ aB * kp := by
    rw [hav, norm_div, Complex.norm_real, Real.norm_eq_abs,
      div_mul_cancel₀ _ (by linarith : ‖ξ ^ 2 + 1‖ ≠ 0)]
    exact ha
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ‖ξ‖ ^ 2 := ⟨_, rfl⟩
  rw [← hτ]
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hakp : 0 ≤ aB * kp := by positivity
  rcases le_total ‖ξ‖ R with hin | hout
  · have hH := hlow ξ him hin
    have hHne : H4 k b ξ₁ ξ ≠ 0 := by rw [← norm_pos_iff]; linarith
    have hD := W.D_ball hR0 (by linarith) hRZ hM' ξ hin
    rw [← hcD] at hD
    have hE1 : ‖E - 1‖ ≤ kp * g := by
      have e : E - 1 = (G3 k b kp ζ₁ β ξ - H4 k b ξ₁ ξ) / H4 k b ξ₁ ξ := by
        rw [hE]; unfold Ered; field_simp
      rw [e, norm_div, hg, ← mul_div_assoc]
      exact (div_le_div_of_nonneg_right hD (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hcH hH)
    have ht : 1 + τ ≤ Y := by
      rw [hτ, hY]
      have := pow_le_pow_left₀ (norm_nonneg ξ) hin 2
      linarith
    have hT : ‖E - 1 + av‖ ≤ kp * g + 4 * (aB * kp) := by
      refine (norm_add_le _ _).trans (add_le_add hE1 ?_)
      nlinarith [norm_nonneg av]
    refine ⟨hHne, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      have h1 : ‖E - 1‖ * (1 + τ) ≤ kp * g * Y :=
        mul_le_mul hE1 ht (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hc1 hkp.le
      linarith
    · rw [le_div_iff₀ (by positivity)]
      have h1 : ‖E - 1 + av‖ * (1 + τ) ^ 2 ≤ (kp * g + 4 * (aB * kp)) * Y ^ 2 :=
        mul_le_mul hT (pow_le_pow_left₀ (by positivity) ht 2) (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hc2 hkp.le
      linarith
  · have ht2 : R ^ 2 ≤ τ := by rw [hτ]; exact pow_le_pow_left₀ hR0.le hout 2
    have hfar := W.far_T him' (by rw [← hτ]; linarith) (by rw [← hτ]; linarith)
      (by rw [← hτ]; nlinarith)
    rw [← hE, ← hav, ← hτ, ← hcF] at hfar
    obtain ⟨hHne, hT⟩ := hfar
    have hτ4 : 4 ≤ τ := by linarith
    have p1 : ‖E - 1 + av‖ * τ ^ 2 ≤ kp * cF := by
      rwa [le_div_iff₀ (by positivity)] at hT
    have nX := (norm_sq_add_bounds ξ 1).1
    rw [norm_one, ← hτ] at nX
    have p2 : ‖av‖ * τ ≤ 2 * (aB * kp) := by nlinarith [norm_nonneg av]
    have p3 : ‖E - 1 + av‖ * τ ≤ kp * cF := by
      have h1 : τ ≤ τ ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (E - 1 + av))
      linarith
    have hE1 : ‖E - 1‖ ≤ ‖E - 1 + av‖ + ‖av‖ := by
      have := norm_sub_le (E - 1 + av) av
      rwa [add_sub_cancel_right] at this
    refine ⟨hHne, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left hc4 hkp.le
      nlinarith [norm_nonneg (E - 1), norm_nonneg av, norm_nonneg (E - 1 + av)]
    · rw [le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left hc3 hkp.le
      have h4 : (1 + τ) ^ 2 ≤ 4 * τ ^ 2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (E - 1 + av))
      nlinarith

/-- **The logarithm of the reduced kernel** on a fixed strip, for small `k_p`: it is of order
`k_p / (1 + (Re ξ)²)`, and so is `ξ (log E + a/(ξ²+1))`. -/
theorem KernelData.weak_log {kp₀ ζ₀ : ℝ} (h₀ : KernelData k b kp₀ ξ₁ ζ₀) {A : ℝ}
    (hA : 0 ≤ A) :
    ∃ σ₀ c kp₃ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 2 ∧ 0 < c ∧ 0 < kp₃ ∧
      ∀ kp ζ₁ β : ℝ, WeakData k b kp ξ₁ ζ₁ β A → kp < kp₃ →
      ∀ ξ : ℂ, |ξ.im| ≤ σ₀ → H4 k b ξ₁ ξ ≠ 0 ∧ Ered k b kp ξ₁ ζ₁ β ξ ∈ slitPlane ∧
        ‖Complex.log (Ered k b kp ξ₁ ζ₁ β ξ)‖ ≤ c * kp / (1 + ξ.re ^ 2) ∧
        ‖ξ * (Complex.log (Ered k b kp ξ₁ ζ₁ β ξ)
            + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1))‖ ≤ c * kp / (1 + ξ.re ^ 2) := by
  obtain ⟨σ₀, c₀, hσ₀, hσ₀h, hc₀, hmain⟩ := h₀.weak_kernel hA
  refine ⟨σ₀, 3 / 2 * c₀ + c₀ ^ 2 + c₀, min 1 (1 / (2 * c₀)), hσ₀, hσ₀h, by positivity,
    by positivity, fun kp ζ₁ β W hkp3 ξ him => ?_⟩
  have hkp := W.kd.hkp
  have hkp1 : kp < 1 := hkp3.trans_le (min_le_left _ _)
  have hkpc : c₀ * kp ≤ 1 / 2 := by
    have := hkp3.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨hH, hE1, hT⟩ := hmain kp ζ₁ β W ξ him
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = Ered k b kp ξ₁ ζ₁ β ξ - 1 := ⟨_, rfl⟩
  have hEz : Ered k b kp ξ₁ ζ₁ β ξ = 1 + z := by rw [hz]; ring
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ‖ξ‖ ^ 2 := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hre : ξ.re ^ 2 ≤ τ := by
    rw [hτ]
    exact sq_le_sq' (by linarith [abs_le.mp (Complex.abs_re_le_norm ξ)])
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm ξ))
  rw [← hz, ← hτ] at hE1
  rw [← hτ] at hT
  have hzb : ‖z‖ ≤ c₀ * kp := by
    refine hE1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc₀.le hkp.le]
  have hz2 : ‖z‖ ≤ 1 / 2 := hzb.trans hkpc
  have hmono : ∀ C : ℝ, 0 ≤ C → C / (1 + τ) ≤ C / (1 + ξ.re ^ 2) := fun C hC =>
    div_le_div_of_nonneg_left hC (by positivity) (by linarith)
  refine ⟨hH, ?_, ?_, ?_⟩
  · rw [hEz]; exact mem_slitPlane_of_norm_lt_one (by linarith)
  · rw [hEz]
    refine (Complex.norm_log_one_add_half_le_self hz2).trans ?_
    refine le_trans ?_ (hmono _ (by positivity))
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hE1
    nlinarith [mul_nonneg hc₀.le hkp.le, sq_nonneg c₀, mul_nonneg (sq_nonneg c₀) hkp.le]
  · rw [hEz]
    have hlog : ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
      refine (Complex.norm_log_one_add_sub_self_le (by linarith)).trans ?_
      have h1 : (1 - ‖z‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖z‖)
      linarith
    have hz2' : ‖z‖ ^ 2 ≤ c₀ ^ 2 * kp / (1 + τ) ^ 2 := by
      have h1 : ‖z‖ ^ 2 ≤ (c₀ * kp / (1 + τ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hE1 2
      refine h1.trans ?_
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : c₀ ^ 2 * kp * kp ≤ c₀ ^ 2 * kp * 1 :=
        mul_le_mul_of_nonneg_left hkp1.le (by positivity)
      nlinarith
    have hsum : ‖Complex.log (1 + z) + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1)‖
        ≤ (c₀ ^ 2 + c₀) * kp / (1 + τ) ^ 2 := by
      have e : Complex.log (1 + z) + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1)
          = (Complex.log (1 + z) - z)
            + (Ered k b kp ξ₁ ζ₁ β ξ - 1 + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1)) := by
        rw [hz]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have : (c₀ ^ 2 + c₀) * kp / (1 + τ) ^ 2
          = c₀ ^ 2 * kp / (1 + τ) ^ 2 + c₀ * kp / (1 + τ) ^ 2 := by ring
      rw [this]
      exact add_le_add (hlog.trans hz2') hT
    rw [norm_mul]
    have hn : ‖ξ‖ ≤ 1 + τ := by rw [hτ]; nlinarith [norm_nonneg ξ, sq_nonneg (‖ξ‖ - 1)]
    have hC0 : 0 ≤ (c₀ ^ 2 + c₀) * kp := by positivity
    calc ‖ξ‖ * ‖Complex.log (1 + z) + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1)‖
        ≤ (1 + τ) * ((c₀ ^ 2 + c₀) * kp / (1 + τ) ^ 2) :=
          mul_le_mul hn hsum (norm_nonneg _) (by positivity)
      _ = (c₀ ^ 2 + c₀) * kp / (1 + τ) := by field_simp
      _ ≤ (c₀ ^ 2 + c₀) * kp / (1 + ξ.re ^ 2) := hmono _ hC0
      _ ≤ (3 / 2 * c₀ + c₀ ^ 2 + c₀) * kp / (1 + ξ.re ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_nonneg hc₀.le hkp.le]

end LatticeFracture

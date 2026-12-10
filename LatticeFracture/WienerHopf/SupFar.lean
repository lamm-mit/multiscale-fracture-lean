/-
Far-field expansion of the reduced kernel without a smallness condition on the glue, and the
decay of `ξ (log E + a/(ξ²+1))` on a strip for glue `k/10`.
-/
import LatticeFracture.WienerHopf.SupFactor

namespace LatticeFracture

open Complex MeasureTheory Set

variable {k b kp ξ₁ ζ₁ β A : ℝ}

set_option maxHeartbeats 1600000 in
/-- Far from the origin `E - 1 + a/(ξ²+1)` is of order `1/‖ξ‖⁴`; version of `WeakData.far_T`
with the hypotheses it really uses. -/
theorem far_T_gen (kd : KernelData k b kp ξ₁ ζ₁) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (root : kp = 2 * k * (Real.cosh β - 1) - b * β ^ 2) (hA : 0 ≤ A) {Z : ℝ} (hZ0 : 0 ≤ Z)
    (hζ2 : ζ₁ ^ 2 ≤ Z) (hξ2 : ξ₁ ^ 2 ≤ Z) (hp1' : |ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2| ≤ 1)
    (hpA' : |ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2| ≤ A * kp) (hsA' : ζ₁ ^ 2 * β ^ 2 ≤ A * kp)
    {ξ : ℂ} (him : |ξ.im| ≤ 1 / 2)
    (h2 : 2 ≤ ‖ξ‖ ^ 2) (hZ : 2 * Z ≤ ‖ξ‖ ^ 2) (hkb : 16 * k ≤ b * ‖ξ‖ ^ 2) :
    H4 k b ξ₁ ξ ≠ 0 ∧
      ‖Ered k b kp ξ₁ ζ₁ β ξ - 1 + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1)‖
        ≤ kp * (16 * (b * (3 + ξ₁ ^ 2 + ζ₁ ^ 2 * β ^ 2) + b ^ 2 * A * (5 + Z) + 8 * k * (8 * b * A + 4)) / b ^ 2) / (‖ξ‖ ^ 2) ^ 2 := by
  have hk := kd.hk
  have hb := kd.hb
  have hkp := kd.hkp
  have hζ0 := kd.hζ
  have hξ0 := kd.hξ
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ‖ξ‖ ^ 2 := ⟨_, rfl⟩
  rw [← hT] at h2 hZ hkb ⊢
  have hT0 : 0 < T := by linarith
  have hβ2 : β ^ 2 ≤ 1 := by nlinarith [hβ, hβ1]
  have hβ20 : 0 ≤ β ^ 2 := sq_nonneg β
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ζ₁ ^ 2 * β ^ 2 := ⟨_, rfl⟩
  obtain ⟨Ak, hAk⟩ : ∃ Ak : ℝ, Ak = A * kp := ⟨_, rfl⟩
  have hAk0 : 0 ≤ Ak := by rw [hAk]; positivity
  have hpA : |p| ≤ Ak := by rw [hp, hAk]; exact hpA'
  have hsA : s ≤ Ak := by rw [hs, hAk]; exact hsA'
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
  have eq : q = (X - (ξ₁ : ℂ) ^ 2) * H4 k b ξ₁ ξ := by rw [hq, hX]; exact kd.qF_factor ξ
  have hH : H4 k b ξ₁ ξ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at eq
    exact hq0 eq
  refine ⟨hH, ?_⟩
  have e1 := kd.gC_factor ξ
  have e2 := (kd.G3_factor hβ root).2 ξ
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
  have hp1 : |p| ≤ 1 := by rw [hp]; exact hp1'
  have na : ‖X * ((1 + p : ℝ) : ℂ) + ((s - ξ₁ ^ 2 : ℝ) : ℂ)‖ ≤ (3 + ξ₁ ^ 2 + s) * T := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hXn, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |1 + p| ≤ 2 := by
      have := abs_le.mp hp1
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have h3 : |s - ξ₁ ^ 2| ≤ s + ξ₁ ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ξ₁]
    have h4 : |1 + p| * T ≤ 2 * T := mul_le_mul_of_nonneg_right h1 hT0.le
    have h5 : 0 ≤ (s + ξ₁ ^ 2) * (T - 1) := mul_nonneg (by positivity) (by linarith)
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
  have nN : ‖N‖ ≤ kp * (b * (3 + ξ₁ ^ 2 + ζ₁ ^ 2 * β ^ 2) + b ^ 2 * A * (5 + Z) + 8 * k * (8 * b * A + 4)) * T := by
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
    have s3 : b * kp * ((3 + ξ₁ ^ 2 + s) * T) + b ^ 2 * (Ak * (5 + Z) * T)
        + 8 * k * (kp * (8 * b * A + 4)) * T = kp * (b * (3 + ξ₁ ^ 2 + ζ₁ ^ 2 * β ^ 2) + b ^ 2 * A * (5 + Z) + 8 * k * (8 * b * A + 4)) * T := by
      rw [hAk, hs]; ring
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
  have hprod : ‖E - 1 + (a : ℂ) / (X + 1)‖ * (b ^ 2 * T ^ 3 / 16) ≤ kp * (b * (3 + ξ₁ ^ 2 + ζ₁ ^ 2 * β ^ 2) + b ^ 2 * A * (5 + Z) + 8 * k * (8 * b * A + 4)) * T := by
    have := congrArg norm hTN
    rw [norm_mul] at this
    have h1 := mul_le_mul_of_nonneg_left nD (norm_nonneg (E - 1 + (a : ℂ) / (X + 1)))
    linarith
  rw [show kp * (16 * (b * (3 + ξ₁ ^ 2 + ζ₁ ^ 2 * β ^ 2) + b ^ 2 * A * (5 + Z) + 8 * k * (8 * b * A + 4)) / b ^ 2) / T ^ 2
    = kp * (b * (3 + ξ₁ ^ 2 + ζ₁ ^ 2 * β ^ 2) + b ^ 2 * A * (5 + Z) + 8 * k * (8 * b * A + 4)) * T / (b ^ 2 * T ^ 3 / 16) by field_simp, le_div_iff₀ (by positivity)]
  exact hprod

section sup

variable {k b kp ξ₁ ζ₁ β : ℝ} (S : SupKData k b kp ξ₁ ζ₁ β)
include S

/-- `ζ₁² - ξ₁² - β² = k_p Ψ[ζ₁², -β²]`. -/
theorem SupKData.p_eq : ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 = kp * Dc k ξ₁ ζ₁ β := by
  have hpos := S.kd.Phi0_pos
  have e1 := S.Psi0_c
  have e5 := S.kd.Phi0_q S.root
  have p1 : Psi0 k (ξ₁ ^ 2) (-β ^ 2) * Phi0 k (ξ₁ ^ 2) (-β ^ 2) = 1 := by
    unfold Psi0; field_simp [(hpos _).ne']
  have e2 : kp * Psi0 k (ξ₁ ^ 2) (-β ^ 2) = β ^ 2 * (β ^ 2 + ξ₁ ^ 2) := by
    linear_combination (-Psi0 k (ξ₁ ^ 2) (-β ^ 2)) * e5 + β ^ 2 * (β ^ 2 + ξ₁ ^ 2) * p1
  have e3 := Dt0_mul hpos (q := -β ^ 2) (ζ₁ ^ 2)
  have hc : 0 < ζ₁ ^ 2 + β ^ 2 := by have := S.kd.hζ; have := S.hβ; positivity
  have : (ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 - kp * Dc k ξ₁ ζ₁ β) * (ζ₁ ^ 2 + β ^ 2) = 0 := by
    unfold Dc; linear_combination -e1 + e2 - kp * e3
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

theorem SupKData.p_bounds : 0 ≤ ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 ∧ ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 ≤ 0.2444 := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hD := S.Dc_bounds
  have e : k / 10 * (2.444 / k) = 0.2444 := by field_simp <;> norm_num
  have h1 := mul_le_mul_of_nonneg_left hD.2 hkp.le
  rw [S.kp_eq, e, ← S.kp_eq] at h1
  rw [S.p_eq]
  exact ⟨mul_nonneg hkp.le hD.1, h1⟩

/-- The far-field expansion of the reduced kernel for glue `k/10`. -/
theorem SupKData.far : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℂ, |ξ.im| ≤ 1 / 2 → 32 ≤ ‖ξ‖ ^ 2 →
    ‖Ered k b kp ξ₁ ζ₁ β ξ - 1 + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1)‖
      ≤ C / (‖ξ‖ ^ 2) ^ 2 := by
  have hk := S.kd.hk
  have hb := S.kd.hb
  have hkp := S.kd.hkp
  have hβ := S.hβ
  have hβ1 := S.beta_le_one
  obtain ⟨hp0, hp2⟩ := S.p_bounds
  have hp1 : |ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2| ≤ 1 := by rw [abs_of_nonneg hp0]; linarith
  have hAkp : 60 / k * kp = 6 := by rw [S.kp_eq]; field_simp <;> norm_num
  have hβ2 : β ^ 2 ≤ 1 := by nlinarith
  have hζ := S.zeta_sq_le
  have hs : ζ₁ ^ 2 * β ^ 2 ≤ 60 / k * kp := by
    rw [hAkp]; nlinarith [sq_nonneg ζ₁, sq_nonneg β]
  refine ⟨kp * (16 * (b * (3 + ξ₁ ^ 2 + ζ₁ ^ 2 * β ^ 2) + b ^ 2 * (60 / k) * (5 + 16)
    + 8 * k * (8 * b * (60 / k) + 4)) / b ^ 2), by positivity, fun ξ him hT => ?_⟩
  refine (far_T_gen S.kd hβ hβ1 S.root (A := 60 / k) (by positivity) (Z := 16) (by norm_num)
    (by linarith) S.xi_sq_le hp1 (by rw [hAkp]; linarith) hs him (by linarith) (by linarith) ?_).2
  have h1 := mul_le_mul_of_nonneg_right S.hb (by linarith : (0 : ℝ) ≤ ‖ξ‖ ^ 2)
  nlinarith

/-- **The strip estimates for glue `k/10`**, with the decay of `ξ (log E + a/(ξ²+1))`. -/
theorem SupKData.strip2 : ∃ σ K K₂ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ σ ≤ β / 2 ∧ ∀ ξ : ℂ, |ξ.im| ≤ σ →
    H4 k b ξ₁ ξ ≠ 0 ∧ DifferentiableAt ℂ (wS k b kp ξ₁ ζ₁ β) ξ ∧
      ‖wS k b kp ξ₁ ζ₁ β ξ‖ ≤ K / (1 + ξ.re ^ 2) ∧
      cexp (wS k b kp ξ₁ ζ₁ β ξ) = Ered k b kp ξ₁ ζ₁ β ξ ∧
      ‖ξ * (wS k b kp ξ₁ ζ₁ β ξ + ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) / (ξ ^ 2 + 1))‖
        ≤ K₂ / (1 + ξ.re ^ 2) := by
  obtain ⟨σ, K, hσ, hσh, hσβ, hst⟩ := S.strip
  obtain ⟨C, hC0, hfar⟩ := S.far
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hst 0 (by simpa using hσ.le)).2.2.1
    simpa using this
  have hCK : 0 ≤ C + K ^ 2 := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = ((aCoef b kp ξ₁ ζ₁ β : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← ha]
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ,
      g = fun ξ => ξ * (wS k b kp ξ₁ ζ₁ β ξ + a / (ξ ^ 2 + 1)) := ⟨_, rfl⟩
  have hgξ : ∀ ξ, g ξ = ξ * (wS k b kp ξ₁ ζ₁ β ξ + a / (ξ ^ 2 + 1)) := fun ξ => by rw [hg]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 6 + K := ⟨_, rfl⟩
  have hRc : IsCompact (Icc (-R) R ×ℂ Icc (-σ) σ) := isCompact_Icc.reProdIm isCompact_Icc
  have hgc : ContinuousOn g (Icc (-R) R ×ℂ Icc (-σ) σ) := by
    intro ξ hξ
    have him : |ξ.im| ≤ σ := abs_le.mpr ⟨hξ.2.1, hξ.2.2⟩
    have hne := sq_add_one_ne_zero (him.trans hσh)
    have h2 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 + 1) ξ := by fun_prop
    have h1 : DifferentiableAt ℂ (fun ξ : ℂ => a / (ξ ^ 2 + 1)) ξ :=
      (differentiableAt_const a).div h2 hne
    have h0 : DifferentiableAt ℂ (fun ξ : ℂ => ξ) ξ := differentiableAt_id
    rw [hg]
    exact (h0.mul ((hst ξ him).2.1.add h1)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hRc.exists_bound_of_continuousOn hgc
  refine ⟨σ, K, |M| * (1 + R ^ 2) + 4 * (C + K ^ 2), hσ, hσh, hσβ, fun ξ him => ?_⟩
  obtain ⟨hH, hd, hb1, hexp⟩ := hst ξ him
  refine ⟨hH, hd, hb1, hexp, ?_⟩
  rw [← hgξ]
  rcases le_or_gt |ξ.re| R with hnear | hfarz
  · have hm := hM ξ ⟨⟨(abs_le.mp hnear).1, (abs_le.mp hnear).2⟩,
      ⟨(abs_le.mp him).1, (abs_le.mp him).2⟩⟩
    rw [le_div_iff₀ (by positivity)]
    have hre2 : ξ.re ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.mp hnear).1 (abs_le.mp hnear).2
    have := mul_le_mul (hm.trans (le_abs_self M)) (by linarith : 1 + ξ.re ^ 2 ≤ 1 + R ^ 2)
      (by positivity) (abs_nonneg M)
    linarith
  · obtain ⟨u, hud⟩ : ∃ u : ℝ, u = |ξ.re| := ⟨_, rfl⟩
    rw [← hud] at hfarz
    have hu6 : 6 ≤ u := by linarith
    have hKu : K ≤ u := by linarith
    have hre2 : ξ.re ^ 2 = u ^ 2 := by rw [hud, sq_abs]
    have hT : u ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [hud]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm ξ) 2
    have hnξ : ‖ξ‖ ≤ u + 1 / 2 := by
      rw [hud]; exact (Complex.norm_le_abs_re_add_abs_im ξ).trans (by linarith)
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = wS k b kp ξ₁ ζ₁ β ξ := ⟨_, rfl⟩
    rw [← hw] at hb1 hexp
    have hu2 : 36 ≤ u ^ 2 := by nlinarith
    have hw1 : ‖w‖ ≤ K / u ^ 2 := by
      refine hb1.trans ?_
      rw [hre2]
      exact div_le_div_of_nonneg_left hK (by positivity) (by linarith)
    have hw2 : ‖w‖ ≤ 1 := hw1.trans (by rw [div_le_one (by positivity)]; nlinarith)
    have hf := hfar ξ (him.trans hσh) (by linarith)
    rw [← hexp, ← ha] at hf
    have he := Complex.norm_exp_sub_one_sub_id_le hw2
    have hψ : ‖w + a / (ξ ^ 2 + 1)‖ ≤ (C + K ^ 2) / u ^ 4 := by
      have e : w + a / (ξ ^ 2 + 1) = (cexp w - 1 + a / (ξ ^ 2 + 1)) - (cexp w - 1 - w) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have h1 : C / (‖ξ‖ ^ 2) ^ 2 ≤ C / u ^ 4 := by
        apply div_le_div_of_nonneg_left hC0 (by positivity)
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ ≤ (‖ξ‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
      have h2 : ‖w‖ ^ 2 ≤ K ^ 2 / u ^ 4 := by
        calc ‖w‖ ^ 2 ≤ (K / u ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw1 2
          _ = K ^ 2 / u ^ 4 := by rw [div_pow]; congr 1; ring
      rw [add_div]; linarith
    rw [hgξ, ← hw, norm_mul, hre2]
    calc ‖ξ‖ * ‖w + a / (ξ ^ 2 + 1)‖ ≤ (u + 1 / 2) * ((C + K ^ 2) / u ^ 4) :=
          mul_le_mul hnξ hψ (norm_nonneg _) (by positivity)
      _ ≤ 4 * (C + K ^ 2) / (1 + u ^ 2) := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          have a1 : u + 1 / 2 ≤ u ^ 2 := by nlinarith
          have a2 : 1 + u ^ 2 ≤ 2 * u ^ 2 := by nlinarith
          have a3 : (u + 1 / 2) * (1 + u ^ 2) ≤ u ^ 2 * (2 * u ^ 2) :=
            mul_le_mul a1 a2 (by positivity) (by positivity)
          have a4 := mul_le_mul_of_nonneg_left a3 hCK
          have a5 : 0 ≤ (C + K ^ 2) * u ^ 4 := by positivity
          nlinarith
      _ ≤ (|M| * (1 + R ^ 2) + 4 * (C + K ^ 2)) / (1 + u ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : 0 ≤ |M| * (1 + R ^ 2) := by positivity
          linarith

end sup

end LatticeFracture

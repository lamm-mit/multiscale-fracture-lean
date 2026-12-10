/-
Explicit wake of the harmonic tip profile at glue stiffness `k/10`: behind the tip the
profile is a straight line plus one wave plus a remainder of size `e^{3η}` with explicit
constants.
-/
import LatticeFracture.WienerHopf.SupAhead
import LatticeFracture.WienerHopf.SymbolStrip
import LatticeFracture.WienerHopf.WakeExplicit

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β : ℝ}

section supwake

variable (S : SupKData k b kp ξ₁ ζ₁ β)
include S

/-- The transform of the profile ahead of the tip in the closed upper half plane. -/
theorem SupKData.Up_upper {ξ : ℂ} (h : 0 ≤ ξ.im) :
    Up (LpS k b kp ξ₁ ζ₁ β) ξ = I * β * cexp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0
      - lap (lamF (wS k b kp ξ₁ ζ₁ β)) ξ) / (ξ + β * I) := by
  have hβ := S.hβ
  have hβ1 := S.beta_le_one
  have m0 : cexp (mobF β 0) = β := by
    rw [exp_mob hβ hβ1 (by simp only [zero_im]; linarith)]
    simp
  have mx := exp_mob hβ hβ1 (ξ := ξ) (by linarith)
  have n1 : ξ + I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have n2 : ξ + β * I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have n3 := Complex.exp_ne_zero (lap (lamF (wS k b kp ξ₁ ζ₁ β)) ξ)
  unfold Up cN LpS
  rw [Complex.exp_add, Complex.exp_add, m0, mx, Complex.exp_sub]
  field_simp

/-- Bounds for the transform ahead of the tip on the line `Im ξ = 3`. -/
theorem SupKData.Up_line3 (x : ℝ) :
    ‖Up (LpS k b kp ξ₁ ζ₁ β) (x + (3 : ℝ) * I)‖ ≤ β * Real.exp 0.158 / (3 + β) ∧
    ‖((x : ℂ) + (3 : ℝ) * I) * Up (LpS k b kp ξ₁ ζ₁ β) (x + (3 : ℝ) * I)‖
      ≤ β * Real.exp 0.158 := by
  have hβ := S.hβ
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, ξ = (x : ℂ) + (3 : ℝ) * I := ⟨_, rfl⟩
  have him : ξ.im = 3 := by rw [hξ]; simp
  have hre : ξ.re = x := by rw [hξ]; simp
  rw [← hξ, S.Up_upper (by rw [him]; norm_num)]
  have hE : ‖cexp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0 - lap (lamF (wS k b kp ξ₁ ζ₁ β)) ξ)‖
      ≤ Real.exp 0.158 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have h0 := S.lap_le (ξ := 0) (by simp)
    have h1 := S.lap_le (ξ := ξ) (by rw [him]; norm_num)
    have := (Complex.re_le_norm _).trans (norm_sub_le (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0)
      (lap (lamF (wS k b kp ξ₁ ζ₁ β)) ξ))
    linarith
  have hden : 3 + β ≤ ‖ξ + β * I‖ := by
    have := Complex.abs_im_le_norm (ξ + β * I)
    have e : (ξ + β * I).im = 3 + β := by simp [him]
    rw [e, abs_of_pos (by linarith)] at this
    exact this
  have hden0 : 0 < ‖ξ + β * I‖ := by linarith
  have hnum : ‖ξ‖ ≤ ‖ξ + β * I‖ := by
    rw [← Real.sqrt_sq (norm_nonneg ξ), ← Real.sqrt_sq (norm_nonneg (ξ + β * I))]
    refine Real.sqrt_le_sqrt ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    have e1 : (ξ + β * I).re = ξ.re := by simp
    have e2 : (ξ + β * I).im = 3 + β := by simp [him]
    rw [e1, e2, him]
    nlinarith
  have hn : ‖I * (β : ℂ) * cexp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0
      - lap (lamF (wS k b kp ξ₁ ζ₁ β)) ξ)‖ ≤ β * Real.exp 0.158 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left hE hβ.le
  have hpos : (0 : ℝ) ≤ β * Real.exp 0.158 := by positivity
  constructor
  · rw [norm_div]
    exact div_le_div₀ hpos hn (by linarith) hden
  · rw [norm_mul, norm_div, ← mul_div_assoc, div_le_iff₀ hden0]
    calc ‖ξ‖ * ‖I * (β : ℂ) * cexp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0
          - lap (lamF (wS k b kp ξ₁ ζ₁ β)) ξ)‖
        ≤ ‖ξ + β * I‖ * (β * Real.exp 0.158) :=
          mul_le_mul hnum hn (norm_nonneg _) (norm_nonneg _)
      _ = β * Real.exp 0.158 * ‖ξ + β * I‖ := by ring

/-- **Explicit wake of the tip profile.**  Behind the tip the profile is a straight line plus
one wave, up to `C e^{3η}` with `C = (k_p/k) β e^{0.158} / (2.592 (3 + β))`; its slope is the
slope of line plus wave up to `(k_p/k) β e^{0.158} / 2.592 · e^{3η}`. -/
theorem SupKData.wake_explicit {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) :
    ∃ α₁ : ℂ, ∀ η : ℝ, η ≤ 0 →
      ‖UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η - ((((-(kp / (k - b)) : ℝ) : ℂ) * η + α₁ * I
        + NwF ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm ξ₁ / (2 * (ξ₁ : ℂ) ^ 3) * (I * cexp (-(I * ξ₁ * η)))
        + -(NwF ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm (-(ξ₁ : ℂ))) / (2 * (ξ₁ : ℂ) ^ 3)
          * (I * cexp (-(I * (-ξ₁ : ℝ) * η)))))‖
        ≤ kp / k * (β * Real.exp 0.158 / (3 + β)) / 2.592 * Real.exp (3 * η) ∧
      ‖U1cF k b kp σ (LpS k b kp ξ₁ ζ₁ β) η - ((((-(kp / (k - b)) : ℝ) : ℂ)
        + NwF ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm ξ₁ / (2 * (ξ₁ : ℂ) ^ 3) * (ξ₁ * cexp (-(I * ξ₁ * η)))
        - -(NwF ζ₁ (LpS k b kp ξ₁ ζ₁ β) Lm (-(ξ₁ : ℂ))) / (2 * (ξ₁ : ℂ) ^ 3)
          * (ξ₁ * cexp (-(I * (-ξ₁ : ℝ) * η)))))‖
        ≤ kp / k * (β * Real.exp 0.158) / 2.592 * Real.exp (3 * η) := by
  have hk := S.kd.hk
  have hβ := S.hβ
  have hkp : 0 < kp := by have := S.hN; linarith
  have hbk : b < k := by have := S.hb2; linarith
  obtain ⟨α₁, C, -, -, hrep⟩ := W.wake_line3 (fun ξ h0 h3 =>
    hC_ne_zero_strip hk S.hb hbk h0.ne' (by rw [abs_of_pos h0]; exact h3))
  refine ⟨α₁, fun η hη => ?_⟩
  obtain ⟨h1, h2⟩ := hrep η hη
  rw [h1, h2]
  have hL : ∀ x : ℝ, k * (6 * (1 + (0.216 * x) ^ 2)) ≤ ‖hC k b (x + (3 : ℝ) * I)‖ := by
    intro x
    refine le_trans ?_ (hC_line3_lower hk S.hb S.hb2 x)
    have : 6 * (1 + (0.216 * x) ^ 2) ≤ 6 + 0.28 * x ^ 2 := by nlinarith [sq_nonneg x]
    exact mul_le_mul_of_nonneg_left this hk.le
  have hpos : ∀ x : ℝ, (0 : ℝ) < k * (6 * (1 + (0.216 * x) ^ 2)) := fun x => by positivity
  constructor
  · have hb : ∀ x : ℝ, ‖Phi k b kp (LpS k b kp ξ₁ ζ₁ β) (x + (3 : ℝ) * I)‖
        ≤ (kp / k * (β * Real.exp 0.158 / (3 + β)) / 6) / (1 + (0.216 * x) ^ 2) := by
      intro x
      have hU := (S.Up_line3 x).1
      unfold Phi
      rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkp]
      have e : (kp / k * (β * Real.exp 0.158 / (3 + β)) / 6) / (1 + (0.216 * x) ^ 2)
          = kp * (β * Real.exp 0.158 / (3 + β)) / (k * (6 * (1 + (0.216 * x) ^ 2))) := by
        field_simp
      rw [e]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hU hkp.le) (hpos x) (hL x)
    have := invT_norm_le_scaled (s := 0.216) (by norm_num) hb η
    refine this.trans (le_of_eq ?_)
    ring
  · have hb : ∀ x : ℝ, ‖(fun ξ => -(I * ξ) * Phi k b kp (LpS k b kp ξ₁ ζ₁ β) ξ)
        (x + (3 : ℝ) * I)‖
        ≤ (kp / k * (β * Real.exp 0.158) / 6) / (1 + (0.216 * x) ^ 2) := by
      intro x
      have hU := (S.Up_line3 x).2
      have e0 : -(I * ((x : ℂ) + (3 : ℝ) * I)) * Phi k b kp (LpS k b kp ξ₁ ζ₁ β)
          (x + (3 : ℝ) * I) = I * (kp * (((x : ℂ) + (3 : ℝ) * I)
            * Up (LpS k b kp ξ₁ ζ₁ β) (x + (3 : ℝ) * I))) / hC k b (x + (3 : ℝ) * I) := by
        unfold Phi; ring
      show ‖-(I * ((x : ℂ) + (3 : ℝ) * I)) * Phi k b kp (LpS k b kp ξ₁ ζ₁ β)
          (x + (3 : ℝ) * I)‖ ≤ _
      rw [e0, norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hkp]
      have e : (kp / k * (β * Real.exp 0.158) / 6) / (1 + (0.216 * x) ^ 2)
          = kp * (β * Real.exp 0.158) / (k * (6 * (1 + (0.216 * x) ^ 2))) := by
        field_simp
      rw [e]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hU hkp.le) (hpos x) (hL x)
    have := invT_norm_le_scaled (G := fun ξ => -(I * ξ) * Phi k b kp (LpS k b kp ξ₁ ζ₁ β) ξ)
      (y := 3) (A := kp / k * (β * Real.exp 0.158) / 6) (s := 0.216) (by norm_num) hb η
    refine this.trans (le_of_eq ?_)
    ring

end supwake

end LatticeFracture

/-
# The scaled force on the deeper line `Im ξ = -7/2`

The function `T = invT (F · RMq) (-3)` that carries the tip part of the force response was
bounded with the single quadratic minorant of the chain symbol on `Im ξ = -3`
(`WHData.scaled_invT3'`, class constant about `0.46 / k`).  Here the inversion line is moved
down to `Im ξ = -7/2`, where the piecewise minorant of `SymbolDeepPieces` is available:
`F · RMq = scG / hC` with a numerator bounded by `‖ξ‖ ‖F ξ‖ (1 + (1 + ξ₁²)/c) e^B`, so

  `‖T(s)‖ ≤ N (1 + 4 (1 + ξ₁²)/45) e^B · 0.1718 / k · e^{-7s/2}`   for `s ≥ 0`,

with `N` a bound of `‖ξ‖ ‖F ξ‖` on the deeper line only.
-/
import LatticeFracture.WienerHopf.TipConv
import LatticeFracture.WienerHopf.LowDeep

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Numerator of the scaled force over the chain symbol. -/
noncomputable def scG (ξ₁ : ℝ) (Lm F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  F ξ * (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) / ((ξ ^ 2 + 1) * (ξ - I) * cexp (Lm ξ))

section

variable {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
include W

theorem WHData.scaled_eq_scG (F : ℂ → ℂ) {ξ : ℂ} (hne : hC k b ξ ≠ 0) (him : ξ.im < -1) :
    F ξ * RMq (qU k b ξ₁) Lm ξ = scG ξ₁ Lm F ξ / hC k b ξ := by
  have hf := W.kd.hC_factor ξ
  rw [hf] at hne
  have hH : H4 k b ξ₁ ξ ≠ 0 := (mul_ne_zero_iff.mp hne).2
  have hx : ξ ^ 2 ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).1
  have hq : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).2
  have h2 : ξ - I ≠ 0 := sub_I_ne_zero' (by linarith)
  have hp : ξ + I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have h1 : ξ ^ 2 + 1 ≠ 0 := by
    rw [sq_add_one_factor]; exact mul_ne_zero hp h2
  have hE : cexp (Lm ξ) ≠ 0 := Complex.exp_ne_zero _
  have hξ0 : ξ ≠ 0 := fun h => hx (by rw [h]; ring)
  rw [hf]
  unfold RMq qU scG
  field_simp

omit W in
theorem scG_differentiableAt {F : ℂ → ℂ} {ξ : ℂ} (hF : DifferentiableAt ℂ F ξ)
    (hL : DifferentiableAt ℂ Lm ξ) (him : ξ.im < -1) : DifferentiableAt ℂ (scG ξ₁ Lm F) ξ := by
  have h2 : ξ - I ≠ 0 := sub_I_ne_zero' (by linarith)
  have hp : ξ + I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have h1 : ξ ^ 2 + 1 ≠ 0 := by
    rw [sq_add_one_factor]; exact mul_ne_zero hp h2
  unfold scG
  refine (hF.mul (by fun_prop)).div ((by fun_prop : DifferentiableAt ℂ
    (fun ξ : ℂ => (ξ ^ 2 + 1) * (ξ - I)) ξ).mul hL.cexp)
    (mul_ne_zero (mul_ne_zero h1 h2) (Complex.exp_ne_zero _))

/-- Size of the numerator below `Im ξ = -1` in terms of `‖ξ‖ ‖F ξ‖`. -/
theorem WHData.scG_norm_le (F : ℂ → ℂ) {ξ : ℂ} {c : ℝ} (him : ξ.im ≤ 0) (hc : 0 < c)
    (hq : c ≤ ‖ξ ^ 2 + 1‖) :
    ‖scG ξ₁ Lm F ξ‖ ≤ ‖ξ‖ * ‖F ξ‖ * (1 + (1 + ξ₁ ^ 2) / c) * Real.exp B := by
  have hσ0 := W.hσ
  have hE : Real.exp (-B) ≤ ‖cexp (Lm ξ)‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg (W.Lm_bdd ξ (by linarith)))).trans (norm_cexp_ge _)
  have hE1 : 1 ≤ Real.exp B * ‖cexp (Lm ξ)‖ := by
    have := mul_le_mul_of_nonneg_left hE (Real.exp_nonneg B)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have hI : 0 < ‖ξ - I‖ := norm_pos_iff.mpr (sub_I_ne_zero' (by linarith))
  have hq0 : 0 < ‖ξ ^ 2 + 1‖ := lt_of_lt_of_le hc hq
  have hEp : 0 < ‖cexp (Lm ξ)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hQ : ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖ ≤ ‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / c) := by
    have e : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 = (ξ ^ 2 + 1) - ((1 + ξ₁ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have t := norm_sub_le (ξ ^ 2 + 1) ((1 + ξ₁ ^ 2 : ℝ) : ℂ)
    rw [← e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at t
    have t2 : (1 + ξ₁ ^ 2) ≤ ‖ξ ^ 2 + 1‖ * ((1 + ξ₁ ^ 2) / c) := by
      rw [← mul_div_assoc, le_div_iff₀ hc]
      nlinarith [sq_nonneg ξ₁]
    linarith
  have hxi : ‖ξ‖ ≤ ‖ξ - I‖ := norm_le_norm_sub_I him
  unfold scG
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
    div_le_iff₀ (by positivity)]
  have s1 : ‖F ξ‖ * (‖ξ‖ ^ 2 * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖)
      ≤ ‖F ξ‖ * (‖ξ‖ * ‖ξ - I‖ * (‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / c))) := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxi (norm_nonneg _)) hQ (norm_nonneg _)
      (by positivity)
  have hX : 0 ≤ ‖F ξ‖ * (‖ξ‖ * ‖ξ - I‖ * (‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / c))) := by
    positivity
  have s2 := mul_le_mul_of_nonneg_left hE1 hX
  calc ‖F ξ‖ * (‖ξ‖ ^ 2 * ‖ξ ^ 2 - (ξ₁ : ℂ) ^ 2‖)
      ≤ ‖F ξ‖ * (‖ξ‖ * ‖ξ - I‖ * (‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / c))) := s1
    _ = ‖F ξ‖ * (‖ξ‖ * ‖ξ - I‖ * (‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / c))) * 1 := by ring
    _ ≤ ‖F ξ‖ * (‖ξ‖ * ‖ξ - I‖ * (‖ξ ^ 2 + 1‖ * (1 + (1 + ξ₁ ^ 2) / c)))
          * (Real.exp B * ‖cexp (Lm ξ)‖) := s2
    _ = ‖ξ‖ * ‖F ξ‖ * (1 + (1 + ξ₁ ^ 2) / c) * Real.exp B
          * (‖ξ ^ 2 + 1‖ * ‖ξ - I‖ * ‖cexp (Lm ξ)‖) := by ring

omit W in
theorem sq_add_one_norm_ge {ξ : ℂ} {t : ℝ} (ht : 1 ≤ t) (him : ξ.im ≤ -t) :
    (t - 1) * (t + 1) ≤ ‖ξ ^ 2 + 1‖ := by
  have hp1 : t - 1 ≤ ‖ξ + I‖ := by
    have := Complex.abs_im_le_norm (ξ + I)
    rw [add_im, I_im] at this
    have h2 : t - 1 ≤ |ξ.im + 1| := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  have hm1 : t + 1 ≤ ‖ξ - I‖ := by
    have := Complex.abs_im_le_norm (ξ - I)
    rw [sub_im, I_im] at this
    have h2 : t + 1 ≤ |ξ.im - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  rw [sq_add_one_factor, norm_mul]
  exact mul_le_mul hp1 hm1 (by linarith) (by linarith [norm_nonneg (ξ + I)])

/-- **The function `T` on the deeper line**: for `s ≥ 0`, with `N` a bound of `‖ξ‖ ‖F ξ‖` on
`Im ξ = -7/2` and any bound `N'` of it in the strip between the two lines. -/
theorem WHData.scaled_invT35 (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) {F : ℂ → ℂ}
    {N N' : ℝ} (hF : ∀ ξ : ℂ, ξ.im ≤ 0 → DifferentiableAt ℂ F ξ)
    (hFs : ∀ ξ : ℂ, -(7 / 2) ≤ ξ.im → ξ.im ≤ -3 → ‖ξ‖ * ‖F ξ‖ ≤ N')
    (hFl : ∀ x : ℝ, ‖(x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I‖
      * ‖F ((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I)‖ ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    ‖invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3) s‖
      ≤ N * (1 + (1 + ξ₁ ^ 2) / (45 / 4)) * Real.exp B * 0.1718 / k
        * Real.exp (-(7 / 2) * s) := by
  have hk := W.kd.hk
  have hσ0 := W.hσ
  have hb1 : b < k := by linarith
  have hb0 : 0 < b := by linarith
  have hne : ∀ ξ : ℂ, -(7 / 2) ≤ ξ.im → ξ.im ≤ -3 → hC k b ξ ≠ 0 := fun ξ h1 h2 =>
    hC_ne_zero_strip35 hk hb hb1 (by linarith) (by rw [abs_le]; constructor <;> linarith)
  have him3 : ∀ x : ℝ, ((x : ℂ) + ((-3 : ℝ) : ℂ) * I).im = -3 := fun x => by simp
  have him35 : ∀ x : ℝ, ((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I).im = -(7 / 2) := fun x => by simp
  have hN' : 0 ≤ N' :=
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans
      (hFs ((0 : ℝ) + ((-3 : ℝ) : ℂ) * I) (by rw [him3]; norm_num) (by rw [him3]))
  -- the two lines carry `scG / hC`
  have c3 : invT (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) (-3) s
      = invT (fun ζ => scG ξ₁ Lm F ζ / hC k b ζ) (-3) s := by
    have hpt : ∀ x : ℝ, (fun ζ => F ζ * RMq (qU k b ξ₁) Lm ζ) ((x : ℂ) + ((-3 : ℝ) : ℂ) * I)
        = (fun ζ => scG ξ₁ Lm F ζ / hC k b ζ) ((x : ℂ) + ((-3 : ℝ) : ℂ) * I) := by
      intro x
      have i1 : -(7 / 2) ≤ ((x : ℂ) + ((-3 : ℝ) : ℂ) * I).im := by rw [him3]; norm_num
      have i2 : ((x : ℂ) + ((-3 : ℝ) : ℂ) * I).im ≤ -3 := by rw [him3]
      have i3 : ((x : ℂ) + ((-3 : ℝ) : ℂ) * I).im < -1 := by rw [him3]; norm_num
      exact W.scaled_eq_scG F (hne _ i1 i2) i3
    exact invT_congr hpt s
  -- shift to the deeper line
  have hshift : invT (fun ζ => scG ξ₁ Lm F ζ / hC k b ζ) (-3) s
      = invT (fun ζ => scG ξ₁ Lm F ζ / hC k b ζ) (-(7 / 2)) s := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 + 50 * k / b := ⟨_, rfl⟩
    have hX1 : 1 ≤ X := by
      rw [hX]; have : 0 ≤ 50 * k / b := by positivity
      linarith
    obtain ⟨K', hK'⟩ := band_bound_of_far (Ψ := fun ξ => 1 / hC k b ξ) (y₁ := -(7 / 2))
      (y₂ := -3) (K := 2 / b) hX1
      (fun ξ h1 h2 => ((differentiableAt_const _).div (hC_differentiableAt k b ξ)
        (hne ξ h1 h2)).continuousAt)
      (fun ξ h1 h2 h3 => by
        have hlow := hC_far_band35 hk hb0 (ξ := ξ) (by rw [abs_le]; constructor <;> linarith)
          (by rw [← hX]; exact h3)
        have hx0 : 0 < |ξ.re| := by linarith
        have hp : 0 < b / 2 * |ξ.re| ^ 2 := by positivity
        rw [norm_div, norm_one, div_le_div_iff₀ (lt_of_lt_of_le hp hlow) (by positivity)]
        calc 1 * |ξ.re| ^ 2 = 2 / b * (b / 2 * |ξ.re| ^ 2) := by field_simp
          _ ≤ 2 / b * ‖hC k b ξ‖ := mul_le_mul_of_nonneg_left hlow (by positivity))
    rw [invT_eq_lineInt, invT_eq_lineInt]
    refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
    symm
    refine lineInt_eq (y₁ := -(7 / 2)) (y₂ := -3)
      (K := N' * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B * K') (by norm_num)
      (fun ξ h1 h2 => ?_) (fun ξ h1 h2 => ?_)
    · exact ((scG_differentiableAt (hF ξ (by linarith)) (W.Lm_diff ξ (by linarith))
        (by linarith)).div (hC_differentiableAt k b ξ) (hne ξ h1 h2)).mul (by fun_prop)
    · have h8 : (8 : ℝ) ≤ ‖ξ ^ 2 + 1‖ := by
        have := sq_add_one_norm_ge (ξ := ξ) (t := 3) (by norm_num) h2
        rwa [show ((3 : ℝ) - 1) * (3 + 1) = 8 by norm_num] at this
      have hG := W.scG_norm_le F (ξ := ξ) (c := 8) (by linarith) (by norm_num) h8
      have hG2 : ‖scG ξ₁ Lm F ξ‖ ≤ N' * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B :=
        hG.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hFs ξ h1 h2) (by positivity)) (Real.exp_nonneg _))
      have hH := hK' ξ h1 h2
      have hE : Real.exp (ξ.im * s) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hK0 : 0 ≤ K' / (1 + ξ.re ^ 2) := (norm_nonneg _).trans hH
      rw [norm_mul, norm_cexp_neg_I_mul, div_eq_mul_one_div, norm_mul]
      calc ‖scG ξ₁ Lm F ξ‖ * ‖1 / hC k b ξ‖ * Real.exp (ξ.im * s)
          ≤ N' * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B * (K' / (1 + ξ.re ^ 2)) * 1 :=
            mul_le_mul (mul_le_mul hG2 hH (norm_nonneg _) (by positivity)) hE
              (Real.exp_nonneg _) (by positivity)
        _ = N' * (1 + (1 + ξ₁ ^ 2) / 8) * Real.exp B * K' / (1 + ξ.re ^ 2) := by ring
  rw [c3, hshift]
  have hN : 0 ≤ N := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hFl 0)
  have key := lowG_line35 (G := scG ξ₁ Lm F) (a := -1)
    (A := N * (1 + (1 + ξ₁ ^ 2) / (45 / 4)) * Real.exp B) hk hb hb2 (fun x => by
      have h45 : (45 / 4 : ℝ) ≤ ‖((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I) ^ 2 + 1‖ := by
        have := sq_add_one_norm_ge (ξ := (x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I) (t := 7 / 2)
          (by norm_num) (by rw [him35 x])
        rwa [show ((7 / 2 : ℝ) - 1) * (7 / 2 + 1) = 45 / 4 by norm_num] at this
      have hG := W.scG_norm_le F (ξ := (x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I) (c := 45 / 4)
        (by rw [him35 x]; norm_num) (by norm_num) h45
      rw [show (7 / 2 : ℝ) * (-1 + 1) = 0 by ring, Real.exp_zero, mul_one]
      exact hG.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hFl x) (by positivity)) (Real.exp_nonneg _))) s
  rw [show s - -1 - 1 = s by ring] at key
  exact key

end

section

variable {a γ M : ℝ} {g₁ g₁' g₂ g₂' : ℝ → ℝ} (h : StepForce a γ M g₁ g₁' g₂ g₂')
include h

/-- **Sharp decay constant of the transform of the force on the line `Im ξ = -7/2`**: only the
jump at `a`, the value at `a + 1` and the derivatives of the force enter. -/
theorem StepForce.sfF_line35_decay_sharp {J₀ J₁ D₁ D₂ : ℝ} (hJ0 : |g₁ a - g₂ a| ≤ J₀)
    (hJ1 : |g₂ (a + 1)| ≤ J₁) (hD1 : ∀ t, t ≤ a → |g₁' t| ≤ D₁)
    (hD2 : ∀ t, a ≤ t → t ≤ a + 1 → |g₂' t| ≤ D₂) (x : ℝ) :
    ‖(x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I‖ * ‖sfF a g₁ g₂ ((x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I)‖
      ≤ (J₀ * Real.exp (-(7 / 2)) + J₁ + D₁ * (Real.exp (-(7 / 2)) / (7 / 2)) + D₂ / (7 / 2))
        * Real.exp (7 / 2 * (a + 1)) := by
  have hγ := h.hγ
  set ξ : ℂ := (x : ℂ) + ((-(7 / 2) : ℝ) : ℂ) * I with hξdef
  have him : ξ.im = -(7 / 2) := by simp [hξdef]
  have hn : ∀ t : ℝ, ‖cexp (I * ξ * t)‖ = Real.exp (7 / 2 * t) := by
    intro t
    rw [Complex.norm_exp]; congr 1; simp [him]
  have e4 : Real.exp (7 / 2 * a) = Real.exp (-(7 / 2)) * Real.exp (7 / 2 * (a + 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hD1' : 0 ≤ D₁ := (abs_nonneg _).trans (hD1 a le_rfl)
  have hD2' : 0 ≤ D₂ := (abs_nonneg _).trans (hD2 a le_rfl (by linarith))
  -- the part behind `a`
  have hz : -γ < (-ξ).im := by rw [neg_im, him]; linarith
  have hd := lap_deriv h.f_deriv h.f'_cont h.f_bdd h.f'_bdd hz
  have hbd' : ExpBdd (fun t : ℝ => -(g₁' (a - t) : ℂ)) D₁ 0 := by
    intro t ht
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    simpa using hD1 (a - t) (by linarith)
  have l2 : ‖lap (fun t : ℝ => -(g₁' (a - t) : ℂ)) (-ξ)‖ ≤ D₁ / (7 / 2) := by
    have := lap_norm_le hbd' (ξ := -ξ) (by rw [neg_im, him]; norm_num)
    rwa [neg_im, him, neg_neg, sub_zero] at this
  -- the window
  have w2 : ‖∫ t in a..(a + 1), (g₂' t : ℂ) * cexp (I * ξ * t)‖
      ≤ D₂ / (7 / 2) * Real.exp (7 / 2 * (a + 1)) := by
    have hle : (a : ℝ) ≤ a + 1 := by linarith
    have hpt : ∀ t ∈ Set.Icc a (a + 1), ‖(g₂' t : ℂ) * cexp (I * ξ * t)‖
        ≤ D₂ * Real.exp (7 / 2 * t) := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hn]
      exact mul_le_mul_of_nonneg_right (hD2 t ht.1 ht.2) (Real.exp_nonneg _)
    have hcont : Continuous fun t : ℝ => D₂ * Real.exp (7 / 2 * t) := by fun_prop
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall fun t ht => hpt t ⟨ht.1.le, ht.2⟩)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a + 1))
    have hprim : ∀ t ∈ Set.uIcc a (a + 1),
        HasDerivAt (fun t : ℝ => D₂ * (Real.exp (7 / 2 * t) / (7 / 2))) (D₂ * Real.exp (7 / 2 * t)) t := by
      intro t _
      have h0 : HasDerivAt (fun t : ℝ => 7 / 2 * t) (7 / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (7 / 2 : ℝ)
      exact ((h0.exp.div_const (7 / 2)).const_mul D₂).congr_deriv (by field_simp)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a (a + 1))
    rw [h2] at h1
    refine h1.trans ?_
    have : 0 ≤ D₂ * (Real.exp (7 / 2 * a) / (7 / 2)) := by positivity
    linarith
  have hparts : I * ξ * ∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t)
      = (g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ)) - (g₂ a : ℂ) * cexp (I * ξ * a)
        - ∫ t in a..(a + 1), (g₂' t : ℂ) * cexp (I * ξ * t) := by
    have hder : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
        (fun t : ℝ => (g₂ t : ℂ) * cexp (I * ξ * t))
        ((g₂' t : ℂ) * cexp (I * ξ * t) + (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))) t :=
      fun t _ => ((h.d2 t).ofReal_comp).mul (hasDerivAt_cexp_I_mul ξ t)
    have hc2 := h.c2
    have hg2 := h.g2_cont
    have i1 : IntervalIntegrable (fun t : ℝ => (g₂' t : ℂ) * cexp (I * ξ * t)) volume a
        (a + 1) := (by fun_prop : Continuous fun t : ℝ =>
          (g₂' t : ℂ) * cexp (I * ξ * t)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t : ℝ => (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))) volume a
        (a + 1) := (by fun_prop : Continuous fun t : ℝ =>
          (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))).intervalIntegrable _ _
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (i1.add i2)
    rw [intervalIntegral.integral_add i1 i2] at key
    have e : ∫ t in a..(a + 1), (g₂ t : ℂ) * (I * ξ * cexp (I * ξ * t))
        = I * ξ * ∫ t in a..(a + 1), (g₂ t : ℂ) * cexp (I * ξ * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [e] at key
    linear_combination key
  -- the identity for `i ξ F`
  have hall : I * ξ * sfF a g₁ g₂ ξ
      = ((g₁ a - g₂ a : ℝ) : ℂ) * cexp (I * ξ * a)
        + (g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ))
        + cexp (I * ξ * a) * lap (fun t : ℝ => -(g₁' (a - t) : ℂ)) (-ξ)
        - ∫ t in a..(a + 1), (g₂' t : ℂ) * cexp (I * ξ * t) := by
    unfold sfF
    have hd0 : ((g₁ (a - (0 : ℝ)) : ℝ) : ℂ) = (g₁ a : ℂ) := by simp
    rw [hd0] at hd
    push_cast at hparts ⊢
    linear_combination (-cexp (I * ξ * a)) * hd + hparts
  have e : ‖ξ‖ * ‖sfF a g₁ g₂ ξ‖ = ‖I * ξ * sfF a g₁ g₂ ξ‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  rw [e, hall]
  have b1 : ‖((g₁ a - g₂ a : ℝ) : ℂ) * cexp (I * ξ * a)‖
      ≤ J₀ * Real.exp (-(7 / 2)) * Real.exp (7 / 2 * (a + 1)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hn, e4]
    have := mul_le_mul_of_nonneg_right hJ0
      (by positivity : (0 : ℝ) ≤ Real.exp (-(7 / 2)) * Real.exp (7 / 2 * (a + 1)))
    linarith
  have b2 : ‖(g₂ (a + 1) : ℂ) * cexp (I * ξ * (a + 1 : ℝ))‖ ≤ J₁ * Real.exp (7 / 2 * (a + 1)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hn]
    exact mul_le_mul_of_nonneg_right hJ1 (Real.exp_nonneg _)
  have b3 : ‖cexp (I * ξ * a) * lap (fun t : ℝ => -(g₁' (a - t) : ℂ)) (-ξ)‖
      ≤ D₁ * (Real.exp (-(7 / 2)) / (7 / 2)) * Real.exp (7 / 2 * (a + 1)) := by
    rw [norm_mul, hn, e4]
    have := mul_le_mul_of_nonneg_left l2
      (by positivity : (0 : ℝ) ≤ Real.exp (-(7 / 2)) * Real.exp (7 / 2 * (a + 1)))
    linarith
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add b1 b2)) b3)) w2).trans (le_of_eq ?_)
  ring

end

end LatticeFracture

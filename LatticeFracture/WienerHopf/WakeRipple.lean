/-
# The wake of the soft-glue crack is nearly flat: explicit ripple amplitude

For the steady crack of the harmonic chain the wake is `ε η + c₀ + A cos(ξ₁ η + φ)` up to an
exponentially small remainder.  The energy radiated by the wave is known exactly
(`LatticeCrackSolution.radiated_wave`) and is small for soft glue
(`soft_glue_resistance`).  This gives the amplitude of the ripple in bond stretch and in
velocity, `|A ξ₁|`, explicitly:

  `(A ξ₁)² ≤ 4 (k_p/k) · k/(12 (k - m w²)) · (k/(k - m w²) + 7.32) · ε²`.

So the hypothesis "nearly flat wake" of `Fracture/NearFlatWake` is a theorem for the
harmonic crack, with `δ` of order `√(k_p/k) ε`.
-/
import LatticeFracture.WienerHopf.SoftStretch
import LatticeFracture.Fracture.NearFlatWake

namespace LatticeFracture

open Real Filter Topology

/-- Lower bound of the radiation coefficient in terms of the distance to the sound speed. -/
theorem radiation_coeff_ge {k b ξ : ℝ} (hk : 0 < k) (hlo : k / 4 ≤ b)
    (hξ : 0 < ξ) (hd : b * ξ ^ 2 = 2 * k * (1 - cos ξ)) :
    ξ ^ 2 * (k - b) / (4 * k) ≤ 2 * (1 - cos ξ) - ξ * sin ξ := by
  have hcos : -1 ≤ cos ξ := neg_one_le_cos ξ
  have hξ2 : ξ ^ 2 ≤ 16 := by nlinarith [sq_nonneg ξ]
  set x : ℝ := ξ / 2 with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx2 : x ^ 2 ≤ 4 := by rw [hx]; nlinarith
  have hxle : x ≤ 2 := by nlinarith
  have hxπ : x < π := by linarith [pi_gt_three]
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 hxπ
  have hξx : ξ = 2 * x := by rw [hx]; ring
  have h1c : 1 - cos ξ = 2 * sin x ^ 2 := one_sub_cos_eq ξ
  have hsinξ : sin ξ = 2 * sin x * cos x := by rw [hξx]; exact sin_two_mul x
  -- sin x ≥ x / 2
  have hs2 : x ^ 2 / 4 ≤ sin x ^ 2 := by
    have e : b * x ^ 2 = k * sin x ^ 2 := by
      have := hd; rw [h1c, hξx] at this; nlinarith
    have : k / 4 * x ^ 2 ≤ k * sin x ^ 2 := by
      rw [← e]; exact mul_le_mul_of_nonneg_right hlo (sq_nonneg x)
    nlinarith
  have hsx : x / 2 ≤ sin x := by
    by_contra hc
    have hc' : sin x < x / 2 := not_le.mp hc
    nlinarith
  -- sin x - x cos x ≥ x³/6
  have h3 : x ^ 3 / 6 ≤ sin x - x * cos x := by
    have a1 := sin_ge_cubic hx0.le
    have a2 := mul_le_mul_of_nonneg_left (cos_le_quartic hx0.le) hx0.le
    have a3 : x ^ 5 ≤ 4 * x ^ 3 := by
      have : x ^ 5 = x ^ 2 * x ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hx2 (by positivity)
    nlinarith
  have hcoef : 2 * (1 - cos ξ) - ξ * sin ξ = 4 * sin x * (sin x - x * cos x) := by
    rw [h1c, hsinξ, hξx]; ring
  have h4 : x ^ 4 / 3 ≤ 4 * sin x * (sin x - x * cos x) := by
    have h5 : 0 ≤ x ^ 3 / 6 := by positivity
    have := mul_le_mul hsx h3 h5 hsin.le
    nlinarith
  -- k ξ² ≥ 12 (k - b)
  have hq := cos_le_quartic hξ.le
  have h6 : 12 * (k - b) ≤ k * ξ ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * k)
    have h1 : k * ξ ^ 2 - k * ξ ^ 4 / 12 ≤ b * ξ ^ 2 := by nlinarith
    have hpos : 0 < ξ ^ 2 := by positivity
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hpos]
  rw [hcoef]
  refine le_trans ?_ h4
  rw [div_le_iff₀ (by positivity)]
  have e : x ^ 4 / 3 * (4 * k) = ξ ^ 2 * (k * ξ ^ 2) / 12 := by rw [hx]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left h6 (sq_nonneg ξ)
  linarith

section

variable {k m w : ℝ}

/-- **Explicit ripple amplitude of the wake, soft glue.**  For every steady crack of the
harmonic chain with `k_p ≤ k/400` and speed between half the sound speed and the sound
speed, the wave left behind has
`(A ξ₁)² ≤ 4 (k_p/k) · k/(12 (k - m w²)) · (k/(k - m w²) + 7.32) · ε²`. -/
theorem soft_glue_wake_ripple (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 400 * kp ≤ k)
    {r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    (A * ξ₁) ^ 2
      ≤ 4 * (kp / k * (k / (12 * (k - m * w ^ 2))) * (k / (k - m * w ^ 2) + 7.32)) * ε ^ 2 := by
  obtain ⟨h0, hlt, hfree, hbond, huniq⟩ := wavenumbers_spec hk hlo hhi hkp
  have hkb : 0 < k - m * w ^ 2 := by linarith
  have habs : |ξ₁| = freeWavenumber k m w := by
    apply huniq _ (abs_pos.mpr h.ξ₁_ne)
    rw [sq_abs, cos_abs]
    exact h.disp
  have hrad := h.radiated_wave (ζ₁ := bondedWavenumber k m kp w) hkp.ne' (by linarith)
  have hres := lattice_resistance_explicit hk hlo hhi hkp h
  obtain ⟨hR1, hR2⟩ := soft_glue_resistance (m := m) (w := w) hk hlo hhi hkp hK r
  set Ck : ℝ := kp / k * (k / (12 * (k - m * w ^ 2))) * (k / (k - m * w ^ 2) + 7.32) with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  have hLR : latticeResistance k m kp w r
      = kp / 2 * r ^ 2 * (bondedWavenumber k m kp w / ξ₁) ^ 2 := by
    unfold latticeResistance
    rw [← habs, div_pow, div_pow, sq_abs]
  -- radiated energy ≤ Ck × resistance
  have hΓ0 : 0 ≤ kp / 2 * r ^ 2 := by positivity
  have hrad_le : k * A ^ 2 / 2 * (2 * (1 - cos ξ₁) - ξ₁ * sin ξ₁)
      ≤ (k - m * w ^ 2) / 2 * ε ^ 2 * Ck := by
    rw [hrad, hres]
    have e : kp / 2 * r ^ 2 * ((bondedWavenumber k m kp w / ξ₁) ^ 2 - 1)
        = latticeResistance k m kp w r - kp / 2 * r ^ 2 := by rw [hLR]; ring
    rw [e]
    have h1 : latticeResistance k m kp w r - kp / 2 * r ^ 2 ≤ kp / 2 * r ^ 2 * Ck := by
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hR1 hCk0)
  -- lower bound of the coefficient (even in ξ₁)
  have hcoef : ξ₁ ^ 2 * (k - m * w ^ 2) / (4 * k) ≤ 2 * (1 - cos ξ₁) - ξ₁ * sin ξ₁ := by
    have hd' : m * w ^ 2 * |ξ₁| ^ 2 = 2 * k * (1 - cos |ξ₁|) := by
      rw [sq_abs, cos_abs]; exact h.disp
    have := radiation_coeff_ge hk hlo (abs_pos.mpr h.ξ₁_ne) hd'
    rw [sq_abs, cos_abs] at this
    have e : |ξ₁| * sin |ξ₁| = ξ₁ * sin ξ₁ := by
      rcases abs_choice ξ₁ with h1 | h1
      · rw [h1]
      · rw [h1, sin_neg]; ring
    rw [e] at this
    exact this
  have hA : 0 ≤ k * A ^ 2 / 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left hcoef hA
  have h3 : k * A ^ 2 / 2 * (ξ₁ ^ 2 * (k - m * w ^ 2) / (4 * k))
      = (k - m * w ^ 2) / 8 * (A * ξ₁) ^ 2 := by
    field_simp; ring
  rw [h3] at h2
  have h4 : (k - m * w ^ 2) / 8 * (A * ξ₁) ^ 2 ≤ (k - m * w ^ 2) / 8 * (4 * Ck * ε ^ 2) := by
    have := h2.trans hrad_le
    linarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- **The wake of a steady crack of the harmonic chain is nearly flat.**  Far enough behind
the tip, every bond stretch and the velocity are within `|A ξ₁| + e` of the mean strain,
for every `e > 0`; and the displacement stays within `|c₀| + |A| + C` of `ε η`. -/
theorem LatticeCrackSolution.nearflat {kp r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {e : ℝ} (he : 0 < e) :
    ∃ N : ℝ, (∀ x, x ≤ N → |U (x + 1) - U x - ε| ≤ |A * ξ₁| + e) ∧
      (∀ x, x ≤ N → |U1 x - ε| ≤ |A * ξ₁| + e) ∧
      (∀ x, x ≤ N → |U x - ε * x| ≤ |c₀| + |A| + C) := by
  have hδ := h.δ_pos
  have hC : 0 ≤ C := by
    have := (h.ahead 0 le_rfl).1
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  have hlim : Tendsto (fun x : ℝ => 2 * C * Real.exp (δ * (x + 1))) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => δ * (x + 1)) atBot atBot :=
      (tendsto_atBot_add_const_right atBot 1 tendsto_id).const_mul_atBot hδ
    have := (Real.tendsto_exp_atBot.comp h1).const_mul (2 * C)
    rw [mul_zero] at this
    exact this
  obtain ⟨N₀, hN₀⟩ := eventually_atBot.mp ((tendsto_order.1 hlim).2 e he)
  refine ⟨min N₀ (-1), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hx0 : x ≤ N₀ := hx.trans (min_le_left _ _)
    have hx1 : x + 1 ≤ 0 := by linarith [hx.trans (min_le_right _ _)]
    have b1 := (h.behind (x + 1) hx1).1
    have b0 := (h.behind x (by linarith)).1
    have hmono : Real.exp (δ * x) ≤ Real.exp (δ * (x + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hw : wakeU ε c₀ A ξ₁ φ (x + 1) - wakeU ε c₀ A ξ₁ φ x - ε
        = A * (Real.cos (ξ₁ * (x + 1) + φ) - Real.cos (ξ₁ * x + φ)) := by
      unfold wakeU; ring
    have hcosd : |A * (Real.cos (ξ₁ * (x + 1) + φ) - Real.cos (ξ₁ * x + φ))| ≤ |A * ξ₁| := by
      rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg A)
      have := Real.abs_cos_sub_cos_le (ξ₁ * (x + 1) + φ) (ξ₁ * x + φ)
      rwa [show ξ₁ * (x + 1) + φ - (ξ₁ * x + φ) = ξ₁ by ring] at this
    have e1 : U (x + 1) - U x - ε
        = (U (x + 1) - wakeU ε c₀ A ξ₁ φ (x + 1)) - (U x - wakeU ε c₀ A ξ₁ φ x)
          + (wakeU ε c₀ A ξ₁ φ (x + 1) - wakeU ε c₀ A ξ₁ φ x - ε) := by ring
    rw [e1, hw]
    have t := abs_add_le ((U (x + 1) - wakeU ε c₀ A ξ₁ φ (x + 1)) - (U x - wakeU ε c₀ A ξ₁ φ x))
      (A * (Real.cos (ξ₁ * (x + 1) + φ) - Real.cos (ξ₁ * x + φ)))
    have t2 := abs_sub (U (x + 1) - wakeU ε c₀ A ξ₁ φ (x + 1)) (U x - wakeU ε c₀ A ξ₁ φ x)
    have hsmall := hN₀ x hx0
    have : C * Real.exp (δ * x) ≤ C * Real.exp (δ * (x + 1)) :=
      mul_le_mul_of_nonneg_left hmono hC
    linarith
  · have hx0 : x ≤ N₀ := hx.trans (min_le_left _ _)
    have hx1 : x ≤ 0 := by linarith [hx.trans (min_le_right _ _)]
    have b0 := (h.behind x hx1).2
    have hmono : Real.exp (δ * x) ≤ Real.exp (δ * (x + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hw : wakeU1 ε A ξ₁ φ x - ε = -(A * ξ₁ * Real.sin (ξ₁ * x + φ)) := by
      unfold wakeU1; ring
    have hsinb : |-(A * ξ₁ * Real.sin (ξ₁ * x + φ))| ≤ |A * ξ₁| := by
      rw [abs_neg, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have e1 : U1 x - ε = (U1 x - wakeU1 ε A ξ₁ φ x) + (wakeU1 ε A ξ₁ φ x - ε) := by ring
    rw [e1, hw]
    have t := abs_add_le (U1 x - wakeU1 ε A ξ₁ φ x) (-(A * ξ₁ * Real.sin (ξ₁ * x + φ)))
    have hsmall := hN₀ x hx0
    have : C * Real.exp (δ * x) ≤ C * Real.exp (δ * (x + 1)) :=
      mul_le_mul_of_nonneg_left hmono hC
    have hexp0 : 0 ≤ C * Real.exp (δ * (x + 1)) := mul_nonneg hC (Real.exp_pos _).le
    linarith
  · have hx1 : x ≤ 0 := by linarith [hx.trans (min_le_right _ _)]
    have b0 := (h.behind x hx1).1
    have hexp : Real.exp (δ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have e1 : U x - ε * x = (U x - wakeU ε c₀ A ξ₁ φ x) + (c₀ + A * Real.cos (ξ₁ * x + φ)) := by
      unfold wakeU; ring
    rw [e1]
    have t := abs_add_le (U x - wakeU ε c₀ A ξ₁ φ x) (c₀ + A * Real.cos (ξ₁ * x + φ))
    have t2 := abs_add_le c₀ (A * Real.cos (ξ₁ * x + φ))
    have t3 : |A * Real.cos (ξ₁ * x + φ)| ≤ |A| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have : C * Real.exp (δ * x) ≤ C := by
      have := mul_le_mul_of_nonneg_left hexp hC
      linarith
    linarith

/-- **Soft glue: the wake is flat up to a ripple of order `√(k_p/k)`.**  For every steady
crack of the harmonic chain with `k_p ≤ k/400`, far enough behind the tip every bond
stretch and the velocity are within `2 √(C_k) |ε| + e` of the wake strain `ε`, where
`C_k = (k_p/k) · k/(12 (k - m w²)) · (k/(k - m w²) + 7.32)`. -/
theorem soft_glue_wake_nearflat (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 400 * kp ≤ k)
    {r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {e : ℝ} (he : 0 < e) :
    ∃ N : ℝ, ∀ x, x ≤ N →
      |U (x + 1) - U x - ε| ≤ 2 * Real.sqrt (kp / k * (k / (12 * (k - m * w ^ 2)))
          * (k / (k - m * w ^ 2) + 7.32)) * |ε| + e ∧
      |U1 x - ε| ≤ 2 * Real.sqrt (kp / k * (k / (12 * (k - m * w ^ 2)))
          * (k / (k - m * w ^ 2) + 7.32)) * |ε| + e := by
  have hkb : 0 < k - m * w ^ 2 := by linarith
  set Ck : ℝ := kp / k * (k / (12 * (k - m * w ^ 2))) * (k / (k - m * w ^ 2) + 7.32) with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  have hrip := soft_glue_wake_ripple hk hlo hhi hkp hK h
  have hb : |A * ξ₁| ≤ 2 * Real.sqrt Ck * |ε| := by
    have h1 : (A * ξ₁) ^ 2 ≤ (2 * Real.sqrt Ck * |ε|) ^ 2 := by
      have e1 : (2 * Real.sqrt Ck * |ε|) ^ 2 = 4 * Ck * ε ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hCk0, sq_abs]; ring
      rw [e1]; exact hrip
    exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (by positivity))
  obtain ⟨N, h1, h2, -⟩ := h.nearflat he
  exact ⟨N, fun x hx => ⟨by linarith [h1 x hx], by linarith [h2 x hx]⟩⟩

end

end LatticeFracture

/-
Explicit real-axis bounds on the remainder of the velocity transform (`RemF`), from
real-axis data on the Wiener–Hopf factor: a bound and a Hölder bound on `log` of the plus
factor, and lower and Lipschitz bounds on the reduced free-chain symbol.
-/
import LatticeFracture.WienerHopf.VelocitySplit
import LatticeFracture.WienerHopf.SoftHolder

open Complex MeasureTheory Set Filter Topology

namespace LatticeFracture

/-- Real-axis data of the factorised kernel. `L` is `log` of the plus factor (without its
Möbius part), `P = -H4 > 0` the reduced free-chain symbol. -/
structure RealAxisData (k b kp ξ₁ β Hc Pm P1 : ℝ) (Lp : ℂ → ℂ) (L : ℝ → ℂ) (P : ℝ → ℝ) :
    Prop where
  hk : 0 < k
  hkp : 0 < kp
  hβ : 0 < β
  hξ : 0 < ξ₁
  hξ4 : ξ₁ ≤ 4
  hHc : 0 ≤ Hc
  hPm : 0 < Pm
  hP1 : 0 ≤ P1
  Up_eq : ∀ x : ℝ, Up Lp x = I * β * cexp (L 0 - L x) / ((x : ℂ) + β * I)
  H4_eq : ∀ x : ℝ, H4 k b ξ₁ (x : ℂ) = ((-P x : ℝ) : ℂ)
  L_le : ∀ x, ‖L x‖ ≤ 1 / 4
  hol : ∀ x y, ‖L x - L y‖ ≤ Hc * Real.sqrt |x - y|
  P_low : ∀ x, |x| ≤ 9 / 2 → Pm ≤ P x
  P_lip : ∀ x y, |x| ≤ 9 / 2 → |y| ≤ 9 / 2 → |P x - P y| ≤ P1 * |x ^ 2 - y ^ 2|
  far : ∀ x : ℝ, 9 / 2 ≤ |x| → 0.05 * k * x ^ 2 ≤ ‖hC k b (x : ℂ)‖

theorem norm_add_mul_I_sq (x β : ℝ) : ‖(x : ℂ) + β * I‖ ^ 2 = x ^ 2 + β ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

theorem abs_le_norm_add_mul_I (x β : ℝ) : |x| ≤ ‖(x : ℂ) + β * I‖ := by
  have := Complex.abs_re_le_norm ((x : ℂ) + β * I)
  simpa using this

theorem le_norm_add_mul_I (x : ℝ) {β : ℝ} (hβ : 0 ≤ β) : β ≤ ‖(x : ℂ) + β * I‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + β * I)
  simp at this
  exact (le_abs_self β).trans this

/-- `β / |x + iβ| ≤ √β / √|x|`. -/
theorem beta_div_norm_le {x β : ℝ} (hβ : 0 < β) (hx : x ≠ 0) :
    β / ‖(x : ℂ) + β * I‖ ≤ Real.sqrt β / Real.sqrt |x| := by
  have hx0 : 0 < |x| := abs_pos.mpr hx
  have hn : 0 < ‖(x : ℂ) + β * I‖ := lt_of_lt_of_le hβ (le_norm_add_mul_I x hβ.le)
  have hsx : 0 < Real.sqrt |x| := Real.sqrt_pos.mpr hx0
  have hsb : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  rw [div_le_div_iff₀ hn hsx]
  have h1 : (β * Real.sqrt |x|) ^ 2 ≤ (Real.sqrt β * ‖(x : ℂ) + β * I‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hx0.le, Real.sq_sqrt hβ.le, norm_add_mul_I_sq,
      ← sq_abs x]
    nlinarith [sq_nonneg (|x| - β), mul_pos hβ hx0, mul_pos hβ hβ]
  exact le_of_sq_le_sq h1 (by positivity) |> fun h => by
    simpa [abs_of_pos (mul_pos hβ hsx), abs_of_pos (mul_pos hsb hn)] using h

theorem Tg_real_norm {γ : ℝ} (hγ : 0 < γ) {p x : ℝ} (hxp : x ≠ p) :
    ‖Tg γ (p : ℂ) (x : ℂ)‖ = γ / (|x - p| * ‖((x - p : ℝ) : ℂ) + γ * I‖) := by
  have e : (x : ℂ) - p + I * γ = ((x - p : ℝ) : ℂ) + γ * I := by push_cast; ring
  have h1 : (x : ℂ) - p ≠ 0 := sub_ne_zero.mpr fun h => hxp (ofReal_injective h)
  have h2 : (x : ℂ) - p + I * γ ≠ 0 := by
    rw [e]
    intro h
    have := le_norm_add_mul_I (x - p) hγ.le
    rw [h, norm_zero] at this
    exact absurd hγ (not_lt.mpr this)
  rw [Tg_eq h1 h2, e, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hγ.le, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem Tg_real_le_sq {γ : ℝ} (hγ : 0 < γ) {p x : ℝ} (hxp : x ≠ p) :
    ‖Tg γ (p : ℂ) (x : ℂ)‖ ≤ γ / (x - p) ^ 2 := by
  have h0 : 0 < |x - p| := abs_pos.mpr (sub_ne_zero.mpr hxp)
  rw [Tg_real_norm hγ hxp, ← sq_abs (x - p), sq]
  exact div_le_div_of_nonneg_left hγ.le (mul_pos h0 h0)
    (mul_le_mul_of_nonneg_left (abs_le_norm_add_mul_I _ _) h0.le)

theorem Tg_one_le {p x : ℝ} (hxp : 1 / 2 ≤ |x - p|) :
    ‖Tg 1 (p : ℂ) (x : ℂ)‖ ≤ 2.24 * (1 + (x - p) ^ 2)⁻¹ := by
  have h0 : 0 < |x - p| := by linarith
  have hne : x ≠ p := fun h => by rw [h, sub_self, abs_zero] at h0; exact lt_irrefl _ h0
  rw [Tg_real_norm one_pos hne]
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ‖((x - p : ℝ) : ℂ) + (1 : ℝ) * I‖ := ⟨_, rfl⟩
  have hn2 : n ^ 2 = (x - p) ^ 2 + 1 := by rw [hn, norm_add_mul_I_sq]; ring
  have hn0 : 0 ≤ n := by rw [hn]; exact norm_nonneg _
  rw [← hn]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = |x - p| := ⟨_, rfl⟩
  have ht2 : (x - p) ^ 2 = t ^ 2 := by rw [ht, sq_abs]
  rw [← ht] at hxp h0 ⊢
  rw [ht2] at hn2 ⊢
  have hn1 : 0 < n := by nlinarith
  have hnt : n ≤ 2.24 * t := by
    by_contra hc
    have hc' : 2.24 * t < n := not_le.mp hc
    have : (2.24 * t) ^ 2 < n ^ 2 := by nlinarith
    nlinarith
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hnt hn0]

section data

variable {k b kp ξ₁ β Hc Pm P1 : ℝ} {Lp : ℂ → ℂ} {L : ℝ → ℂ} {P : ℝ → ℝ}
  (D : RealAxisData k b kp ξ₁ β Hc Pm P1 Lp L P)
include D

theorem RealAxisData.add_ne (x : ℝ) : (x : ℂ) + β * I ≠ 0 := by
  intro h
  have := le_norm_add_mul_I x D.hβ.le
  rw [h, norm_zero] at this
  exact absurd D.hβ (not_lt.mpr this)

/-- The numerator on the real axis. -/
theorem RealAxisData.Qf_eq (x : ℝ) :
    Qf k b kp ξ₁ Lp (x : ℂ) = kp * β * cexp (L 0 - L x) / (((x : ℂ) + β * I) * (P x : ℂ)) := by
  unfold Qf
  rw [D.Up_eq, D.H4_eq]
  push_cast
  simp only [div_eq_mul_inv, mul_inv, inv_neg]
  linear_combination (-((kp : ℂ) * β * cexp (L 0 - L x) * ((x : ℂ) + β * I)⁻¹ * (P x : ℂ)⁻¹)) * I_sq

theorem RealAxisData.exp_le (x y : ℝ) : ‖cexp (L x - L y)‖ ≤ Real.exp (1 / 2) := by
  have h : ‖L x - L y‖ ≤ 1 / 2 := (norm_sub_le _ _).trans (by linarith [D.L_le x, D.L_le y])
  exact (norm_cexp_bounds h).1

theorem RealAxisData.exp_sub_one_le (x y : ℝ) :
    ‖cexp (L x - L y) - 1‖ ≤ 2 * (Hc * Real.sqrt |x - y|) := by
  have h : ‖L x - L y‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith [D.L_le x, D.L_le y])
  exact (Complex.norm_exp_sub_one_le h).trans (by linarith [D.hol x y])

theorem RealAxisData.P_pos {x : ℝ} (hx : |x| ≤ 9 / 2) : 0 < P x := D.hPm.trans_le (D.P_low x hx)

theorem RealAxisData.Qf_norm_le {x : ℝ} (hx : |x| ≤ 9 / 2) :
    ‖Qf k b kp ξ₁ Lp (x : ℂ)‖ ≤ kp * β * Real.exp (1 / 2) / (‖(x : ℂ) + β * I‖ * Pm) := by
  have hP := D.P_pos hx
  have hn : 0 < ‖(x : ℂ) + β * I‖ := norm_pos_iff.mpr (D.add_ne x)
  rw [D.Qf_eq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg D.hkp.le, Real.norm_of_nonneg D.hβ.le,
    Real.norm_of_nonneg hP.le]
  have := D.hkp; have := D.hβ; have := D.hPm
  refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (D.exp_le 0 x) (by positivity))
    (by positivity) (mul_le_mul_of_nonneg_left (D.P_low x hx) hn.le)

theorem RealAxisData.Qf_zero_norm : ‖Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)‖ = kp / P 0 := by
  have hP := D.P_pos (x := 0) (by norm_num)
  rw [D.Qf_eq, sub_self, Complex.exp_zero, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg D.hkp.le,
    Real.norm_of_nonneg D.hβ.le, Real.norm_of_nonneg hP.le]
  have : ‖((0 : ℝ) : ℂ) + β * I‖ = β := by
    rw [Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg D.hβ.le]
  rw [this, norm_one, mul_one]
  have := D.hβ
  field_simp

/-- Bound of the remainder term of the pole at `0`, in the central zone. -/
theorem RealAxisData.D0_le {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 9 / 2) :
    ‖DpF k b kp ξ₁ Lp β 0 (x : ℂ)‖
      ≤ kp * (2 * Hc / (Pm * Real.sqrt |x|)) + kp * β * P1 / (Pm * P 0) := by
  have hkp := D.hkp; have hβ := D.hβ; have hPm := D.hPm; have hHc := D.hHc; have hP1 := D.hP1
  have hP0 := D.P_pos (x := 0) (by norm_num)
  have hPx := D.P_pos hx
  have hPxm := D.P_low x hx
  have hax : 0 < |x| := abs_pos.mpr hx0
  have hxc : (x : ℂ) ≠ ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]; exact ofReal_ne_zero.mpr hx0
  have hz := D.add_ne x
  have hz' : (x : ℂ) + I * β ≠ 0 := by rw [mul_comm]; exact hz
  have hbI : (β : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hβ.ne') I_ne_zero
  have hP0c : (P 0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP0.ne'
  have hPxc : (P x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hPx.ne'
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = cexp (L 0 - L x) := ⟨_, rfl⟩
  have key : Qf k b kp ξ₁ Lp (x : ℂ) - Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ) * chiF β 0 (x : ℂ)
      = (kp : ℂ) * β / ((x : ℂ) + β * I) * (E / (P x : ℂ) - 1 / (P 0 : ℂ)) := by
    rw [D.Qf_eq, D.Qf_eq, sub_self, Complex.exp_zero, ← hE]
    unfold chiF
    simp only [Complex.ofReal_zero, zero_add, sub_zero]
    field_simp
  rw [DpF_of_ne hβ.ne' 0 hxc, key, norm_div, Complex.ofReal_zero, sub_zero, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hkp.le, Real.norm_of_nonneg hβ.le]
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ‖(x : ℂ) + β * I‖ := ⟨_, rfl⟩
  rw [← hn]
  have hn0 : 0 < n := by rw [hn]; exact norm_pos_iff.mpr hz
  have hβn : β ≤ n := by rw [hn]; exact le_norm_add_mul_I x hβ.le
  have hxn : |x| ≤ n := by rw [hn]; exact abs_le_norm_add_mul_I x β
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt |x| := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hax
  have hs2 : s ^ 2 = |x| := by rw [hs]; exact Real.sq_sqrt hax.le
  have hx2 : x ^ 2 = s ^ 4 := by rw [← sq_abs, ← hs2]; ring
  rw [← hs]
  have t1 : ‖(E - 1) / (P x : ℂ)‖ ≤ 2 * Hc * s / Pm := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hPx.le]
    have h1 := D.exp_sub_one_le 0 x
    rw [← hE, zero_sub, abs_neg, ← hs] at h1
    exact div_le_div₀ (by positivity) (by linarith) hPm hPxm
  have t2 : ‖(1 : ℂ) / (P x : ℂ) - 1 / (P 0 : ℂ)‖ ≤ P1 * s ^ 4 / (Pm * P 0) := by
    have e : (1 : ℂ) / (P x : ℂ) - 1 / (P 0 : ℂ) = (((P 0 - P x) / (P x * P 0) : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hPx hP0)]
    have h1 := D.P_lip 0 x (by norm_num) hx
    rw [show (0 : ℝ) ^ 2 - x ^ 2 = -(x ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg x),
      hx2] at h1
    exact div_le_div₀ (by positivity) h1 (by positivity)
      (mul_le_mul_of_nonneg_right hPxm hP0.le)
  have t3 : ‖E / (P x : ℂ) - 1 / (P 0 : ℂ)‖ ≤ 2 * Hc * s / Pm + P1 * s ^ 4 / (Pm * P 0) := by
    have e : E / (P x : ℂ) - 1 / (P 0 : ℂ)
        = (E - 1) / (P x : ℂ) + (1 / (P x : ℂ) - 1 / (P 0 : ℂ)) := by ring
    rw [e]; exact (norm_add_le _ _).trans (add_le_add t1 t2)
  rw [← hs2]
  have hA : 0 ≤ kp * (2 * Hc / (Pm * s)) := by positivity
  have hB : 0 ≤ kp * β * P1 / (Pm * P 0) := by positivity
  calc kp * β / n * ‖E / (P x : ℂ) - 1 / (P 0 : ℂ)‖ / s ^ 2
      ≤ kp * β / n * (2 * Hc * s / Pm + P1 * s ^ 4 / (Pm * P 0)) / s ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t3 (by positivity)) (by positivity)
    _ = β / n * (kp * (2 * Hc / (Pm * s))) + s ^ 2 / n * (kp * β * P1 / (Pm * P 0)) := by
        field_simp
    _ ≤ 1 * (kp * (2 * Hc / (Pm * s))) + 1 * (kp * β * P1 / (Pm * P 0)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ hA) (mul_le_mul_of_nonneg_right ?_ hB)
        · rw [div_le_one hn0]; exact hβn
        · rw [div_le_one hn0, hs2]; exact hxn
    _ = kp * (2 * Hc / (Pm * s)) + kp * β * P1 / (Pm * P 0) := by ring

/-- Bound of the remainder term of a wave pole `p = ±ξ₁`, in the central zone. -/
theorem RealAxisData.Dp_le {p x : ℝ} (hp : |p| = ξ₁) (hxp : x ≠ p) (hx0 : x ≠ 0)
    (hx : |x| ≤ 9 / 2) :
    ‖DpF k b kp ξ₁ Lp 1 p (x : ℂ)‖
      ≤ kp * Real.exp (1 / 2) * (2 * Hc / (Pm * Real.sqrt |x - p|))
        + kp * Real.exp (1 / 2) * (Real.sqrt β / Real.sqrt |x|) / (Pm * ξ₁)
        + kp * β * Real.exp (1 / 2) * (8.5 * P1 / (Pm ^ 2 * ξ₁))
        + kp * β * Real.exp (1 / 2) / (ξ₁ * Pm) := by
  have hkp := D.hkp; have hβ := D.hβ; have hPm := D.hPm; have hHc := D.hHc; have hP1 := D.hP1
  have hξ := D.hξ
  have hpp : |p| ≤ 9 / 2 := by rw [hp]; linarith [D.hξ4]
  have hPx := D.P_pos hx
  have hPp := D.P_pos hpp
  have hPxm := D.P_low x hx
  have hPpm := D.P_low p hpp
  have hd0 : 0 < |x - p| := abs_pos.mpr (sub_ne_zero.mpr hxp)
  have hxc : (x : ℂ) ≠ (p : ℂ) := fun h => hxp (ofReal_injective h)
  have hxpc : (x : ℂ) - p ≠ 0 := sub_ne_zero.mpr hxc
  have hxpI : (x : ℂ) - p + I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hzx := D.add_ne x
  have hzp := D.add_ne p
  have hPxc : (P x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hPx.ne'
  have hPpc : (P p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hPp.ne'
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (1 / 2) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  rw [← he]
  obtain ⟨Ex, hEx⟩ : ∃ E : ℂ, E = cexp (L 0 - L x) := ⟨_, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ E : ℂ, E = cexp (L 0 - L p) := ⟨_, rfl⟩
  obtain ⟨gx, hgx⟩ : ∃ g : ℂ, g = 1 / (((x : ℂ) + β * I) * (P x : ℂ)) := ⟨_, rfl⟩
  obtain ⟨gp, hgp⟩ : ∃ g : ℂ, g = 1 / (((p : ℂ) + β * I) * (P p : ℂ)) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ‖(x : ℂ) + β * I‖ := ⟨_, rfl⟩
  obtain ⟨np, hnp⟩ : ∃ n : ℝ, n = ‖(p : ℂ) + β * I‖ := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; exact norm_pos_iff.mpr hzx
  have hnp0 : 0 < np := by rw [hnp]; exact norm_pos_iff.mpr hzp
  have hβn : β ≤ n := by rw [hn]; exact le_norm_add_mul_I x hβ.le
  have hρ : β / n ≤ Real.sqrt β / Real.sqrt |x| := by rw [hn]; exact beta_div_norm_le hβ hx0
  have hξnp : ξ₁ ≤ np := by rw [hnp, ← hp]; exact abs_le_norm_add_mul_I p β
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = |x - p| := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt d := ⟨_, rfl⟩
  rw [← hd] at hd0 ⊢
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hd0
  have hs2 : s ^ 2 = d := by rw [hs]; exact Real.sq_sqrt hd0.le
  rw [← hs]
  -- the four norms
  have N4 : ‖Ep‖ ≤ e := by rw [hEp, he]; exact D.exp_le 0 p
  have N1 : ‖Ex - Ep‖ ≤ e * (2 * (Hc * s)) := by
    have e1 : Ex - Ep = Ep * (cexp (L p - L x) - 1) := by
      rw [hEx, hEp, mul_sub, ← Complex.exp_add, mul_one]; congr 2; ring
    rw [e1, norm_mul]
    have h1 := D.exp_sub_one_le p x
    rw [abs_sub_comm, ← hd, ← hs] at h1
    exact mul_le_mul N4 h1 (norm_nonneg _) he0.le
  have N2 : ‖gx‖ ≤ 1 / (n * Pm) := by
    rw [hgx, norm_div, norm_one, norm_mul, ← hn, Complex.norm_real, Real.norm_of_nonneg hPx.le]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left hPxm hn0.le)
  have N3 : ‖gx - gp‖ ≤ d / (n * Pm * ξ₁) + P1 * d * 8.5 / (Pm ^ 2 * ξ₁) := by
    have e1 : gx - gp = (((p - x : ℝ) : ℂ) * (P p : ℂ) + ((x : ℂ) + β * I) * ((P p - P x : ℝ) : ℂ))
        / (((x : ℂ) + β * I) * (P x : ℂ) * (((p : ℂ) + β * I) * (P p : ℂ))) := by
      rw [hgx, hgp]; push_cast; field_simp; ring
    rw [e1, norm_div, norm_mul, norm_mul, norm_mul, ← hn, ← hnp, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hPx.le, Real.norm_of_nonneg hPp.le]
    have h1 : ‖((p - x : ℝ) : ℂ) * (P p : ℂ) + ((x : ℂ) + β * I) * ((P p - P x : ℝ) : ℂ)‖
        ≤ d * P p + n * (P1 * (d * 8.5)) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
          ← hd, Real.norm_of_nonneg hPp.le]
      · rw [norm_mul, ← hn, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ hn0.le
        refine (D.P_lip p x hpp hx).trans (mul_le_mul_of_nonneg_left ?_ hP1)
        have e2 : p ^ 2 - x ^ 2 = -((x - p) * (x + p)) := by ring
        rw [e2, abs_neg, abs_mul, ← hd]
        refine mul_le_mul_of_nonneg_left ?_ hd0.le
        have := abs_add_le x p
        have h4 := D.hξ4
        rw [hp] at this
        linarith
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
    have e3 : (d * P p + n * (P1 * (d * 8.5))) / (n * P x * (np * P p))
        = d / (n * P x * np) + P1 * d * 8.5 / (P x * np * P p) := by
      field_simp
    rw [e3]
    refine add_le_add ?_ ?_
    · exact div_le_div_of_nonneg_left hd0.le (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hPxm hn0.le) hξnp hξ.le (by positivity))
    · refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [show Pm ^ 2 * ξ₁ = Pm * ξ₁ * Pm by ring]
      exact mul_le_mul (mul_le_mul hPxm hξnp hξ.le hPx.le) hPpm hPm.le (by positivity)
  have hQp : ‖Qf k b kp ξ₁ Lp (p : ℂ)‖ ≤ kp * β * e / (ξ₁ * Pm) := by
    refine (D.Qf_norm_le hpp).trans ?_
    rw [← he, ← hnp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hξnp hPm.le)
  have hdiff : Qf k b kp ξ₁ Lp (x : ℂ) - Qf k b kp ξ₁ Lp (p : ℂ)
      = (kp : ℂ) * β * ((Ex - Ep) * gx + Ep * (gx - gp)) := by
    rw [D.Qf_eq, D.Qf_eq, ← hEx, ← hEp, hgx, hgp]; ring
  have hsplit : (Qf k b kp ξ₁ Lp (x : ℂ) - Qf k b kp ξ₁ Lp (p : ℂ) * chiF 1 p (x : ℂ))
      / ((x : ℂ) - p)
      = (Qf k b kp ξ₁ Lp (x : ℂ) - Qf k b kp ξ₁ Lp (p : ℂ)) / ((x : ℂ) - p)
        + Qf k b kp ξ₁ Lp (p : ℂ) / ((x : ℂ) - p + I) := by
    unfold chiF
    simp only [Complex.ofReal_one, mul_one]
    field_simp
    ring
  rw [DpF_of_ne one_ne_zero p hxc, hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hkp.le, Real.norm_of_nonneg hβ.le]
    have hxpn : ‖(x : ℂ) - p‖ = d := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hd]
    rw [hxpn]
    have h5 : ‖(Ex - Ep) * gx + Ep * (gx - gp)‖
        ≤ e * (2 * (Hc * s)) * (1 / (n * Pm))
          + e * (d / (n * Pm * ξ₁) + P1 * d * 8.5 / (Pm ^ 2 * ξ₁)) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul N1 N2 (norm_nonneg _) (by positivity)
      · rw [norm_mul]; exact mul_le_mul N4 N3 (norm_nonneg _) he0.le
    have hA1 : 0 ≤ kp * e * (2 * Hc / (Pm * s)) := by positivity
    have hA2 : 0 ≤ kp * e / (Pm * ξ₁) := by positivity
    calc kp * β * ‖(Ex - Ep) * gx + Ep * (gx - gp)‖ / d
        ≤ kp * β * (e * (2 * (Hc * s)) * (1 / (n * Pm))
          + e * (d / (n * Pm * ξ₁) + P1 * d * 8.5 / (Pm ^ 2 * ξ₁))) / d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) hd0.le
      _ = β / n * (kp * e * (2 * Hc / (Pm * s))) + β / n * (kp * e / (Pm * ξ₁))
          + kp * β * e * (8.5 * P1 / (Pm ^ 2 * ξ₁)) := by
          rw [← hs2]; field_simp; ring
      _ ≤ 1 * (kp * e * (2 * Hc / (Pm * s)))
          + Real.sqrt β / Real.sqrt |x| * (kp * e / (Pm * ξ₁))
          + kp * β * e * (8.5 * P1 / (Pm ^ 2 * ξ₁)) := by
          refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ hA1)
            (mul_le_mul_of_nonneg_right hρ hA2)) le_rfl
          rw [div_le_one hn0]; exact hβn
      _ = kp * e * (2 * Hc / (Pm * s)) + kp * e * (Real.sqrt β / Real.sqrt |x|) / (Pm * ξ₁)
          + kp * β * e * (8.5 * P1 / (Pm ^ 2 * ξ₁)) := by ring
  · rw [norm_div]
    have h1 : 1 ≤ ‖(x : ℂ) - p + I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) - p + I)
      simpa using this
    calc ‖Qf k b kp ξ₁ Lp (p : ℂ)‖ / ‖(x : ℂ) - p + I‖ ≤ ‖Qf k b kp ξ₁ Lp (p : ℂ)‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) one_pos h1
      _ ≤ kp * β * e / (ξ₁ * Pm) := by rw [div_one]; exact hQp

/-- Bound of the remainder in the far zone. -/
theorem RealAxisData.far_le {ζ₁ σ B : ℝ} {Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
    {x : ℝ} (hx : 9 / 2 < |x|) :
    ‖RemF k b kp ξ₁ Lp β (x : ℂ)‖
      ≤ (kp * β * Real.exp (1 / 2) * 20 / k + ‖Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)‖ * β / ξ₁ ^ 2)
          / x ^ 2
        + 1.12 / ξ₁ ^ 2 * ‖Qf k b kp ξ₁ Lp (ξ₁ : ℂ)‖ * (1 + (x - ξ₁) ^ 2)⁻¹
        + 1.12 / ξ₁ ^ 2 * ‖Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ)‖ * (1 + (x - -ξ₁) ^ 2)⁻¹ := by
  have hkp := D.hkp; have hβ := D.hβ; have hk := D.hk; have hξ := D.hξ; have hξ4 := D.hξ4
  have hax : 0 < |x| := by linarith
  have hx0 : x ≠ 0 := abs_pos.mp hax
  have hx1 : x ≠ ξ₁ := fun h => by rw [h, abs_of_pos hξ] at hx; linarith
  have hx2 : x ≠ -ξ₁ := fun h => by rw [h, abs_neg, abs_of_pos hξ] at hx; linarith
  have hxsq : 0 < x ^ 2 := by positivity
  have n0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0
  have n1 : (x : ℂ) ≠ (ξ₁ : ℂ) := fun h => hx1 (ofReal_injective h)
  have n2 : (x : ℂ) ≠ -(ξ₁ : ℂ) := fun h => hx2 (ofReal_injective (by push_cast; exact h))
  have hsp := W.split_eq hβ (ξ := (x : ℂ))
    (by simp only [ofReal_im]; rw [neg_lt_zero]; exact lt_min W.hσ hβ)
    (by simp only [ofReal_im]; exact W.hσ) n0 n1 n2
  have hrem : RemF k b kp ξ₁ Lp β (x : ℂ)
      = -(I * x) * Phi k b kp Lp x - PoleF k b kp ξ₁ Lp β x := by rw [hsp]; ring
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (1 / 2) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  rw [← he]
  -- the transform term
  have hUp : ‖Up Lp (x : ℂ)‖ ≤ β * e / |x| := by
    rw [D.Up_eq, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hβ.le]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by rw [he]; exact D.exp_le 0 x) hβ.le) hax
      (abs_le_norm_add_mul_I x β)
  have hhC := D.far x hx.le
  have hC0 : 0 < ‖hC k b (x : ℂ)‖ := lt_of_lt_of_le (by positivity) hhC
  have t1 : ‖-(I * x) * Phi k b kp Lp x‖ ≤ kp * β * e * 20 / k / x ^ 2 := by
    unfold Phi
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_div, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hkp.le]
    calc |x| * (kp * ‖Up Lp (x : ℂ)‖ / ‖hC k b (x : ℂ)‖)
        ≤ |x| * (kp * (β * e / |x|) / (0.05 * k * x ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hax.le
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hUp hkp.le)
            (by positivity) hhC
      _ = kp * β * e * 20 / k / x ^ 2 := by field_simp; ring
  -- the pole terms
  have p0 : ‖Tg β ((0 : ℝ) : ℂ) (x : ℂ)‖ ≤ β / x ^ 2 := by
    have := Tg_real_le_sq hβ (p := 0) hx0
    rwa [sub_zero] at this
  have p1 : ‖Tg 1 (ξ₁ : ℂ) (x : ℂ)‖ ≤ 2.24 * (1 + (x - ξ₁) ^ 2)⁻¹ := by
    refine Tg_one_le ?_
    have := abs_sub_abs_le_abs_sub x ξ₁
    rw [abs_of_pos hξ] at this
    linarith
  have p2 : ‖Tg 1 ((-ξ₁ : ℝ) : ℂ) (x : ℂ)‖ ≤ 2.24 * (1 + (x - -ξ₁) ^ 2)⁻¹ := by
    refine Tg_one_le ?_
    have := abs_sub_abs_le_abs_sub x (-ξ₁)
    rw [abs_neg, abs_of_pos hξ] at this
    linarith
  have hξ2 : ‖(ξ₁ : ℂ) ^ 2‖ = ξ₁ ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hξ.le]
  have c0 : ‖-(1 / (ξ₁ : ℂ) ^ 2) * Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)‖
      = ‖Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)‖ / ξ₁ ^ 2 := by
    rw [norm_mul, norm_neg, norm_div, norm_one, hξ2]; ring
  have c1 : ∀ q : ℂ, ‖1 / (2 * (ξ₁ : ℂ) ^ 2) * q‖ = ‖q‖ / (2 * ξ₁ ^ 2) := fun q => by
    rw [norm_mul, norm_div, norm_one, norm_mul, hξ2]
    simp only [Complex.norm_ofNat]; ring
  have t2 : ‖PoleF k b kp ξ₁ Lp β x‖ ≤ ‖Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)‖ * β / ξ₁ ^ 2 / x ^ 2
      + 1.12 / ξ₁ ^ 2 * ‖Qf k b kp ξ₁ Lp (ξ₁ : ℂ)‖ * (1 + (x - ξ₁) ^ 2)⁻¹
      + 1.12 / ξ₁ ^ 2 * ‖Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ)‖ * (1 + (x - -ξ₁) ^ 2)⁻¹ := by
    unfold PoleF
    refine (norm_add_le _ _).trans ?_
    rw [add_assoc]
    refine add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_mul, c0]
      refine (mul_le_mul_of_nonneg_left p0 (by positivity)).trans (le_of_eq ?_)
      field_simp
    · rw [norm_mul, c1]
      refine (mul_le_mul_of_nonneg_left p1 (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    · rw [norm_mul, c1]
      refine (mul_le_mul_of_nonneg_left p2 (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
  rw [hrem]
  refine (norm_sub_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
  ring

end data

end LatticeFracture

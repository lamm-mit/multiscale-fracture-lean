/-
# The forced mixed problem: an explicit linear solver

For a forcing transform `F`, analytic on the strip `|Im ξ| < s` with `‖F ξ‖ ≤ Nf / ‖ξ + i‖`
(`FClass F s Nf`), the pair

`solP F = (F R)₊ / ((ξ + i) e^{L₊})`, `solN F = (F R)₋ (ξ - i) e^{L₋}`, `R = 1/(q (ξ - i) e^{L₋})`

solves `(g + κ m) P + q N = F` on the strip.  It is linear in `F` and bounded by
`solA · Nf`.  As a pair of the chain with stiffness `k` it has the forcing `F - κ m P`
(`MixWH.pair`).
-/
import LatticeFracture.WienerHopf.ViscMixed
import LatticeFracture.WienerHopf.ViscPairWake

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Forcing transforms: analytic on the strip, `O(1/ξ)`. -/
structure FClass (F : ℂ → ℂ) (s Nf : ℝ) : Prop where
  diff : ∀ ξ : ℂ, |ξ.im| < s → DifferentiableAt ℂ F ξ
  bdd : ∀ ξ : ℂ, |ξ.im| < s → ‖F ξ‖ ≤ Nf / ‖ξ + I‖

theorem FClass.nonneg {F : ℂ → ℂ} {s Nf : ℝ} (hs : 0 < s) (h : FClass F s Nf) : 0 ≤ Nf := by
  have := (norm_nonneg _).trans (h.bdd 0 (by simpa using hs))
  simpa using this

/-- The multiplier of the solver. -/
noncomputable def RM (k b c : ℝ) (Lm : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  1 / (qV k b c ξ * (ξ - I) * cexp (Lm ξ))

/-- Plus function of the solution (transform of the profile ahead of the tip). -/
noncomputable def solP (k b c : ℝ) (Lp Lm : ℂ → ℂ) (F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  splitP (fun ζ => F ζ * RM k b c Lm ζ) ξ / ((ξ + I) * cexp (Lp ξ))

/-- Minus function of the solution. -/
noncomputable def solN (k b c : ℝ) (Lm : ℂ → ℂ) (F : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  splitM (fun ζ => F ζ * RM k b c Lm ζ) ξ * ((ξ - I) * cexp (Lm ξ))

/-- The norm of the solver. -/
noncomputable def solA (s Bt q0 : ℝ) : ℝ := 2 * Real.exp Bt / q0 * (1 + 2 / s) * Real.exp Bt

theorem add_I_ne_zero' {ξ : ℂ} (h : -(1 / 2) ≤ ξ.im) : ξ + I ≠ 0 := by
  have := half_le_norm_add_I h
  exact norm_pos_iff.mp (by linarith)

theorem sub_I_ne_zero' {ξ : ℂ} (h : ξ.im ≤ 1 / 2) : ξ - I ≠ 0 := by
  intro h0
  have : ξ = I := sub_eq_zero.mp h0
  rw [this] at h
  norm_num at h

theorem norm_sub_I_le (ξ : ℂ) : ‖ξ - I‖ ≤ ‖ξ‖ + 1 := by
  have := norm_sub_le ξ I
  rwa [Complex.norm_I] at this

section

variable {k b kp c κ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ} (M : MixWH k b kp c κ s Bt q0 Lp Lm)
include M

theorem MixWH.qV_ne {ξ : ℂ} (h : |ξ.im| < s) : qV k b c ξ ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le M.hq0 (M.q_low ξ h))

theorem MixWH.RM_diff {ξ : ℂ} (h : |ξ.im| < s) : DifferentiableAt ℂ (RM k b c Lm) ξ := by
  have hsh := M.hsh
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hI : ξ - I ≠ 0 := sub_I_ne_zero' (by linarith)
  have hd : DifferentiableAt ℂ (fun ξ : ℂ => qV k b c ξ * (ξ - I) * cexp (Lm ξ)) ξ :=
    ((qV_differentiable k b c ξ).mul (by fun_prop)).mul (M.Lm_diff ξ h2).cexp
  have e : RM k b c Lm = fun ζ : ℂ => (qV k b c ζ * (ζ - I) * cexp (Lm ζ))⁻¹ := by
    funext ζ; unfold RM; rw [one_div]
  rw [e]
  exact hd.inv (mul_ne_zero (mul_ne_zero (M.qV_ne h) hI) (Complex.exp_ne_zero _))

theorem MixWH.stripBdd {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) :
    StripBdd (fun ζ => F ζ * RM k b c Lm ζ) s (2 * Nf * Real.exp Bt / q0) := by
  have hs := M.hs
  have hsh := M.hsh
  have hq0 := M.hq0
  have hNf := hF.nonneg hs
  refine ⟨fun ξ h => (hF.diff ξ h).mul (M.RM_diff h), fun ξ h => ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hx : 0 < 1 + ξ.re ^ 2 := by positivity
  have hpI : 0 < ‖ξ + I‖ := norm_pos_iff.mpr (add_I_ne_zero' (by linarith))
  have hmI : 0 < ‖ξ - I‖ := norm_pos_iff.mpr (sub_I_ne_zero' (by linarith))
  have hE : Real.exp (-Bt) ≤ ‖cexp (Lm ξ)‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg (M.Lm_bdd ξ h2))).trans (norm_cexp_ge _)
  have hE0 : 0 < Real.exp (-Bt) := Real.exp_pos _
  have hprod : (1 + ξ.re ^ 2) / 2 ≤ ‖ξ + I‖ * ‖ξ - I‖ := by
    have e : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by
      have : (ξ + I) * (ξ - I) = ξ ^ 2 - I ^ 2 := by ring
      rw [this, I_sq]; ring
    have := mix_norm_sq_add_one_ge (ξ := ξ) (by rw [abs_le]; constructor <;> linarith)
    rwa [e, norm_mul] at this
  have hden : q0 * ‖ξ - I‖ * Real.exp (-Bt) ≤ ‖qV k b c ξ * (ξ - I) * cexp (Lm ξ)‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (M.q_low ξ h) hmI.le) hE hE0.le (by positivity)
  have hden0 : 0 < q0 * ‖ξ - I‖ * Real.exp (-Bt) := by positivity
  have hEE : Real.exp Bt * Real.exp (-Bt) = 1 := by rw [← Real.exp_add]; simp
  beta_reduce
  unfold RM
  rw [norm_mul, norm_div, norm_one]
  calc ‖F ξ‖ * (1 / ‖qV k b c ξ * (ξ - I) * cexp (Lm ξ)‖)
      ≤ Nf / ‖ξ + I‖ * (1 / (q0 * ‖ξ - I‖ * Real.exp (-Bt))) :=
        mul_le_mul (hF.bdd ξ h) (one_div_le_one_div_of_le hden0 hden) (by positivity)
          (by positivity)
    _ = Nf * Real.exp Bt / q0 / (‖ξ + I‖ * ‖ξ - I‖) := by
        field_simp
        rw [mul_assoc, mul_comm (Real.exp (-Bt)), hEE]; ring
    _ ≤ Nf * Real.exp Bt / q0 / ((1 + ξ.re ^ 2) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
    _ = 2 * Nf * Real.exp Bt / q0 / (1 + ξ.re ^ 2) := by field_simp

theorem MixWH.solP_diff {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : -s < ξ.im) :
    DifferentiableAt ℂ (solP k b c Lp Lm F) ξ := by
  have hsh := M.hsh
  have hI : ξ + I ≠ 0 := add_I_ne_zero' (by linarith)
  have hd : DifferentiableAt ℂ (fun ξ : ℂ => (ξ + I) * cexp (Lp ξ)) ξ :=
    (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => ξ + I) ξ).mul (M.Lp_diff ξ h).cexp
  unfold solP
  exact ((M.stripBdd hF).splitP_diff M.hs h).div hd (mul_ne_zero hI (Complex.exp_ne_zero _))

theorem MixWH.solN_diff {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : ξ.im < s) :
    DifferentiableAt ℂ (solN k b c Lm F) ξ := by
  have hd : DifferentiableAt ℂ (fun ξ : ℂ => (ξ - I) * cexp (Lm ξ)) ξ :=
    (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => ξ - I) ξ).mul (M.Lm_diff ξ h).cexp
  unfold solN
  exact ((M.stripBdd hF).splitM_diff M.hs h).mul hd

theorem MixWH.solP_bdd {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : -s < ξ.im) :
    ‖solP k b c Lp Lm F ξ‖ ≤ solA s Bt q0 * Nf / ‖ξ + I‖ := by
  have hsh := M.hsh
  have hs := M.hs
  have hq0 := M.hq0
  have hNf := hF.nonneg hs
  have hpI : 0 < ‖ξ + I‖ := norm_pos_iff.mpr (add_I_ne_zero' (by linarith))
  have hE : Real.exp (-Bt) ≤ ‖cexp (Lp ξ)‖ :=
    (Real.exp_le_exp.mpr (neg_le_neg (M.Lp_bdd ξ h))).trans (norm_cexp_ge _)
  have hE0 : 0 < Real.exp (-Bt) := Real.exp_pos _
  have hEE : Real.exp Bt * Real.exp (-Bt) = 1 := by rw [← Real.exp_add]; simp
  have hsp := (M.stripBdd hF).splitP_bdd hs h
  have hK : 0 ≤ 2 * Nf * Real.exp Bt / q0 * (1 + 2 / s) := by positivity
  unfold solP solA
  rw [norm_div, norm_mul]
  calc ‖splitP (fun ζ => F ζ * RM k b c Lm ζ) ξ‖ / (‖ξ + I‖ * ‖cexp (Lp ξ)‖)
      ≤ 2 * Nf * Real.exp Bt / q0 * (1 + 2 / s) / (‖ξ + I‖ * Real.exp (-Bt)) :=
        div_le_div₀ hK hsp (by positivity) (mul_le_mul_of_nonneg_left hE hpI.le)
    _ = 2 * Real.exp Bt / q0 * (1 + 2 / s) * Real.exp Bt * Nf / ‖ξ + I‖ := by
        field_simp
        rw [mul_assoc _ (Real.exp Bt) (Real.exp (-Bt)), hEE]; ring

theorem MixWH.solN_bdd {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : ξ.im < s) :
    ‖solN k b c Lm F ξ‖ ≤ solA s Bt q0 * Nf * (‖ξ‖ + 1) := by
  have hs := M.hs
  have hq0 := M.hq0
  have hNf := hF.nonneg hs
  have hE : ‖cexp (Lm ξ)‖ ≤ Real.exp Bt :=
    (norm_cexp_le _).trans (Real.exp_le_exp.mpr (M.Lm_bdd ξ h))
  have hsp := (M.stripBdd hF).splitM_bdd hs h
  have hK : 0 ≤ 2 * Nf * Real.exp Bt / q0 * (1 + 2 / s) := by positivity
  unfold solN solA
  rw [norm_mul, norm_mul]
  calc ‖splitM (fun ζ => F ζ * RM k b c Lm ζ) ξ‖ * (‖ξ - I‖ * ‖cexp (Lm ξ)‖)
      ≤ 2 * Nf * Real.exp Bt / q0 * (1 + 2 / s) * ((‖ξ‖ + 1) * Real.exp Bt) :=
        mul_le_mul hsp (mul_le_mul (norm_sub_I_le ξ) hE (norm_nonneg _) (by positivity))
          (by positivity) hK
    _ = 2 * Real.exp Bt / q0 * (1 + 2 / s) * Real.exp Bt * Nf * (‖ξ‖ + 1) := by ring

/-- The solver solves the mixed Wiener–Hopf equation. -/
theorem MixWH.sol_eq {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) {ξ : ℂ} (h : |ξ.im| < s) :
    (gV k b kp c ξ + κ * (2 * (1 - Complex.cos ξ))) * solP k b c Lp Lm F ξ
      + qV k b c ξ * solN k b c Lm F ξ = F ξ := by
  have hsh := M.hsh
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hpI : ξ + I ≠ 0 := add_I_ne_zero' (by linarith)
  have hmI : ξ - I ≠ 0 := sub_I_ne_zero' (by linarith)
  have hq := M.qV_ne h
  have hfacI : ξ ^ 2 + 1 = (ξ + I) * (ξ - I) := by
    have : (ξ + I) * (ξ - I) = ξ ^ 2 - I ^ 2 := by ring
    rw [this, I_sq]; ring
  have hsum := (M.stripBdd hF).split_eq M.hs h
  beta_reduce at hsum
  have hep := Complex.exp_ne_zero (Lp ξ)
  have hem := Complex.exp_ne_zero (Lm ξ)
  have hF' : F ξ = (splitP (fun ζ => F ζ * RM k b c Lm ζ) ξ
      + splitM (fun ζ => F ζ * RM k b c Lm ζ) ξ) * (qV k b c ξ * (ξ - I) * cexp (Lm ξ)) := by
    rw [← hsum]
    unfold RM
    field_simp
  rw [M.fac ξ h, hfacI]
  unfold solP solN
  rw [hF']
  field_simp

/-- **The solution is a pair of the chain with stiffness `k`**, with the tail of the
stiffness jump as part of the forcing. -/
theorem MixWH.pair {F : ℂ → ℂ} {Nf : ℝ} (hF : FClass F s Nf) :
    ViscPair k b kp c s (q0 * s ^ 2 / 16)
      (fun ξ => F ξ - κ * (2 * (1 - Complex.cos ξ)) * solP k b c Lp Lm F ξ)
      (solP k b c Lp Lm F) (solN k b c Lm F)
      (Nf + 8 * κ * (solA s Bt q0 * Nf)) (solA s Bt q0 * Nf) (solA s Bt q0 * Nf) := by
  have hs := M.hs
  have hsh := M.hsh
  have hq0 := M.hq0
  have hκ := M.hκ
  have hNf := hF.nonneg hs
  have hA : 0 ≤ solA s Bt q0 := by unfold solA; positivity
  refine ⟨M.hk, M.hb, M.hkp, M.hc, hs, by linarith, by positivity, by positivity, by positivity,
    by positivity, fun ξ h h0 => ?_, fun x => ?_, fun ξ h => ?_, fun ξ h => ?_,
    fun ξ h => M.solP_diff hF h, fun ξ h => M.solP_bdd hF h, fun ξ h => M.solN_diff hF h,
    fun ξ h => M.solN_bdd hF h, fun ξ h => ?_⟩
  · rw [hV_eq]
    exact mul_ne_zero (pow_ne_zero 2 h0) (M.qV_ne h)
  · have him : ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).im = -(s / 4) := line_im x (-(s / 4))
    have hre : ((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).re = x := line_re x (-(s / 4))
    have hin : |((x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I).im| < s := by
      rw [him, abs_neg, abs_of_pos (by linarith)]; linarith
    have hq := M.q_low _ hin
    set ξ : ℂ := (x : ℂ) + ((-(s / 4) : ℝ) : ℂ) * I with hξ
    have hn : ‖ξ‖ ^ 2 = x ^ 2 + (s / 4) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    rw [hV_eq, norm_mul, norm_pow, hn]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have h1 : s ^ 2 / 16 * (1 + x ^ 2) ≤ x ^ 2 + (s / 4) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hs2)]
    calc q0 * s ^ 2 / 16 * (1 + x ^ 2) = (s ^ 2 / 16 * (1 + x ^ 2)) * q0 := by ring
      _ ≤ (x ^ 2 + (s / 4) ^ 2) * ‖qV k b c ξ‖ := mul_le_mul h1 hq hq0.le (by positivity)
  · exact (hF.diff ξ h).sub (((differentiableAt_const _).mul ((differentiableAt_const _).mul
      ((differentiableAt_const _).sub Complex.differentiable_cos.differentiableAt))).mul
      (M.solP_diff hF (abs_lt.mp h).1))
  · have hm := norm_m_le (ξ := ξ) (by linarith [h.le])
    have hP := M.solP_bdd hF (abs_lt.mp h).1
    have hpI : 0 < ‖ξ + I‖ := norm_pos_iff.mpr (add_I_ne_zero' (by linarith [(abs_lt.mp h).1]))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hκ, add_div]
    refine add_le_add (hF.bdd ξ h) ?_
    calc κ * ‖2 * (1 - Complex.cos ξ)‖ * ‖solP k b c Lp Lm F ξ‖
        ≤ κ * 8 * (solA s Bt q0 * Nf / ‖ξ + I‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm hκ) hP (norm_nonneg _) (by positivity)
      _ = 8 * κ * (solA s Bt q0 * Nf) / ‖ξ + I‖ := by ring
  · have := M.sol_eq hF h
    beta_reduce
    linear_combination this

/-- Lower bound of the free symbol on the upper line, for the wake estimate. -/
theorem MixWH.hV_upper (x : ℝ) :
    q0 * s ^ 2 / 16 * (1 + x ^ 2) ≤ ‖hV k b c ((x : ℂ) + ((s / 4 : ℝ) : ℂ) * I)‖ := by
  have hs := M.hs
  have hsh := M.hsh
  have hq0 := M.hq0
  have him : ((x : ℂ) + ((s / 4 : ℝ) : ℂ) * I).im = s / 4 := line_im x (s / 4)
  have hre : ((x : ℂ) + ((s / 4 : ℝ) : ℂ) * I).re = x := line_re x (s / 4)
  have hin : |((x : ℂ) + ((s / 4 : ℝ) : ℂ) * I).im| < s := by
    rw [him, abs_of_pos (by linarith)]; linarith
  have hq := M.q_low _ hin
  set ξ : ℂ := (x : ℂ) + ((s / 4 : ℝ) : ℂ) * I with hξ
  have hn : ‖ξ‖ ^ 2 = x ^ 2 + (s / 4) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  rw [hV_eq, norm_mul, norm_pow, hn]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have h1 : s ^ 2 / 16 * (1 + x ^ 2) ≤ x ^ 2 + (s / 4) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hs2)]
  calc q0 * s ^ 2 / 16 * (1 + x ^ 2) = (s ^ 2 / 16 * (1 + x ^ 2)) * q0 := by ring
    _ ≤ (x ^ 2 + (s / 4) ^ 2) * ‖qV k b c ξ‖ := mul_le_mul h1 hq hq0.le (by positivity)

/-- The solver is linear (plus function). -/
theorem MixWH.solP_sub {F₁ F₂ : ℂ → ℂ} {N₁ N₂ : ℝ} (h₁ : FClass F₁ s N₁) (h₂ : FClass F₂ s N₂)
    {ξ : ℂ} (h : -s < ξ.im) :
    solP k b c Lp Lm (fun ζ => F₁ ζ - F₂ ζ) ξ
      = solP k b c Lp Lm F₁ ξ - solP k b c Lp Lm F₂ ξ := by
  have e : (fun ζ => (F₁ ζ - F₂ ζ) * RM k b c Lm ζ)
      = fun ζ => F₁ ζ * RM k b c Lm ζ - F₂ ζ * RM k b c Lm ζ := by
    funext ζ; ring
  unfold solP
  rw [e, (M.stripBdd h₁).splitP_sub M.hs (M.stripBdd h₂) h, sub_div]

/-- The solver is linear (minus function). -/
theorem MixWH.solN_sub {F₁ F₂ : ℂ → ℂ} {N₁ N₂ : ℝ} (h₁ : FClass F₁ s N₁) (h₂ : FClass F₂ s N₂)
    {ξ : ℂ} (h : ξ.im < s) :
    solN k b c Lm (fun ζ => F₁ ζ - F₂ ζ) ξ = solN k b c Lm F₁ ξ - solN k b c Lm F₂ ξ := by
  have e : (fun ζ => (F₁ ζ - F₂ ζ) * RM k b c Lm ζ)
      = fun ζ => F₁ ζ * RM k b c Lm ζ - F₂ ζ * RM k b c Lm ζ := by
    funext ζ; ring
  unfold solN
  rw [e, (M.stripBdd h₁).splitM_sub M.hs (M.stripBdd h₂) h, sub_mul]

end

end LatticeFracture

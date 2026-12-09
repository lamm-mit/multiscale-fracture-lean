/-
# Weak pinning: the explicit Wiener–Hopf data and the transform of the profile ahead

With the plus part `ℓ₊` of the logarithm of the reduced kernel, the functions

  `L₊ = ℓ₊ + log ((ξ + iβ)/(ξ + i))`,   `L₋ = ℓ₋ + log ((ξ - iβ)/(ξ - i))`

are Wiener–Hopf data for the full kernel, so the construction of the steady crack applies.
The transform of the profile ahead of the tip is then explicit on the real axis,

  `U⁺(x) = iβ e^{ℓ₊(0) - ℓ₊(x)} / (x + iβ)`,

and its real part is nonnegative and bounded by `C/(x² + β²)` once `k_p` is small.
-/
import LatticeFracture.WienerHopf.WeakFactor
import LatticeFracture.WienerHopf.Profile

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β A σ₀ c : ℝ}

/-- The logarithm of `(ξ + iβ)/(ξ + i)`. -/
noncomputable def mobF (β : ℝ) (ξ : ℂ) : ℂ := Complex.log ((ξ + β * I) / (ξ + I))

theorem mob_ne {ξ : ℂ} (h : -(1 / 2) ≤ ξ.im) : ξ + I ≠ 0 := by
  have := half_le_norm_add_I h
  rw [← norm_pos_iff]; linarith

theorem mob_re_pos (hβ : 0 < β) (hβ1 : β ≤ 1) {ξ : ℂ} (h : -(β / 2) ≤ ξ.im) :
    0 < ((ξ + β * I) / (ξ + I)).re := by
  have hne : ξ + I ≠ 0 := mob_ne (by linarith)
  rw [Complex.div_re]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, zero_mul, sub_zero, add_zero, zero_add]
  rw [← add_div]
  refine div_pos ?_ (Complex.normSq_pos.mpr hne)
  nlinarith [sq_nonneg ξ.re]

theorem mob_diff (hβ : 0 < β) (hβ1 : β ≤ 1) {ξ : ℂ} (h : -(β / 2) ≤ ξ.im) :
    DifferentiableAt ℂ (mobF β) ξ := by
  have hne : ξ + I ≠ 0 := mob_ne (by linarith)
  have hn : DifferentiableAt ℂ (fun ξ : ℂ => ξ + (β : ℂ) * I) ξ := by fun_prop
  have hd : DifferentiableAt ℂ (fun ξ : ℂ => ξ + I) ξ := by fun_prop
  have h1 : DifferentiableAt ℂ (fun ξ : ℂ => (ξ + (β : ℂ) * I) / (ξ + I)) ξ := hn.div hd hne
  have hm : (ξ + (β : ℂ) * I) / (ξ + I) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (mob_re_pos hβ hβ1 h))
  have h2 : DifferentiableAt ℂ (fun ξ : ℂ => Complex.log ((ξ + (β : ℂ) * I) / (ξ + I))) ξ :=
    h1.clog hm
  exact h2

/-- The Möbius logarithm is bounded on a half plane. -/
theorem mob_bdd (hβ : 0 < β) (hβ1 : β ≤ 1) {ξ : ℂ} (h : -(β / 4) ≤ ξ.im) :
    ‖mobF β ξ‖ ≤ 4 + 4 / (3 * β) + Real.pi := by
  have hne : ξ + I ≠ 0 := mob_ne (by linarith)
  have hu : 1 / 2 ≤ ‖ξ + I‖ := half_le_norm_add_I (by linarith)
  have hv : 3 * β / 4 ≤ ‖ξ + β * I‖ := by
    have := Complex.abs_im_le_norm (ξ + β * I)
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero] at this
    have h2 : 3 * β / 4 ≤ |ξ.im + β| := by rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  have hd : ‖(ξ + β * I) - (ξ + I)‖ ≤ 1 := by
    have e : (ξ + β * I) - (ξ + I) = ((β - 1 : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h1 : ‖ξ + β * I‖ ≤ ‖ξ + I‖ + 1 := by
    have := norm_sub_norm_le (ξ + β * I) (ξ + I)
    linarith
  have h2 : ‖ξ + I‖ ≤ ‖ξ + β * I‖ + 1 := by
    have := norm_sub_norm_le (ξ + I) (ξ + β * I)
    rw [norm_sub_rev] at this
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖(ξ + β * I) / (ξ + I)‖ := ⟨_, rfl⟩
  have hupos : 0 < ‖ξ + I‖ := by linarith
  have hvpos : 0 < ‖ξ + β * I‖ := by linarith
  have hr0 : 0 < r := by rw [hr, norm_div]; positivity
  have hr3 : r ≤ 3 := by
    rw [hr, norm_div, div_le_iff₀ hupos]; linarith
  have hrinv : r⁻¹ ≤ 1 + 4 / (3 * β) := by
    rw [hr, norm_div, inv_div, div_le_iff₀ hvpos]
    have : 4 / (3 * β) * (3 * β / 4) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 4 / (3 * β))]
  have hlog : |Real.log r| ≤ r + r⁻¹ := by
    rw [abs_le]
    have h3 := Real.log_le_sub_one_of_pos hr0
    have h4 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
    rw [Real.log_inv] at h4
    have : 0 < r⁻¹ := inv_pos.mpr hr0
    constructor <;> linarith
  unfold mobF
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im, ← hr]
  have := Complex.abs_arg_le_pi ((ξ + β * I) / (ξ + I))
  linarith

theorem exp_mob (hβ : 0 < β) (hβ1 : β ≤ 1) {ξ : ℂ} (h : -(β / 2) ≤ ξ.im) :
    cexp (mobF β ξ) = (ξ + β * I) / (ξ + I) := by
  unfold mobF
  refine Complex.exp_log ?_
  intro h0
  have := mob_re_pos hβ hβ1 h
  rw [h0] at this
  simp at this

/-- The explicit plus factor for weak pinning. -/
noncomputable def LpW (k b kp ξ₁ ζ₁ β : ℝ) (ξ : ℂ) : ℂ :=
  lap (lamF (ellF k b kp ξ₁ ζ₁ β)) ξ + mobF β ξ

section strip

variable (S : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c)
include S

set_option maxHeartbeats 1000000 in
/-- **Explicit Wiener–Hopf data for weak pinning**, with the strip half-width at most `β/2`. -/
theorem WeakStrip.whData_le :
    ∃ (σ B : ℝ) (Lm : ℂ → ℂ), WHData k b kp ξ₁ ζ₁ σ B (LpW k b kp ξ₁ ζ₁ β) Lm ∧ σ ≤ β / 2 := by
  have hβ := S.W.hβ
  have hβ1 := S.W.hβ1
  have hσ := S.hσ
  have hσh := S.hσh
  obtain ⟨Lp', Lm', hpd, hmd, hpb, hmb, hLp, hsum⟩ :=
    additive_split S.hσ S.ell_diff S.ell_bdd
  obtain ⟨σ, hσd⟩ : ∃ σ : ℝ, σ = min σ₀ (β / 2) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσd]; exact lt_min hσ (by positivity)
  have hσ1 : σ ≤ σ₀ := by rw [hσd]; exact min_le_left _ _
  have hσ2 : σ ≤ β / 2 := by rw [hσd]; exact min_le_right _ _
  obtain ⟨Bm, hBm⟩ : ∃ Bm : ℝ, Bm = 4 + 4 / (3 * β) + Real.pi := ⟨_, rfl⟩
  have hLpe : ∀ ξ, LpW k b kp ξ₁ ζ₁ β ξ = Lp' ξ + mobF β ξ := fun ξ => by
    unfold LpW; rw [hLp]
  have hLpf : LpW k b kp ξ₁ ζ₁ β = fun ξ => Lp' ξ + mobF β ξ := funext hLpe
  refine ⟨σ, c * kp / σ₀ + Bm, fun ξ => Lm' ξ + mobF β (-ξ), ?_, hσ2⟩
  exact
    { kd := S.W.kd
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
        rw [hLpe]
        refine (norm_add_le _ _).trans (add_le_add (hpb ξ (by linarith)) ?_)
        rw [hBm]; exact mob_bdd hβ hβ1 (by linarith)
      Lm_bdd := fun ξ h => by
        beta_reduce
        refine (norm_add_le _ _).trans (add_le_add (hmb ξ (by linarith)) ?_)
        rw [hBm]; exact mob_bdd hβ hβ1 (by simp only [neg_im]; linarith)
      fac := fun ξ h => by
        have him : |ξ.im| ≤ σ₀ := by linarith [h.le]
        obtain ⟨hH, hmem, -, -⟩ := S.strip ξ him
        refine ⟨hH, ?_⟩
        have hs := hsum ξ (lt_of_lt_of_le h hσ1)
        have hE : cexp (ellF k b kp ξ₁ ζ₁ β ξ) = Ered k b kp ξ₁ ζ₁ β ξ := by
          unfold ellF; exact Complex.exp_log (slitPlane_ne_zero hmem)
        have a1 := abs_lt.mp h
        have m1 := exp_mob hβ hβ1 (ξ := ξ) (by linarith)
        have m2 := exp_mob hβ hβ1 (ξ := -ξ) (by simp only [neg_im]; linarith)
        have n1 : ξ + I ≠ 0 := mob_ne (by linarith)
        have n2 : -ξ + I ≠ 0 := mob_ne (by simp only [neg_im]; linarith)
        have hG := S.W.G3_factor.2 ξ
        have hEH : Ered k b kp ξ₁ ζ₁ β ξ * H4 k b ξ₁ ξ = G3 k b kp ζ₁ β ξ := by
          unfold Ered; exact div_mul_cancel₀ _ hH
        have hprod : cexp (Lp' ξ) * cexp (Lm' ξ) = Ered k b kp ξ₁ ζ₁ β ξ := by
          rw [← Complex.exp_add, ← hs, hE]
        have hmob : (ξ + β * I) / (ξ + I) * ((-ξ + β * I) / (-ξ + I)) * (ξ ^ 2 + 1)
            = ξ ^ 2 + (β : ℂ) ^ 2 := by
          rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero n1 n2)]
          linear_combination ((β : ℂ) ^ 2 * ξ ^ 2 - ξ ^ 2) * I_sq
        rw [hLpe]
        beta_reduce
        rw [Complex.exp_add, Complex.exp_add, m1, m2, hG, ← hEH, ← hprod]
        linear_combination (-(cexp (Lp' ξ) * cexp (Lm' ξ) * H4 k b ξ₁ ξ)) * hmob }

/-- **Explicit Wiener–Hopf data for weak pinning.** -/
theorem WeakStrip.whData :
    ∃ (σ B : ℝ) (Lm : ℂ → ℂ), WHData k b kp ξ₁ ζ₁ σ B (LpW k b kp ξ₁ ζ₁ β) Lm := by
  obtain ⟨σ, B, Lm, W, -⟩ := S.whData_le
  exact ⟨σ, B, Lm, W⟩

/-- The transform of the profile ahead of the tip, on the real axis. -/
theorem WeakStrip.Up_real (x : ℝ) :
    Up (LpW k b kp ξ₁ ζ₁ β) x = I * β * cexp (lap (lamF (ellF k b kp ξ₁ ζ₁ β)) 0
      - lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x) / ((x : ℂ) + β * I) := by
  have hβ := S.W.hβ
  have hβ1 := S.W.hβ1
  have m0 : cexp (mobF β 0) = β := by
    rw [exp_mob hβ hβ1 (by simp only [zero_im]; linarith)]
    simp
  have mx := exp_mob hβ hβ1 (ξ := (x : ℂ)) (by simp only [ofReal_im]; linarith)
  have n1 : (x : ℂ) + I ≠ 0 := mob_ne (by simp)
  have n2 : (x : ℂ) + β * I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    exact hβ.ne' this
  have n3 := Complex.exp_ne_zero (lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x)
  unfold Up cN LpW
  rw [Complex.exp_add, Complex.exp_add, m0, mx, Complex.exp_sub]
  field_simp

set_option maxHeartbeats 1000000 in
/-- **Positivity.**  For small `k_p` the real part of the transform of the profile ahead is
nonnegative on the real axis, and bounded by a Lorentzian. -/
theorem WeakStrip.Up_re (h1 : c * kp / σ₀ ≤ 1)
    (h2 : (c / 2 + c / (2 * σ₀) + (1 / b + A)) * kp ≤ β / 2) (x : ℝ) :
    0 ≤ (Up (LpW k b kp ξ₁ ζ₁ β) x).re ∧
      (Up (LpW k b kp ξ₁ ζ₁ β) x).re ≤ 2 * Real.exp 2 * β ^ 2 / (x ^ 2 + β ^ 2) := by
  have hβ := S.W.hβ
  obtain ⟨P, hP⟩ : ∃ P : ℂ, P = lap (lamF (ellF k b kp ξ₁ ζ₁ β)) 0 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x := ⟨_, rfl⟩
  have hPim : P.im = 0 := by rw [hP]; exact S.lap_zero_im
  have hPn : ‖P‖ ≤ 1 := by
    rw [hP]
    exact (S.lap_bound (ξ := 0) (by simp only [zero_im]; linarith [S.hσ])).trans h1
  have hQn : ‖Q‖ ≤ 1 := by
    rw [hQ]
    exact (S.lap_bound (ξ := (x : ℂ)) (by simp only [ofReal_im]; linarith [S.hσ])).trans h1
  have hxQ : ‖(x : ℂ) * Q‖ ≤ β / 2 := by rw [hQ]; exact (S.mul_lap_bound x).trans h2
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = P - Q := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = δ.im := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.exp δ.re := ⟨_, rfl⟩
  have hθQ : θ = -Q.im := by rw [hθ, hδ, sub_im, hPim, zero_sub]
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.exp_pos _
  have hρ2 : ρ ≤ Real.exp 2 := by
    rw [hρ]
    apply Real.exp_le_exp.mpr
    have h3 : ‖δ‖ ≤ ‖P‖ + ‖Q‖ := by rw [hδ]; exact norm_sub_le P Q
    have h4 := abs_le.mp (Complex.abs_re_le_norm δ)
    linarith [h4.2]
  have hθ1 : |θ| ≤ 1 := by
    rw [hθQ, abs_neg]; exact (Complex.abs_im_le_norm Q).trans hQn
  have hxθ : |x * θ| ≤ β / 2 := by
    have e : x * θ = -((x : ℂ) * Q).im := by rw [hθQ]; simp
    rw [e, abs_neg]
    exact (Complex.abs_im_le_norm _).trans hxQ
  have hcos : 1 / 2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h3 : θ ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg θ]
    linarith
  have hcos1 := Real.cos_le_one θ
  have hsin : |x * Real.sin θ| ≤ β / 2 := by
    rw [abs_mul]
    calc |x| * |Real.sin θ| ≤ |x| * |θ| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg x)
      _ = |x * θ| := (abs_mul _ _).symm
      _ ≤ β / 2 := hxθ
  have hD : 0 < x ^ 2 + β ^ 2 := by positivity
  have hne : (x : ℂ) + β * I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    exact hβ.ne' this
  obtain ⟨cθ, hcθ⟩ : ∃ cθ : ℝ, cθ = Real.cos θ := ⟨_, rfl⟩
  obtain ⟨sθ, hsθ⟩ : ∃ sθ : ℝ, sθ = Real.sin θ := ⟨_, rfl⟩
  rw [← hcθ] at hcos hcos1
  rw [← hsθ] at hsin
  have key : ((x : ℂ) + β * I) * (((β * cθ - x * sθ : ℝ) : ℂ) + ((β * sθ + x * cθ : ℝ) : ℂ) * I)
      = ((x ^ 2 + β ^ 2 : ℝ) : ℂ) * (I * ((cθ : ℂ) + (sθ : ℂ) * I)) := by
    push_cast
    linear_combination ((x : ℂ) * β * cθ - (x : ℂ) ^ 2 * sθ) * I_sq
  have e : Up (LpW k b kp ξ₁ ζ₁ β) x = ((β * ρ / (x ^ 2 + β ^ 2) : ℝ) : ℂ)
      * (((β * cθ - x * sθ : ℝ) : ℂ) + ((β * sθ + x * cθ : ℝ) : ℂ) * I) := by
    rw [S.Up_real x, ← hP, ← hQ, ← hδ, Complex.exp_eq_exp_re_mul_sin_add_cos δ, ← hθ,
      ← Complex.ofReal_exp, ← hρ, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← hcθ, ← hsθ,
      div_eq_iff hne]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = β * ρ / (x ^ 2 + β ^ 2) := ⟨_, rfl⟩
    rw [← hr]
    have hrD : (r : ℂ) * ((x ^ 2 + β ^ 2 : ℝ) : ℂ) = β * ρ := by
      have : r * (x ^ 2 + β ^ 2) = β * ρ := by rw [hr]; field_simp
      exact_mod_cast this
    linear_combination (-(r : ℂ)) * key - (I * ((cθ : ℂ) + (sθ : ℂ) * I)) * hrD
  have hre : (Up (LpW k b kp ξ₁ ζ₁ β) x).re = β * ρ / (x ^ 2 + β ^ 2) * (β * cθ - x * sθ) := by
    rw [e, Complex.re_ofReal_mul]
    simp
  rw [hre]
  have hxs := abs_le.mp hsin
  have hnum0 : 0 ≤ β * cθ - x * sθ := by nlinarith
  have hnum2 : β * cθ - x * sθ ≤ 2 * β := by nlinarith
  constructor
  · exact mul_nonneg (by positivity) hnum0
  · rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have h3 : β * ρ ≤ β * Real.exp 2 := mul_le_mul_of_nonneg_left hρ2 hβ.le
    have h4 := mul_le_mul h3 hnum2 hnum0 (by positivity)
    linarith

end strip

end LatticeFracture

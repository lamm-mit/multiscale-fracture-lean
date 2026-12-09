/-
# Admissibility of the steady lattice crack for soft glue, with an explicit threshold

For every crack speed between half the sound speed and the sound speed and every pinning
stiffness `k_p ≤ k/1000` the steady crack exists and is admissible.
-/
import LatticeFracture.WienerHopf.SoftStrip
import LatticeFracture.WienerHopf.SoftNorms
import LatticeFracture.WienerHopf.WeakAdmissible
import LatticeFracture.WienerHopf.Unique

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-! ### Odd symbols: the inverse transform has even modulus -/

theorem lamF_neg_of_odd {m : ℂ → ℂ} (hodd : ∀ x : ℝ, m (-(x : ℂ)) = -m x) (s : ℝ) :
    lamF m (-s) = -lamF m s := by
  unfold lamF
  rw [← mul_neg, ← integral_neg]
  congr 1
  rw [← integral_neg_eq_self (fun x : ℝ => m x * cexp (-(I * x * ((-s : ℝ) : ℂ)))) volume]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [Complex.ofReal_neg, hodd, Complex.ofReal_neg]
  have e : -(I * -(x : ℂ) * -(s : ℂ)) = -(I * x * s) := by ring
  rw [e]; ring

section odd

variable {m : ℂ → ℂ} {σ K : ℝ}

/-- `L¹` bound on the half line for an odd symbol: only half of each `L²` norm is needed. -/
theorem lamF_L1_bound_L2_odd (hσ : 0 < σ) (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ m ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖m ξ‖ ≤ K / (1 + ξ.re ^ 2))
    (hodd : ∀ x : ℝ, m (-(x : ℂ)) = -m x) {g : ℝ → ℂ}
    (hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => m x) (g x) x) (hgc : Continuous g)
    (hgi : Integrable g) {S N Q : ℝ} (hS : 0 < S) (hN : 0 < N) (hQ : 0 < Q)
    (hN2 : 1 / (4 * Real.pi) * ∫ x : ℝ, ‖m x‖ ^ 2 ≤ N ^ 2)
    (hQ2 : 1 / (4 * Real.pi) * ∫ x : ℝ, ‖g x‖ ^ 2 ≤ Q ^ 2) :
    ∫ s in Ioi (0 : ℝ), ‖lamF m s‖ ≤ Real.sqrt S * N + Q / Real.sqrt S := by
  obtain ⟨hi, he⟩ := lamF_weighted_L2 hσ hd hb hg hgc hgi
  obtain ⟨hi0, he0⟩ := lamF_L2 hσ hd hb
  have ev : ∀ s, ‖lamF m (-s)‖ = ‖lamF m s‖ := fun s => by
    rw [lamF_neg_of_odd hodd, norm_neg]
  obtain ⟨-, e1⟩ := integrable_of_even (f := fun s => ‖lamF m s‖ ^ 2)
    (fun t => by beta_reduce; rw [ev]) hi0.integrableOn
  obtain ⟨-, e2⟩ := integrable_of_even (f := fun s => (s * ‖lamF m s‖) ^ 2)
    (fun t => by beta_reduce; rw [ev]; ring) hi.integrableOn
  have q1 : ∀ X : ℝ, 1 / (4 * Real.pi) * X = (1 / (2 * Real.pi) * X) / 2 := fun X => by ring
  refine (integral_norm_le_split_L2 (lamF_continuous hσ.le hd hb) hS hN hQ ?_
    hi.integrableOn ?_).2
  · calc ∫ s in Ioc 0 S, ‖lamF m s‖ ^ 2 ≤ ∫ s in Ioi 0, ‖lamF m s‖ ^ 2 :=
          setIntegral_mono_set hi0.integrableOn (Eventually.of_forall fun s => by positivity)
            (Eventually.of_forall fun x hx => Ioc_subset_Ioi_self hx)
      _ = 1 / (4 * Real.pi) * ∫ x : ℝ, ‖m x‖ ^ 2 := by rw [q1]; linarith
      _ ≤ N ^ 2 := hN2
  · calc ∫ s in Ioi S, (s * ‖lamF m s‖) ^ 2 ≤ ∫ s in Ioi 0, (s * ‖lamF m s‖) ^ 2 :=
          setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun s => by positivity)
            (Eventually.of_forall fun x hx => Ioi_subset_Ioi hS.le hx)
      _ = 1 / (4 * Real.pi) * ∫ x : ℝ, ‖g x‖ ^ 2 := by rw [q1]; linarith
      _ ≤ Q ^ 2 := hQ2

end odd

theorem inv_two_pi_mul_le {I B P : ℝ} (hI : I ≤ B) (hP : 0 ≤ P) (h : B ≤ 6.28 * P) :
    1 / (2 * Real.pi) * I ≤ P := by
  have hπ := Real.pi_gt_d2
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hP (sub_nonneg.mpr hπ.le)]

theorem inv_four_pi_mul_le {I B P : ℝ} (hI : I ≤ B) (hP : 0 ≤ P) (h : B ≤ 12.56 * P) :
    1 / (4 * Real.pi) * I ≤ P := by
  have hπ := Real.pi_gt_d2
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hP (sub_nonneg.mpr hπ.le)]

/-! ### Two Lorentzian integrals -/

theorem lor1_int {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun x : ℝ => (x / (x ^ 2 + μ ^ 2)) ^ 2) ∧
      ∫ x : ℝ, (x / (x ^ 2 + μ ^ 2)) ^ 2 ≤ 8 / (3 * μ) := by
  have hne : ∀ x : ℝ, x ^ 2 + μ ^ 2 ≠ 0 := fun x => by positivity
  have hc : Continuous fun x : ℝ => x / (x ^ 2 + μ ^ 2) :=
    continuous_id.div ((continuous_id.pow 2).add continuous_const) hne
  have h := int_sq_even_le (h := fun x : ℝ => x / (x ^ 2 + μ ^ 2)) hc
    (fun t => by beta_reduce; rw [neg_sq, neg_div, abs_neg]) hμ ![0, 1 / μ ^ 2] ![1]
    (fun t h0 ht => by
      have e : ∑ i : Fin 2, (![0, 1 / μ ^ 2] : Fin 2 → ℝ) i * t ^ (i : ℕ) = t / μ ^ 2 := by
        simp [Fin.sum_univ_succ]; ring
      rw [e, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith [sq_nonneg t]))
    (fun t ht => by
      have ht0 : 0 < t := hμ.trans_le ht
      have e : ∑ j : Fin 1, (![1] : Fin 1 → ℝ) j / t ^ ((j : ℕ) + 1) = 1 / t := by
        simp
      rw [e, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) ht0]
      nlinarith [sq_nonneg μ])
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  simp [Fin.sum_univ_succ]
  field_simp
  ring

theorem lor2_int {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun x : ℝ => ((μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2) ^ 2) ∧
      ∫ x : ℝ, ((μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2) ^ 2 ≤ 8 / (3 * μ ^ 3) := by
  have hne : ∀ x : ℝ, (x ^ 2 + μ ^ 2) ^ 2 ≠ 0 := fun x => by positivity
  have hc : Continuous fun x : ℝ => (μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2 :=
    Continuous.div (continuous_const.sub (continuous_id.pow 2))
      (((continuous_id.pow 2).add continuous_const).pow 2) hne
  have key : ∀ t : ℝ, |(μ ^ 2 - t ^ 2) / (t ^ 2 + μ ^ 2) ^ 2| ≤ 1 / (t ^ 2 + μ ^ 2) := by
    intro t
    have hp : 0 < t ^ 2 + μ ^ 2 := by positivity
    rw [abs_div, abs_of_pos (by positivity : 0 < (t ^ 2 + μ ^ 2) ^ 2),
      div_le_div_iff₀ (by positivity) hp]
    have : |μ ^ 2 - t ^ 2| ≤ t ^ 2 + μ ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg μ]
    nlinarith
  have h := int_sq_even_le (h := fun x : ℝ => (μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2) hc
    (fun t => by beta_reduce; rw [neg_sq]) hμ ![1 / μ ^ 2] ![0, 1]
    (fun t h0 ht => by
      have e : ∑ i : Fin 1, (![1 / μ ^ 2] : Fin 1 → ℝ) i * t ^ (i : ℕ) = 1 / μ ^ 2 := by
        simp
      rw [e]
      refine (key t).trans ?_
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [sq_nonneg t]))
    (fun t ht => by
      have ht0 : 0 < t := hμ.trans_le ht
      have e : ∑ j : Fin 2, (![0, 1] : Fin 2 → ℝ) j / t ^ ((j : ℕ) + 1) = 1 / t ^ 2 := by
        simp [Fin.sum_univ_succ]
      rw [e]
      refine (key t).trans ?_
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [sq_nonneg μ]))
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  simp [Fin.sum_univ_succ]
  field_simp
  ring

/-! ### Positivity of the transform from two bounds on the plus part -/

section strip

variable {k b kp ξ₁ ζ₁ β A σ₀ c : ℝ} (S : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c)
include S

theorem WeakStrip.Up_re' (h1 : ∀ x : ℝ, ‖lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x‖ ≤ 1 / 4)
    (h2 : ∀ x : ℝ, ‖(x : ℂ) * lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x‖ ≤ 3 / 4 * β) (x : ℝ) :
    0 ≤ (Up (LpW k b kp ξ₁ ζ₁ β) x).re ∧
      (Up (LpW k b kp ξ₁ ζ₁ β) x).re ≤ 2 * Real.exp 2 * β ^ 2 / (x ^ 2 + β ^ 2) := by
  have hβ := S.W.hβ
  obtain ⟨P, hP⟩ : ∃ P : ℂ, P = lap (lamF (ellF k b kp ξ₁ ζ₁ β)) 0 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ, Q = lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x := ⟨_, rfl⟩
  have hPim : P.im = 0 := by rw [hP]; exact S.lap_zero_im
  have hPn : ‖P‖ ≤ 1 / 4 := by
    rw [hP]; simpa using h1 0
  have hQn : ‖Q‖ ≤ 1 / 4 := by rw [hQ]; exact h1 x
  have hxQ : ‖(x : ℂ) * Q‖ ≤ 3 / 4 * β := by rw [hQ]; exact h2 x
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
  have hθ1 : |θ| ≤ 1 / 4 := by
    rw [hθQ, abs_neg]; exact (Complex.abs_im_le_norm Q).trans hQn
  have hxθ : |x * θ| ≤ 3 / 4 * β := by
    have e : x * θ = -((x : ℂ) * Q).im := by rw [hθQ]; simp
    rw [e, abs_neg]
    exact (Complex.abs_im_le_norm _).trans hxQ
  have hcos : 31 / 32 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h3 : θ ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg θ]
    linarith
  have hcos1 := Real.cos_le_one θ
  have hsin : |x * Real.sin θ| ≤ 3 / 4 * β := by
    rw [abs_mul]
    calc |x| * |Real.sin θ| ≤ |x| * |θ| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg x)
      _ = |x * θ| := (abs_mul _ _).symm
      _ ≤ 3 / 4 * β := hxθ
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
  have hβc : β * (31 / 32) ≤ β * cθ := mul_le_mul_of_nonneg_left hcos hβ.le
  have hβc1 : β * cθ ≤ β * 1 := mul_le_mul_of_nonneg_left hcos1 hβ.le
  have hnum0 : 0 ≤ β * cθ - x * sθ := by linarith [hxs.2]
  have hnum2 : β * cθ - x * sθ ≤ 2 * β := by linarith [hxs.1]
  constructor
  · exact mul_nonneg (by positivity) hnum0
  · rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have h3 : β * ρ ≤ β * Real.exp 2 := mul_le_mul_of_nonneg_left hρ2 hβ.le
    have h4 := mul_le_mul h3 hnum2 hnum0 (by positivity)
    linarith

end strip

theorem lor2_abs_le {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    |(μ ^ 2 - t ^ 2) / (t ^ 2 + μ ^ 2) ^ 2| ≤ 1 / (t ^ 2 + μ ^ 2) := by
  have hp : 0 < t ^ 2 + μ ^ 2 := by positivity
  rw [abs_div, abs_of_pos (by positivity : 0 < (t ^ 2 + μ ^ 2) ^ 2),
    div_le_div_iff₀ (by positivity) hp]
  have : |μ ^ 2 - t ^ 2| ≤ t ^ 2 + μ ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg μ]
  nlinarith

/-! ### The explicit regime `k_p ≤ k/1000` -/

section soft

variable {k b kp ξ₁ ζ₁ β : ℝ} (S : SoftData k b kp ξ₁ ζ₁ β) (hK : 1000 * kp ≤ k)
include S hK

/-- On the real axis `log E` is the real function `ellR`. -/
theorem SoftData.ellF_real (x : ℝ) :
    ellF k b kp ξ₁ ζ₁ β (x : ℂ) = ((ellR k kp ξ₁ ζ₁ β x : ℝ) : ℂ) := by
  have hp := S.one_add_eps_pos hK x
  unfold ellF
  rw [S.kd.Ered_eq S.hβ S.root x]
  have e : 1 - kp * Tf0 k (ξ₁ ^ 2) (-β ^ 2) (ζ₁ ^ 2) (x ^ 2) = 1 + epsR k kp ξ₁ ζ₁ β x := by
    unfold epsR Tk; ring
  rw [e, ← Complex.ofReal_log hp.le]
  rfl

theorem SoftData.ellR_integrable : Integrable (ellR k kp ξ₁ ζ₁ β) :=
  (integrable_norm_iff (S.ellR_continuous hK).aestronglyMeasurable).mp
    ((S.norm_A1 hK).1.congr (Eventually.of_forall fun t => (Real.norm_eq_abs _).symm))

theorem SoftData.ellR1_integrable : Integrable (ellR1 k kp ξ₁ ζ₁ β) := by
  have hw : 0 ≤ 1.0025 * (kp / k) := by
    have := S.kd.hk; have := S.kd.hkp; positivity
  have h := int_even_scaled (f := fun t => |ellR1 k kp ξ₁ ζ₁ β t|) (S.ellR1_continuous hK).abs
    (fun t => by beta_reduce; rw [ellR1_neg, abs_neg]) (fun t => abs_nonneg _)
    (T := 9 / 2) (M := 1.7208) (w := 1.0025 * (kp / k)) (by norm_num)
    ![0, 60.826, 342, 7212.589, 26163, 211338.9, 0, 1189177.2]
    (fun t h0 ht => by
      refine (S.near_ell hK h0 ht).2.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) hw)
    (fun t ht => by
      have e : ∑ j : Fin 8, (![0, 60.826, 342, 7212.589, 26163, 211338.9, 0, 1189177.2] :
          Fin 8 → ℝ) j / t ^ ((j : ℕ) + 2)
          = 60.826 / t ^ 3 + 342 / t ^ 4 + 7212.589 / t ^ 5 + 26163 / t ^ 6
            + 211338.9 / t ^ 7 + 1189177.2 / t ^ 9 := by
        simp [Fin.sum_univ_succ] <;> ring
      rw [e]
      exact (S.tail_ell hK ht).2)
  exact (integrable_norm_iff (S.ellR1_continuous hK).aestronglyMeasurable).mp
    (h.1.congr (Eventually.of_forall fun t => (Real.norm_eq_abs _).symm))

theorem SoftData.mul_ellR1_integrable : Integrable (fun t => t * ellR1 k kp ξ₁ ζ₁ β t) := by
  have hw : 0 ≤ 1.0025 * (kp / k) := by
    have := S.kd.hk; have := S.kd.hkp; positivity
  have hc : Continuous fun t => t * ellR1 k kp ξ₁ ζ₁ β t := continuous_id.mul (S.ellR1_continuous hK)
  have h := int_even_scaled (f := fun t => |t * ellR1 k kp ξ₁ ζ₁ β t|) hc.abs
    (fun t => by beta_reduce; rw [ellR1_neg, neg_mul_neg]) (fun t => abs_nonneg _)
    (T := 9 / 2) (M := 7.7436) (w := 1.0025 * (kp / k)) (by norm_num)
    ![60.826, 342, 7212.589, 26163, 211338.9, 0, 1189177.2]
    (fun t h0 ht => by
      beta_reduce
      rw [abs_mul, abs_of_nonneg h0]
      have h1 := mul_le_mul_of_nonneg_left (S.near_ell hK h0 ht).2 h0
      calc t * |ellR1 k kp ξ₁ ζ₁ β t| ≤ t * (1.0025 * (kp / k) * (0.3824 * t)) := h1
        _ = 1.0025 * (kp / k) * (0.3824 * t ^ 2) := by ring
        _ ≤ 1.0025 * (kp / k) * 7.7436 := mul_le_mul_of_nonneg_left (by nlinarith) hw)
    (fun t ht => by
      have ht0 : 0 < t := by linarith
      have e : ∑ j : Fin 7, (![60.826, 342, 7212.589, 26163, 211338.9, 0, 1189177.2] :
          Fin 7 → ℝ) j / t ^ ((j : ℕ) + 2)
          = 60.826 / t ^ 2 + 342 / t ^ 3 + 7212.589 / t ^ 4 + 26163 / t ^ 5
            + 211338.9 / t ^ 6 + 1189177.2 / t ^ 8 := by
        simp [Fin.sum_univ_succ] <;> ring
      rw [e]
      beta_reduce
      rw [abs_mul, abs_of_nonneg ht0.le]
      have h1 := mul_le_mul_of_nonneg_left (S.tail_ell hK ht).2 ht0.le
      refine h1.trans (le_of_eq ?_)
      field_simp)
  exact (integrable_norm_iff hc.aestronglyMeasurable).mp
    (h.1.congr (Eventually.of_forall fun t => (Real.norm_eq_abs _).symm))

theorem SoftData.lam0_le :
    1 / (2 * Real.pi) * ∫ x : ℝ, ‖ellF k b kp ξ₁ ζ₁ β (x : ℂ)‖ ≤ 3.133 * (kp / k) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have e1 : (fun x : ℝ => ‖ellF k b kp ξ₁ ζ₁ β (x : ℂ)‖) = fun x => |ellR k kp ξ₁ ζ₁ β x| := by
    funext x; rw [S.ellF_real hK, Complex.norm_real, Real.norm_eq_abs]
  rw [e1]
  refine inv_two_pi_mul_le (S.norm_A1 hK).2 (by positivity) ?_
  have : 0 ≤ kp / k := by positivity
  nlinarith

/-- The plus part of `log E` is at most `1/4` on the real axis. -/
theorem SoftData.lap_le {A σ₀ c : ℝ} (St : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c) (x : ℝ) :
    ‖lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x‖ ≤ 1 / 4 := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hκ := S.kappa_le hK
  have hP := S.lam0_le hK
  have hA2 := (S.norm_A2 hK).2
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = kp / k := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκd]; positivity
  rw [← hκd] at hκ hP hA2
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ellF k b kp ξ₁ ζ₁ β (x : ℂ)) ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) x := by
    intro x
    have e : (fun x : ℝ => ellF k b kp ξ₁ ζ₁ β (x : ℂ)) = fun x : ℝ => ((ellR k kp ξ₁ ζ₁ β x : ℝ) : ℂ) :=
      funext (S.ellF_real hK)
    rw [e]; exact (S.ellR_hasDerivAt hK x).ofReal_comp
  have hgc : Continuous fun x : ℝ => ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) :=
    continuous_ofReal.comp (S.ellR1_continuous hK)
  have hgi : Integrable fun x : ℝ => ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) := (S.ellR1_integrable hK).ofReal
  have e2 : (fun x : ℝ => ‖((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ)‖ ^ 2) = fun x => ellR1 k kp ξ₁ ζ₁ β x ^ 2 := by
    funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hQ2 : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ)‖ ^ 2 ≤ (5.85 * κ) ^ 2 := by
    rw [e2]
    refine inv_two_pi_mul_le hA2 (by positivity) ?_
    nlinarith [sq_nonneg κ]
  have h := (lamF_L1_bound St.hσ St.ell_diff St.ell_bdd hg hgc hgi (S := 1) one_pos
    (by positivity : (0 : ℝ) < 5.85 * κ) hP hQ2).2
  rw [Real.sqrt_one, div_one] at h
  refine (lap_real_norm_le _ x).trans (h.trans ?_)
  linarith

set_option maxHeartbeats 3200000 in
/-- `x ℓ₊(x)` is at most `24.2 k_p/k` on the real axis. -/
theorem SoftData.mul_lap_le {A σ₀ c : ℝ} (St : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c) (x : ℝ) :
    ‖(x : ℂ) * lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x‖ ≤ 24.2 * (kp / k) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hκ := S.kappa_le hK
  have hP := S.lam0_le hK
  obtain ⟨i1, b1⟩ := S.norm_B1 hK
  obtain ⟨j1, c1⟩ := S.norm_B2 hK
  have haA := S.aCoef_abs
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = kp / k := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκd]; positivity
  rw [← hκd] at hκ hP b1 c1 haA ⊢
  obtain ⟨μ, hμd⟩ : ∃ μ : ℝ, μ = 1000000 := ⟨_, rfl⟩
  have hμ1 : (1 : ℝ) ≤ μ := by rw [hμd]; norm_num
  have hμ0 : 0 < μ := by linarith
  have hdm := St.mMu_diff hμ1
  have hbm := St.mMu_bdd hμ1
  have key := mul_lap_identity St.hσ St.hσh hμ1 St.ell_diff St.ell_bdd hdm hbm x
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = aCoef b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  rw [← ha] at hdm hbm key haA
  obtain ⟨mR, hmRd⟩ : ∃ mR : ℝ → ℝ,
      mR = fun x => x * ellR k kp ξ₁ ζ₁ β x + a * (x / (x ^ 2 + μ ^ 2)) := ⟨_, rfl⟩
  obtain ⟨gR, hgRd⟩ : ∃ gR : ℝ → ℝ, gR = fun x => (ellR k kp ξ₁ ζ₁ β x + x * ellR1 k kp ξ₁ ζ₁ β x)
      + a * ((μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2) := ⟨_, rfl⟩
  have hne : ∀ x : ℝ, x ^ 2 + μ ^ 2 ≠ 0 := fun x => by positivity
  have hmR : ∀ x : ℝ, mMu (ellF k b kp ξ₁ ζ₁ β) a μ (x : ℂ) = ((mR x : ℝ) : ℂ) := by
    intro x
    unfold mMu
    rw [S.ellF_real hK, hmRd]
    push_cast
    ring
  have hderR : ∀ x, HasDerivAt mR (gR x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x * ellR k kp ξ₁ ζ₁ β x) (1 * ellR k kp ξ₁ ζ₁ β x + x * ellR1 k kp ξ₁ ζ₁ β x) x :=
      (hasDerivAt_id' x).fun_mul (S.ellR_hasDerivAt hK x)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 + μ ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (μ ^ 2)
    have h3 : HasDerivAt (fun x : ℝ => x / (x ^ 2 + μ ^ 2))
        ((1 * (x ^ 2 + μ ^ 2) - x * (2 * x)) / (x ^ 2 + μ ^ 2) ^ 2) x :=
      (hasDerivAt_id' x).fun_div h2 (hne x)
    have h4 := h1.fun_add (h3.const_mul a)
    rw [hmRd, hgRd]
    refine h4.congr_deriv ?_
    ring
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => mMu (ellF k b kp ξ₁ ζ₁ β) a μ (x : ℂ)) ((gR x : ℝ) : ℂ) x := by
    intro x
    have e : (fun x : ℝ => mMu (ellF k b kp ξ₁ ζ₁ β) a μ (x : ℂ)) = fun x : ℝ => ((mR x : ℝ) : ℂ) :=
      funext hmR
    rw [e]; exact (hderR x).ofReal_comp
  have hodd : ∀ x : ℝ, mMu (ellF k b kp ξ₁ ζ₁ β) a μ (-(x : ℂ)) = -mMu (ellF k b kp ξ₁ ζ₁ β) a μ x := by
    intro x
    rw [← Complex.ofReal_neg, hmR, hmR, ← Complex.ofReal_neg]
    congr 1
    rw [hmRd]
    simp only [ellR_neg, neg_sq]
    ring
  have hlc : Continuous fun x : ℝ => (μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2 :=
    Continuous.div (continuous_const.sub (continuous_id.pow 2))
      (((continuous_id.pow 2).add continuous_const).pow 2) (fun x => pow_ne_zero 2 (hne x))
  have hgRc : Continuous gR := by
    rw [hgRd]
    exact ((S.ellR_continuous hK).add (continuous_id.mul (S.ellR1_continuous hK))).add
      (continuous_const.mul hlc)
  have hgc : Continuous fun x : ℝ => ((gR x : ℝ) : ℂ) := continuous_ofReal.comp hgRc
  have hli : Integrable fun x : ℝ => (μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2 := by
    refine (integrable_bound_inv 1).mono' hlc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (lor2_abs_le hμ0 x).trans ?_
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hgRi : Integrable gR := by
    rw [hgRd]
    exact ((S.ellR_integrable hK).add (S.mul_ellR1_integrable hK)).add (hli.const_mul a)
  have hgi : Integrable fun x : ℝ => ((gR x : ℝ) : ℂ) := hgRi.ofReal
  have ha2 : a ^ 2 ≤ (7.32 * κ) ^ 2 :=
    sq_le_sq' (by linarith [neg_le_of_abs_le haA]) (le_of_abs_le haA)
  have hN2 : 1 / (4 * Real.pi) * ∫ x : ℝ, ‖mMu (ellF k b kp ξ₁ ζ₁ β) a μ (x : ℂ)‖ ^ 2 ≤ (5.15 * κ) ^ 2 := by
    have e : (fun x : ℝ => ‖mMu (ellF k b kp ξ₁ ζ₁ β) a μ (x : ℂ)‖ ^ 2) = fun x => mR x ^ 2 := by
      funext x; rw [hmR, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e]
    obtain ⟨i2, b2⟩ := lor1_int hμ0
    have hle : ∫ x, mR x ^ 2 ≤ ∫ x, (1.01 * (x * ellR k kp ξ₁ ζ₁ β x) ^ 2
        + 101 * a ^ 2 * (x / (x ^ 2 + μ ^ 2)) ^ 2) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
        ((i1.const_mul 1.01).add (i2.const_mul (101 * a ^ 2))) (Eventually.of_forall fun x => ?_)
      rw [hmRd]
      beta_reduce
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = x * ellR k kp ξ₁ ζ₁ β x := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v : ℝ, v = x / (x ^ 2 + μ ^ 2) := ⟨_, rfl⟩
      rw [← hu, ← hv]
      nlinarith [sq_nonneg (u - 100 * (a * v))]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul] at hle
    refine inv_four_pi_mul_le (B := 1.01 * ((1.0025 * κ) ^ 2 * 328)
      + 101 * (7.32 * κ) ^ 2 * (8 / (3 * μ))) ?_ (by positivity) ?_
    · refine hle.trans (add_le_add (mul_le_mul_of_nonneg_left b1 (by norm_num)) ?_)
      have h8 : 0 ≤ 8 / (3 * μ) := by positivity
      calc 101 * a ^ 2 * ∫ x : ℝ, (x / (x ^ 2 + μ ^ 2)) ^ 2
          ≤ 101 * a ^ 2 * (8 / (3 * μ)) := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ ≤ 101 * (7.32 * κ) ^ 2 * (8 / (3 * μ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h8
    · rw [hμd]; nlinarith [sq_nonneg κ]
  have hQ2 : 1 / (4 * Real.pi) * ∫ x : ℝ, ‖((gR x : ℝ) : ℂ)‖ ^ 2 ≤ (21.48 * κ) ^ 2 := by
    have e : (fun x : ℝ => ‖((gR x : ℝ) : ℂ)‖ ^ 2) = fun x => gR x ^ 2 := by
      funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e]
    obtain ⟨i2, b2⟩ := lor2_int hμ0
    have hle : ∫ x, gR x ^ 2 ≤ ∫ x, (1.01 * (ellR k kp ξ₁ ζ₁ β x + x * ellR1 k kp ξ₁ ζ₁ β x) ^ 2
        + 101 * a ^ 2 * ((μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2) ^ 2) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
        ((j1.const_mul 1.01).add (i2.const_mul (101 * a ^ 2))) (Eventually.of_forall fun x => ?_)
      rw [hgRd]
      beta_reduce
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ellR k kp ξ₁ ζ₁ β x + x * ellR1 k kp ξ₁ ζ₁ β x := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2 := ⟨_, rfl⟩
      rw [← hu, ← hv]
      nlinarith [sq_nonneg (u - 100 * (a * v))]
    rw [integral_add (j1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul] at hle
    refine inv_four_pi_mul_le (B := 1.01 * ((1.0025 * κ) ^ 2 * 5706)
      + 101 * (7.32 * κ) ^ 2 * (8 / (3 * μ ^ 3))) ?_ (by positivity) ?_
    · refine hle.trans (add_le_add (mul_le_mul_of_nonneg_left c1 (by norm_num)) ?_)
      have h8 : 0 ≤ 8 / (3 * μ ^ 3) := by positivity
      calc 101 * a ^ 2 * ∫ x : ℝ, ((μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2) ^ 2
          ≤ 101 * a ^ 2 * (8 / (3 * μ ^ 3)) := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ ≤ 101 * (7.32 * κ) ^ 2 * (8 / (3 * μ ^ 3)) :=
          mul_le_mul_of_nonneg_right (by linarith) h8
    · rw [hμd]; nlinarith [sq_nonneg κ]
  have hL := lamF_L1_bound_L2_odd St.hσ hdm hbm hodd hg hgc hgi (S := 4) (by norm_num)
    (by positivity : (0 : ℝ) < 5.15 * κ) (by positivity : (0 : ℝ) < 21.48 * κ) hN2 hQ2
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [hs4] at hL
  have hLx := (lap_real_norm_le (lamF (mMu (ellF k b kp ξ₁ ζ₁ β) a μ)) x).trans hL
  have hl0 : ‖lamF (ellF k b kp ξ₁ ζ₁ β) 0‖ ≤ 3.133 * κ := (lamF_norm_le _ 0).trans hP
  have n1 : ‖I * (lamF (ellF k b kp ξ₁ ζ₁ β) 0 + (a : ℂ) * (1 / (2 * (μ : ℂ))))‖ ≤ 3.133 * κ + |a| / (2 * μ) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_add_le _ _).trans (add_le_add hl0 (le_of_eq ?_))
    have : (a : ℂ) * (1 / (2 * (μ : ℂ))) = ((a / (2 * μ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * μ)]
  have n3 : ‖(a : ℂ) * ((x : ℂ) * (1 / (2 * (μ : ℂ)) * (I / ((x : ℂ) + μ * I))))‖
      ≤ |a| / (2 * μ) := by
    have hne' : (x : ℂ) + μ * I ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      exact hμ0.ne' this
    have hx : |x| ≤ ‖(x : ℂ) + μ * I‖ := by
      have := Complex.abs_re_le_norm ((x : ℂ) + μ * I)
      simpa using this
    have e2 : ‖(1 : ℂ) / (2 * (μ : ℂ))‖ = 1 / (2 * μ) := by
      rw [show (1 : ℂ) / (2 * (μ : ℂ)) = ((1 / (2 * μ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have e3 : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have e4 : ‖(a : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_mul, e2, norm_div, Complex.norm_I, e3, e4]
    have hpos : 0 < ‖(x : ℂ) + μ * I‖ := norm_pos_iff.mpr hne'
    have h5 : |x| * (1 / ‖(x : ℂ) + μ * I‖) ≤ 1 := by
      rw [mul_one_div, div_le_one hpos]; exact hx
    calc |a| * (|x| * (1 / (2 * μ) * (1 / ‖(x : ℂ) + μ * I‖)))
        = |a| / (2 * μ) * (|x| * (1 / ‖(x : ℂ) + μ * I‖)) := by ring
      _ ≤ |a| / (2 * μ) * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = |a| / (2 * μ) := mul_one _
  have hamu : |a| / (2 * μ) ≤ 0.001 * κ := by
    rw [div_le_iff₀ (by positivity), hμd]; nlinarith
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  linarith [n1, n3, hLx]

/-- The root `β` is not small compared with `√(k_p/k)`. -/
theorem SoftData.kp_le_beta : kp ≤ 0.875 * k * β ^ 2 := by
  have hk := S.kd.hk
  have hq := S.beta_sq_le
  have h1 := Real.cosh_le_exp_half_sq β
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := β ^ 2 / 2)
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  have h3 := (abs_le.mp h2).2
  have hroot := S.root
  have hb := S.hb4
  have h4 : Real.cosh β - 1 ≤ β ^ 2 / 2 + (β ^ 2 / 2) ^ 2 := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * k)
  have h6 := mul_le_mul_of_nonneg_right hb (sq_nonneg β)
  have h7 := mul_le_mul_of_nonneg_left hq (mul_nonneg hk.le (sq_nonneg β))
  nlinarith

end soft

/-! ### The theorem -/

section headline

variable {k m w : ℝ}

/-- **Admissibility for soft glue, explicit threshold.**  For every crack speed between half
the sound speed and the sound speed, every pinning stiffness `0 < k_p ≤ k/1000` and every
snapping stretch `r ≠ 0`, the lattice has a steady crack whose tip spring is at stretch `|r|`
and whose springs ahead of the tip are all strictly below `|r|`.  The strain emitted behind
the tip has the sign of `r` (`U 0 = -r`). -/
theorem soft_glue_admissible_sign (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 1000 * kp ≤ k) {r : ℝ} (hr : r ≠ 0) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 ∧
        Admissible |r| U ∧ 0 < ε * r := by
  have kd := kernelData_of_speed hk hlo hhi hkp
  obtain ⟨β, hβ, -, hroot⟩ := exists_beta hk hhi hkp
  have S : SoftData k (m * w ^ 2) kp (freeWavenumber k m w) (bondedWavenumber k m kp w) β :=
    ⟨kd, hβ, hroot, hlo, by linarith⟩
  obtain ⟨σ₀, c, St⟩ := S.weakData.exists_strip
  obtain ⟨σ, B, Lm, WH⟩ := St.whData
  have hκ := S.kappa_le hK
  have hkβ := S.kp_le_beta hK
  have h1 := S.lap_le hK St
  have h2 : ∀ x : ℝ, ‖(x : ℂ) * lap (lamF (ellF k (m * w ^ 2) kp (freeWavenumber k m w)
      (bondedWavenumber k m kp w) β)) x‖ ≤ 3 / 4 * β := by
    intro x
    refine (S.mul_lap_le hK St x).trans ?_
    obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = kp / k := ⟨_, rfl⟩
    have hκ0 : 0 < κ := by rw [hκd]; positivity
    have hκβ : κ ≤ 0.875 * β ^ 2 := by rw [hκd, div_le_iff₀ hk]; linarith
    rw [← hκd] at hκ ⊢
    by_contra hcon
    push Not at hcon
    have h3 : (3 / 4 * β) ^ 2 < (24.2 * κ) ^ 2 := by
      have : 0 < 3 / 4 * β := by positivity
      nlinarith
    have h4 : κ * κ ≤ κ * (1 / 1000) := mul_le_mul_of_nonneg_left hκ hκ0.le
    nlinarith
  have hre := St.Up_re' h1 h2
  exact WH.admissible_of_Up_sign hβ (fun x => (hre x).1) (fun x => (hre x).2) hr

/-- The same without the sign statement. -/
theorem soft_glue_admissible (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 1000 * kp ≤ k) {r : ℝ} (hr : r ≠ 0) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 ∧
        Admissible |r| U := by
  obtain ⟨ε, c₀, A, φ, C, δ, U, U1, U2, h1, h2, -⟩ :=
    soft_glue_admissible_sign (k := k) (m := m) (w := w) hk hlo hhi hkp hK hr
  exact ⟨ε, c₀, A, φ, C, δ, U, U1, U2, h1, h2⟩

open Classical in
/-- **The steady crack of the snapping lattice, for soft glue.**  For `0 < k_p ≤ k/1000` and
`r ≠ 0` there is a travelling wave `u_x(t) = U(x - w t)` that solves Newton's equations of
the chain whose substrate springs snap irreversibly at stretch `|r|`, and its energy release
per bond is the explicit lattice resistance. -/
theorem soft_glue_snapping_crack (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2)
    (hhi : m * w ^ 2 < k) (hw : 0 < w) {kp : ℝ} (hkp : 0 < kp) (hK : 1000 * kp ≤ k)
    {r : ℝ} (hr : r ≠ 0) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 ∧
      Admissible |r| U ∧
      (k - m * w ^ 2) / 2 * ε ^ 2 = latticeResistance k m kp w r ∧
      ∀ x t : ℝ, x - w * t ≠ 0 →
        HasDerivAt (fun τ => U (x - w * τ)) (-w * U1 (x - w * t)) t ∧
        HasDerivAt (fun τ => -w * U1 (x - w * τ)) (w ^ 2 * U2 (x - w * t)) t ∧
        m * (w ^ 2 * U2 (x - w * t))
          = k * (U (x + 1 - w * t) - 2 * U (x - w * t) + U (x - 1 - w * t))
            - (if Intact |r| (fun τ => U (x - w * τ)) t then kp else 0) * U (x - w * t) := by
  obtain ⟨ε, c₀, A, φ, C, δ, U, U1, U2, sol, adm⟩ :=
    soft_glue_admissible (k := k) (m := m) (w := w) hk hlo hhi hkp hK hr
  exact ⟨ε, c₀, A, φ, C, δ, U, U1, U2, sol, adm,
    lattice_resistance_explicit hk hlo hhi hkp sol,
    fun x t hne => sol.crack.snapping_solution adm hw x t hne⟩

/-- **For soft glue every steady crack is admissible.**  For `0 < k_p ≤ k/1000`, any steady
crack with tip stretch `r ≠ 0` (exponential decay ahead, one-wave wake behind) has all
springs ahead of the tip strictly below the snapping stretch. -/
theorem soft_glue_all_admissible (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2)
    (hhi : m * w ^ 2 < k) {kp : ℝ} (hkp : 0 < kp) (hK : 1000 * kp ≤ k) {r : ℝ} (hr : r ≠ 0)
    {ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) : Admissible |r| U := by
  obtain ⟨ε', c₀', A', φ', C', δ', V, V1, V2, hV, hA⟩ :=
    soft_glue_admissible (k := k) (m := m) (w := w) hk hlo hhi hkp hK hr
  rw [steady_crack_unique hk hlo hhi hkp h hV]
  exact hA

end headline

end LatticeFracture

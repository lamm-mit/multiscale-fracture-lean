/-
# Admissibility of the steady lattice crack for soft glue, threshold `k_p ≤ k/100`

The same statement as `SoftAdmissible2`, with the pinning stiffness allowed up to `k/100`.
The gain comes from the sharper lower bound of the kernel denominator on `s ≤ 16.81`
(`SoftG3`, `SoftPsi3`, `SoftEnv3`) and from integrating the envelopes of `log E` on four
zones (`SoftInt3`, `SoftNorms3`), which bring the bound for `x ℓ₊(x)` down to `8.85 k_p/k`.
-/
import LatticeFracture.WienerHopf.SoftAdmissible2
import LatticeFracture.WienerHopf.SoftNorms3

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

section softw

variable {k b kp ξ₁ ζ₁ β : ℝ} (S : SoftData3 k b kp ξ₁ ζ₁ β)
include S

theorem SoftData3.weakData : WeakData k b kp ξ₁ ζ₁ β (1 / kp) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hq := S.beta_sq_le
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  obtain ⟨hC0, hC1⟩ := S.Psi0_c_bounds
  have e2 := S.kd.Dt0_c S.root
  have e1 := S.Psi0_c
  have hκ : kp / k ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hk (by norm_num)]; linarith [S.hN]
  have hkD : kp * Dc k ξ₁ ζ₁ β ≤ 7.32 / 100 := by
    calc kp * Dc k ξ₁ ζ₁ β ≤ kp * (7.32 / k) := mul_le_mul_of_nonneg_left hD1 hkp.le
      _ = 7.32 * (kp / k) := by ring
      _ ≤ 7.32 / 100 := by linarith
  have hkD0 : 0 ≤ kp * Dc k ξ₁ ζ₁ β := mul_nonneg hkp.le hD0
  have hca : ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 = kp * Dc k ξ₁ ζ₁ β := by unfold Dc; linarith
  have hone : 1 / kp * kp = 1 := div_mul_cancel₀ _ hkp.ne'
  refine ⟨S.kd, S.hβ, ?_, S.root, ?_, by positivity, by rw [hone], ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    nlinarith
  · have hξ := S.kd.hξ
    have hζ := S.kd.hζ
    by_contra hcon
    push_neg at hcon
    nlinarith
  · rw [hone, hca, abs_of_nonneg hkD0]; linarith
  · rw [hone]
    have e3 : ζ₁ ^ 2 * β ^ 2 = kp * (Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) - ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β) := by
      unfold Dc; linear_combination ζ₁ ^ 2 * e2 - e1
    rw [e3]
    have hcD : 0 ≤ ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β := mul_nonneg (sq_nonneg _) hD0
    calc kp * (Psi0 k (ξ₁ ^ 2) (ζ₁ ^ 2) - ζ₁ ^ 2 * Dc k ξ₁ ζ₁ β)
        ≤ kp * (50.8 / k) := mul_le_mul_of_nonneg_left (by linarith) hkp.le
      _ = 50.8 * (kp / k) := by ring
      _ ≤ 1 := by linarith

/-- `|a| ≤ 7.32 k_p / k` for the coefficient of the `1/ξ²` tail. -/
theorem SoftData3.aCoef_abs : |aCoef (b := b) kp ξ₁ ζ₁ β| ≤ 7.32 * (kp / k) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hb := S.kd.hb
  obtain ⟨hD0, hD1⟩ := S.Dc_bounds
  have e2 := S.kd.Dt0_c S.root
  have hca : ζ₁ ^ 2 - ξ₁ ^ 2 - β ^ 2 = kp * Dc k ξ₁ ζ₁ β := by unfold Dc; linarith
  have h1 : kp / b ≤ 4 * (kp / k) := by
    rw [div_le_iff₀ hb]
    have : kp / k * (k / 4) ≤ kp / k * b :=
      mul_le_mul_of_nonneg_left S.hb4 (by positivity)
    have e : kp / k * (k / 4) = kp / 4 := by field_simp
    nlinarith
  have h2 : kp * Dc k ξ₁ ζ₁ β ≤ 7.32 * (kp / k) := by
    calc kp * Dc k ξ₁ ζ₁ β ≤ kp * (7.32 / k) := mul_le_mul_of_nonneg_left hD1 hkp.le
      _ = 7.32 * (kp / k) := by ring
  have h3 : 0 ≤ kp * Dc k ξ₁ ζ₁ β := mul_nonneg hkp.le hD0
  have h4 : 0 ≤ kp / b := by positivity
  have h5 : 0 ≤ kp / k := by positivity
  unfold aCoef
  rw [hca, abs_le]
  constructor <;> linarith

end softw

section soft

variable {k b kp ξ₁ ζ₁ β : ℝ} (S : SoftData3 k b kp ξ₁ ζ₁ β) (hK : 100 * kp ≤ k)
include S hK

/-- On the real axis `log E` is the real function `ellR`. -/
theorem SoftData3.ellF_real2 (x : ℝ) :
    ellF k b kp ξ₁ ζ₁ β (x : ℂ) = ((ellR k kp ξ₁ ζ₁ β x : ℝ) : ℂ) := by
  have hp := S.one_add_eps_pos2 hK x
  unfold ellF
  rw [S.kd.Ered_eq S.hβ S.root x]
  have e : 1 - kp * Tf0 k (ξ₁ ^ 2) (-β ^ 2) (ζ₁ ^ 2) (x ^ 2) = 1 + epsR k kp ξ₁ ζ₁ β x := by
    unfold epsR Tk; ring
  rw [e, ← Complex.ofReal_log hp.le]
  rfl

theorem SoftData3.ellR_integrable2 : Integrable (ellR k kp ξ₁ ζ₁ β) :=
  (integrable_norm_iff (S.ellR_continuous2 hK).aestronglyMeasurable).mp
    ((S.norm_A12 hK).1.congr (Eventually.of_forall fun t => (Real.norm_eq_abs _).symm))

theorem SoftData3.near_ell1 {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 25 / 4) :
    |ellR1 k kp ξ₁ ζ₁ β t| ≤ 1.0122 * (kp / k) * 2.46 ∧
      t * |ellR1 k kp ξ₁ ζ₁ β t| ≤ 1.0122 * (kp / k) * 11.1 := by
  have hw : 0 ≤ 1.0122 * (kp / k) := by
    have := S.kd.hk; have := S.kd.hkp; positivity
  rcases le_total t (9 / 2) with h | h
  · have h1 := (S.ell_z2 hK h0 h).2
    constructor
    · exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hw)
    · calc t * |ellR1 k kp ξ₁ ζ₁ β t| ≤ t * (1.0122 * (kp / k) * (0.3916 * t)) :=
            mul_le_mul_of_nonneg_left h1 h0
        _ = 1.0122 * (kp / k) * (0.3916 * t ^ 2) := by ring
        _ ≤ 1.0122 * (kp / k) * 11.1 := mul_le_mul_of_nonneg_left (by nlinarith) hw
  · have h1 := (S.ell_z3 hK h ht).2
    have ht0 : 0 < t := by linarith
    have p2 : (9 / 2 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    have p3 : (9 / 2 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    have p4 : (9 / 2 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    have p5 : (9 / 2 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) h 5
    have q3 : 46.158 / t ^ 3 ≤ 0.507 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have q5 : 3600.324 / t ^ 5 ≤ 1.952 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have q2 : 46.158 / t ^ 2 ≤ 2.28 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have q4 : 3600.324 / t ^ 4 ≤ 8.78 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    constructor
    · exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hw)
    · calc t * |ellR1 k kp ξ₁ ζ₁ β t|
          ≤ t * (1.0122 * (kp / k) * (46.158 / t ^ 3 + 3600.324 / t ^ 5)) :=
            mul_le_mul_of_nonneg_left h1 h0
        _ = 1.0122 * (kp / k) * (46.158 / t ^ 2 + 3600.324 / t ^ 4) := by
            field_simp
        _ ≤ 1.0122 * (kp / k) * 11.1 := mul_le_mul_of_nonneg_left (by linarith) hw

theorem SoftData3.ellR1_integrable2 : Integrable (ellR1 k kp ξ₁ ζ₁ β) := by
  have h := int_even_scaled (f := fun t => |ellR1 k kp ξ₁ ζ₁ β t|) (S.ellR1_continuous2 hK).abs
    (fun t => by beta_reduce; rw [ellR1_neg, abs_neg]) (fun t => abs_nonneg _)
    (T := 25 / 4) (M := 2.46) (w := 1.0122 * (kp / k)) (by norm_num)
    ![0, 54.364, 157.56, 2486.6812, 4301.388, 32916.8112, 0, 151442.928]
    (fun t h0 ht => (S.near_ell1 hK h0 ht).1)
    (fun t ht => by
      have e : ∑ j : Fin 8, (![0, 54.364, 157.56, 2486.6812, 4301.388, 32916.8112, 0, 151442.928] :
          Fin 8 → ℝ) j / t ^ ((j : ℕ) + 2)
          = 54.364 / t ^ 3 + 157.56 / t ^ 4 + 2486.6812 / t ^ 5 + 4301.388 / t ^ 6
            + 32916.8112 / t ^ 7 + 151442.928 / t ^ 9 := by
        simp [Fin.sum_univ_succ] <;> ring
      rw [e]
      exact (S.ell_z4 hK ht).2)
  exact (integrable_norm_iff (S.ellR1_continuous2 hK).aestronglyMeasurable).mp
    (h.1.congr (Eventually.of_forall fun t => (Real.norm_eq_abs _).symm))

theorem SoftData3.mul_ellR1_integrable2 : Integrable (fun t => t * ellR1 k kp ξ₁ ζ₁ β t) := by
  have hc : Continuous fun t => t * ellR1 k kp ξ₁ ζ₁ β t := continuous_id.mul (S.ellR1_continuous2 hK)
  have h := int_even_scaled (f := fun t => |t * ellR1 k kp ξ₁ ζ₁ β t|) hc.abs
    (fun t => by beta_reduce; rw [ellR1_neg, neg_mul_neg]) (fun t => abs_nonneg _)
    (T := 25 / 4) (M := 11.1) (w := 1.0122 * (kp / k)) (by norm_num)
    ![54.364, 157.56, 2486.6812, 4301.388, 32916.8112, 0, 151442.928]
    (fun t h0 ht => by
      beta_reduce
      rw [abs_mul, abs_of_nonneg h0]
      exact (S.near_ell1 hK h0 ht).2)
    (fun t ht => by
      have ht0 : 0 < t := by linarith
      have e : ∑ j : Fin 7, (![54.364, 157.56, 2486.6812, 4301.388, 32916.8112, 0, 151442.928] :
          Fin 7 → ℝ) j / t ^ ((j : ℕ) + 2)
          = 54.364 / t ^ 2 + 157.56 / t ^ 3 + 2486.6812 / t ^ 4 + 4301.388 / t ^ 5
            + 32916.8112 / t ^ 6 + 151442.928 / t ^ 8 := by
        simp [Fin.sum_univ_succ] <;> ring
      rw [e]
      beta_reduce
      rw [abs_mul, abs_of_nonneg ht0.le]
      have h1 := mul_le_mul_of_nonneg_left (S.ell_z4 hK ht).2 ht0.le
      refine h1.trans (le_of_eq ?_)
      field_simp)
  exact (integrable_norm_iff hc.aestronglyMeasurable).mp
    (h.1.congr (Eventually.of_forall fun t => (Real.norm_eq_abs _).symm))

theorem SoftData3.lam0_le2 :
    1 / (2 * Real.pi) * ∫ x : ℝ, ‖ellF k b kp ξ₁ ζ₁ β (x : ℂ)‖ ≤ 1.64 * (kp / k) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have e1 : (fun x : ℝ => ‖ellF k b kp ξ₁ ζ₁ β (x : ℂ)‖) = fun x => |ellR k kp ξ₁ ζ₁ β x| := by
    funext x; rw [S.ellF_real2 hK, Complex.norm_real, Real.norm_eq_abs]
  rw [e1]
  refine inv_two_pi_mul_le (S.norm_A12 hK).2 (by positivity) ?_
  have : 0 ≤ kp / k := by positivity
  nlinarith

/-- The plus part of `log E` is at most `1/4` on the real axis. -/
theorem SoftData3.lap_le2 {A σ₀ c : ℝ} (St : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c) (x : ℝ) :
    ‖lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x‖ ≤ 1 / 4 := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hκ := S.kappa_le2 hK
  have hP := S.lam0_le2 hK
  have hA2 := (S.norm_A22 hK).2
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = kp / k := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκd]; positivity
  rw [← hκd] at hκ hP hA2
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ellF k b kp ξ₁ ζ₁ β (x : ℂ)) ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) x := by
    intro x
    have e : (fun x : ℝ => ellF k b kp ξ₁ ζ₁ β (x : ℂ)) = fun x : ℝ => ((ellR k kp ξ₁ ζ₁ β x : ℝ) : ℂ) :=
      funext (S.ellF_real2 hK)
    rw [e]; exact (S.ellR_hasDerivAt2 hK x).ofReal_comp
  have hgc : Continuous fun x : ℝ => ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) :=
    continuous_ofReal.comp (S.ellR1_continuous2 hK)
  have hgi : Integrable fun x : ℝ => ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) := (S.ellR1_integrable2 hK).ofReal
  have e2 : (fun x : ℝ => ‖((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ)‖ ^ 2) = fun x => ellR1 k kp ξ₁ ζ₁ β x ^ 2 := by
    funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hQ2 : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ)‖ ^ 2 ≤ (1.33 * κ) ^ 2 := by
    rw [e2]
    refine inv_two_pi_mul_le hA2 (by positivity) ?_
    nlinarith [sq_nonneg κ]
  have h := (lamF_L1_bound St.hσ St.ell_diff St.ell_bdd hg hgc hgi (S := 1) one_pos
    (by positivity : (0 : ℝ) < 1.33 * κ) hP hQ2).2
  rw [Real.sqrt_one, div_one] at h
  refine (lap_real_norm_le _ x).trans (h.trans ?_)
  linarith

set_option maxHeartbeats 3200000 in
/-- `x ℓ₊(x)` is at most `8.85 k_p/k` on the real axis. -/
theorem SoftData3.mul_lap_le2 {A σ₀ c : ℝ} (St : WeakStrip k b kp ξ₁ ζ₁ β A σ₀ c) (x : ℝ) :
    ‖(x : ℂ) * lap (lamF (ellF k b kp ξ₁ ζ₁ β)) x‖ ≤ 8.85 * (kp / k) := by
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  have hκ := S.kappa_le2 hK
  have hP := S.lam0_le2 hK
  obtain ⟨i1, b1⟩ := S.norm_B12 hK
  obtain ⟨j1, c1⟩ := S.norm_B22 hK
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
    rw [S.ellF_real2 hK, hmRd]
    push_cast
    ring
  have hderR : ∀ x, HasDerivAt mR (gR x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x * ellR k kp ξ₁ ζ₁ β x) (1 * ellR k kp ξ₁ ζ₁ β x + x * ellR1 k kp ξ₁ ζ₁ β x) x :=
      (hasDerivAt_id' x).fun_mul (S.ellR_hasDerivAt2 hK x)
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
    exact ((S.ellR_continuous2 hK).add (continuous_id.mul (S.ellR1_continuous2 hK))).add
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
    exact ((S.ellR_integrable2 hK).add (S.mul_ellR1_integrable2 hK)).add (hli.const_mul a)
  have hgi : Integrable fun x : ℝ => ((gR x : ℝ) : ℂ) := hgRi.ofReal
  have ha2 : a ^ 2 ≤ (7.32 * κ) ^ 2 :=
    sq_le_sq' (by linarith [neg_le_of_abs_le haA]) (le_of_abs_le haA)
  have hN2 : 1 / (4 * Real.pi) * ∫ x : ℝ, ‖mMu (ellF k b kp ξ₁ ζ₁ β) a μ (x : ℂ)‖ ^ 2 ≤ (2.54 * κ) ^ 2 := by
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
    refine inv_four_pi_mul_le (B := 1.01 * ((1.0122 * κ) ^ 2 * 77.92)
      + 101 * (7.32 * κ) ^ 2 * (8 / (3 * μ))) ?_ (by positivity) ?_
    · refine hle.trans (add_le_add (mul_le_mul_of_nonneg_left b1 (by norm_num)) ?_)
      have h8 : 0 ≤ 8 / (3 * μ) := by positivity
      calc 101 * a ^ 2 * ∫ x : ℝ, (x / (x ^ 2 + μ ^ 2)) ^ 2
          ≤ 101 * a ^ 2 * (8 / (3 * μ)) := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ ≤ 101 * (7.32 * κ) ^ 2 * (8 / (3 * μ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h8
    · rw [hμd]; nlinarith [sq_nonneg κ]
  have hQ2 : 1 / (4 * Real.pi) * ∫ x : ℝ, ‖((gR x : ℝ) : ℂ)‖ ^ 2 ≤ (5.07 * κ) ^ 2 := by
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
    refine inv_four_pi_mul_le (B := 1.01 * ((1.0122 * κ) ^ 2 * 311.3)
      + 101 * (7.32 * κ) ^ 2 * (8 / (3 * μ ^ 3))) ?_ (by positivity) ?_
    · refine hle.trans (add_le_add (mul_le_mul_of_nonneg_left c1 (by norm_num)) ?_)
      have h8 : 0 ≤ 8 / (3 * μ ^ 3) := by positivity
      calc 101 * a ^ 2 * ∫ x : ℝ, ((μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2) ^ 2
          ≤ 101 * a ^ 2 * (8 / (3 * μ ^ 3)) := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ ≤ 101 * (7.32 * κ) ^ 2 * (8 / (3 * μ ^ 3)) :=
          mul_le_mul_of_nonneg_right (by linarith) h8
    · rw [hμd]; nlinarith [sq_nonneg κ]
  have hL := lamF_L1_bound_L2_odd St.hσ hdm hbm hodd hg hgc hgi (S := 9 / 4) (by norm_num)
    (by positivity : (0 : ℝ) < 2.54 * κ) (by positivity : (0 : ℝ) < 5.07 * κ) hN2 hQ2
  have hs4 : Real.sqrt (9 / 4) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [hs4] at hL
  have hLx := (lap_real_norm_le (lamF (mMu (ellF k b kp ξ₁ ζ₁ β) a μ)) x).trans hL
  have hl0 : ‖lamF (ellF k b kp ξ₁ ζ₁ β) 0‖ ≤ 1.64 * κ := (lamF_norm_le _ 0).trans hP
  have n1 : ‖I * (lamF (ellF k b kp ξ₁ ζ₁ β) 0 + (a : ℂ) * (1 / (2 * (μ : ℂ))))‖ ≤ 1.64 * κ + |a| / (2 * μ) := by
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
theorem SoftData3.kp_le_beta2 : kp ≤ 0.925 * k * β ^ 2 := by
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

/-- **Admissibility for soft glue, threshold `k/100`.**  For every crack speed between half
the sound speed and the sound speed, every pinning stiffness `0 < k_p ≤ k/100` and every
snapping stretch `r ≠ 0`, the lattice has a steady crack whose tip spring is at stretch `|r|`
and whose springs ahead of the tip are all strictly below `|r|`.  The strain emitted behind
the tip has the sign of `r` (`U 0 = -r`). -/
theorem soft_glue_admissible_sign_100 (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2)
    (hhi : m * w ^ 2 < k) {kp : ℝ} (hkp : 0 < kp) (hK : 100 * kp ≤ k) {r : ℝ} (hr : r ≠ 0) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 ∧
        Admissible |r| U ∧ 0 < ε * r := by
  have kd := kernelData_of_speed hk hlo hhi hkp
  obtain ⟨β, hβ, -, hroot⟩ := exists_beta hk hhi hkp
  have S : SoftData3 k (m * w ^ 2) kp (freeWavenumber k m w) (bondedWavenumber k m kp w) β :=
    ⟨kd, hβ, hroot, hlo, hK⟩
  obtain ⟨σ₀, c, St⟩ := S.weakData.exists_strip
  obtain ⟨σ, B, Lm, WH⟩ := St.whData
  have hκ := S.kappa_le2 hK
  have hkβ := S.kp_le_beta2 hK
  have h1 := S.lap_le2 hK St
  have h2 : ∀ x : ℝ, ‖(x : ℂ) * lap (lamF (ellF k (m * w ^ 2) kp (freeWavenumber k m w)
      (bondedWavenumber k m kp w) β)) x‖ ≤ 15 / 16 * β := by
    intro x
    refine (S.mul_lap_le2 hK St x).trans ?_
    obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = kp / k := ⟨_, rfl⟩
    have hκ0 : 0 < κ := by rw [hκd]; positivity
    have hκβ : κ ≤ 0.925 * β ^ 2 := by rw [hκd, div_le_iff₀ hk]; linarith
    rw [← hκd] at hκ ⊢
    by_contra hcon
    push Not at hcon
    have h3 : (15 / 16 * β) ^ 2 < (8.85 * κ) ^ 2 := by
      have : 0 < 15 / 16 * β := by positivity
      nlinarith
    have h4 : κ * κ ≤ κ * (1 / 100) := mul_le_mul_of_nonneg_left hκ hκ0.le
    nlinarith
  have hre := St.Up_re2 h1 h2
  exact WH.admissible_of_Up_sign hβ (fun x => (hre x).1) (fun x => (hre x).2) hr

/-- The same without the sign statement. -/
theorem soft_glue_admissible_100 (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    {kp : ℝ} (hkp : 0 < kp) (hK : 100 * kp ≤ k) {r : ℝ} (hr : r ≠ 0) :
    ∃ (ε c₀ A φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ C δ U U1 U2 ∧
        Admissible |r| U := by
  obtain ⟨ε, c₀, A, φ, C, δ, U, U1, U2, h1, h2, -⟩ :=
    soft_glue_admissible_sign_100 (k := k) (m := m) (w := w) hk hlo hhi hkp hK hr
  exact ⟨ε, c₀, A, φ, C, δ, U, U1, U2, h1, h2⟩

open Classical in
/-- **The steady crack of the snapping lattice, for soft glue.**  For `0 < k_p ≤ k/100` and
`r ≠ 0` there is a travelling wave `u_x(t) = U(x - w t)` that solves Newton's equations of
the chain whose substrate springs snap irreversibly at stretch `|r|`, and its energy release
per bond is the explicit lattice resistance. -/
theorem soft_glue_snapping_crack_100 (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2)
    (hhi : m * w ^ 2 < k) (hw : 0 < w) {kp : ℝ} (hkp : 0 < kp) (hK : 100 * kp ≤ k)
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
    soft_glue_admissible_100 (k := k) (m := m) (w := w) hk hlo hhi hkp hK hr
  exact ⟨ε, c₀, A, φ, C, δ, U, U1, U2, sol, adm,
    lattice_resistance_explicit hk hlo hhi hkp sol,
    fun x t hne => sol.crack.snapping_solution adm hw x t hne⟩

/-- **For soft glue every steady crack is admissible.**  For `0 < k_p ≤ k/100`, any steady
crack with tip stretch `r ≠ 0` (exponential decay ahead, one-wave wake behind) has all
springs ahead of the tip strictly below the snapping stretch. -/
theorem soft_glue_all_admissible_100 (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2)
    (hhi : m * w ^ 2 < k) {kp : ℝ} (hkp : 0 < kp) (hK : 100 * kp ≤ k) {r : ℝ} (hr : r ≠ 0)
    {ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) : Admissible |r| U := by
  obtain ⟨ε', c₀', A', φ', C', δ', V, V1, V2, hV, hA⟩ :=
    soft_glue_admissible_100 (k := k) (m := m) (w := w) hk hlo hhi hkp hK hr
  rw [steady_crack_unique hk hlo hhi hkp h hV]
  exact hA

end headline

end LatticeFracture

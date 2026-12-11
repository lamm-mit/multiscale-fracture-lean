/-
# Sharp bounds of the plus factor of the tip kernel for glue `k/10`

`|ℓ₊| ≤ 0.0233` on the closed upper half plane and `|x ℓ₊(x)| ≤ 0.098` on the real axis
(instead of `0.079` and `0.288`), from the sharp norms of `SupNormsSharp`.  Same proofs as
`SupKData.lap_le` and `SupKData.mul_lap_le` with the new constants.
-/
import LatticeFracture.WienerHopf.SupAhead
import LatticeFracture.WienerHopf.SupNormsSharp

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β : ℝ}

section sup

variable (S : SupKData k b kp ξ₁ ζ₁ β)
include S

/-- **Explicit bound for the plus part of the logarithm of the reduced kernel**, on the closed
upper half plane. -/
theorem SupKData.lap_le_sharp {ξ : ℂ} (h : 0 ≤ ξ.im) :
    ‖lap (lamF (wS k b kp ξ₁ ζ₁ β)) ξ‖ ≤ 0.0233 := by
  obtain ⟨σ, K, hσ, -, -, hst⟩ := S.strip
  have hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ (wS k b kp ξ₁ ζ₁ β) ξ :=
    fun ξ h => (hst ξ h).2.1
  have hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖wS k b kp ξ₁ ζ₁ β ξ‖ ≤ K / (1 + ξ.re ^ 2) :=
    fun ξ h => (hst ξ h).2.2.1
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => wS k b kp ξ₁ ζ₁ β (x : ℂ))
      ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) x := by
    intro x
    have e : (fun x : ℝ => wS k b kp ξ₁ ζ₁ β (x : ℂ))
        = fun x : ℝ => ((ellR k kp ξ₁ ζ₁ β x : ℝ) : ℂ) := funext S.wS_real
    rw [e]; exact (S.ellR_hasDerivAt x).ofReal_comp
  have hgc : Continuous fun x : ℝ => ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) :=
    continuous_ofReal.comp S.ellR1_continuous
  have hgi : Integrable fun x : ℝ => ((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ) :=
    S.ellR1_integrable.ofReal
  have e1 : (fun x : ℝ => ‖wS k b kp ξ₁ ζ₁ β (x : ℂ)‖) = fun x => |ellR k kp ξ₁ ζ₁ β x| := by
    funext x; rw [S.wS_real, Complex.norm_real, Real.norm_eq_abs]
  have e2 : (fun x : ℝ => ‖((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ)‖ ^ 2)
      = fun x => ellR1 k kp ξ₁ ζ₁ β x ^ 2 := by
    funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hP : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖wS k b kp ξ₁ ζ₁ β (x : ℂ)‖ ≤ 0.02286 := by
    rw [e1]; exact inv_two_pi_mul_le S.norm_A1s.2 (by norm_num) (by norm_num)
  have hQ2 : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖((ellR1 k kp ξ₁ ζ₁ β x : ℝ) : ℂ)‖ ^ 2
      ≤ (0.009 : ℝ) ^ 2 := by
    rw [e2]; exact inv_two_pi_mul_le S.norm_A2s.2 (by norm_num) (by norm_num)
  obtain ⟨hi, hle⟩ := lamF_L1_bound hσ hd hb hg hgc hgi (S := 9 / 25) (by norm_num)
    (by norm_num : (0 : ℝ) < 0.009) hP hQ2
  have hs : Real.sqrt (9 / 25) = 3 / 5 := by
    rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [hs] at hle
  refine (lap_upper_norm_le hi h).trans (hle.trans ?_)
  norm_num

set_option maxHeartbeats 3200000 in
/-- `x ℓ₊(x)` is at most `0.098` on the real axis. -/
theorem SupKData.mul_lap_le_sharp (x : ℝ) :
    ‖(x : ℂ) * lap (lamF (wS k b kp ξ₁ ζ₁ β)) x‖ ≤ 0.098 := by
  obtain ⟨σ, K, K₂, hσ, hσh, hσβ, hst⟩ := S.strip2
  have hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ (wS k b kp ξ₁ ζ₁ β) ξ :=
    fun ξ h => (hst ξ h).2.1
  have hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖wS k b kp ξ₁ ζ₁ β ξ‖ ≤ K / (1 + ξ.re ^ 2) :=
    fun ξ h => (hst ξ h).2.2.1
  have hP : 1 / (2 * Real.pi) * ∫ x : ℝ, ‖wS k b kp ξ₁ ζ₁ β (x : ℂ)‖ ≤ 0.02286 := by
    have e1 : (fun x : ℝ => ‖wS k b kp ξ₁ ζ₁ β (x : ℂ)‖) = fun x => |ellR k kp ξ₁ ζ₁ β x| := by
      funext x; rw [S.wS_real, Complex.norm_real, Real.norm_eq_abs]
    rw [e1]; exact inv_two_pi_mul_le S.norm_A1s.2 (by norm_num) (by norm_num)
  have hk := S.kd.hk
  have hkp := S.kd.hkp
  obtain ⟨i1, b1⟩ := S.norm_B1s
  obtain ⟨j1, c1⟩ := S.norm_B2s
  have haA := S.aCoef_abs
  obtain ⟨μ, hμd⟩ : ∃ μ : ℝ, μ = 1000000 := ⟨_, rfl⟩
  have hμ1 : (1 : ℝ) ≤ μ := by rw [hμd]; norm_num
  have hμ0 : 0 < μ := by linarith
  have hdm := mMu_diff_gen (a := aCoef b kp ξ₁ ζ₁ β) hσh hμ1 hd
  have hbm := mMu_bdd_gen (ℓ := wS k b kp ξ₁ ζ₁ β) hσh hμ1 (fun ξ h => (hst ξ h).2.2.2.2)
  have key := mul_lap_identity hσ hσh hμ1 hd hb hdm hbm x
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = aCoef b kp ξ₁ ζ₁ β := ⟨_, rfl⟩
  rw [← ha] at hdm hbm key haA
  obtain ⟨mR, hmRd⟩ : ∃ mR : ℝ → ℝ,
      mR = fun x => x * ellR k kp ξ₁ ζ₁ β x + a * (x / (x ^ 2 + μ ^ 2)) := ⟨_, rfl⟩
  obtain ⟨gR, hgRd⟩ : ∃ gR : ℝ → ℝ, gR = fun x => (ellR k kp ξ₁ ζ₁ β x + x * ellR1 k kp ξ₁ ζ₁ β x)
      + a * ((μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2) := ⟨_, rfl⟩
  have hne : ∀ x : ℝ, x ^ 2 + μ ^ 2 ≠ 0 := fun x => by positivity
  have hmR : ∀ x : ℝ, mMu (wS k b kp ξ₁ ζ₁ β) a μ (x : ℂ) = ((mR x : ℝ) : ℂ) := by
    intro x
    unfold mMu
    rw [S.wS_real, hmRd]
    push_cast
    ring
  have hderR : ∀ x, HasDerivAt mR (gR x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x * ellR k kp ξ₁ ζ₁ β x) (1 * ellR k kp ξ₁ ζ₁ β x + x * ellR1 k kp ξ₁ ζ₁ β x) x :=
      (hasDerivAt_id' x).fun_mul (S.ellR_hasDerivAt x)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 + μ ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (μ ^ 2)
    have h3 : HasDerivAt (fun x : ℝ => x / (x ^ 2 + μ ^ 2))
        ((1 * (x ^ 2 + μ ^ 2) - x * (2 * x)) / (x ^ 2 + μ ^ 2) ^ 2) x :=
      (hasDerivAt_id' x).fun_div h2 (hne x)
    have h4 := h1.fun_add (h3.const_mul a)
    rw [hmRd, hgRd]
    refine h4.congr_deriv ?_
    ring
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => mMu (wS k b kp ξ₁ ζ₁ β) a μ (x : ℂ)) ((gR x : ℝ) : ℂ) x := by
    intro x
    have e : (fun x : ℝ => mMu (wS k b kp ξ₁ ζ₁ β) a μ (x : ℂ)) = fun x : ℝ => ((mR x : ℝ) : ℂ) :=
      funext hmR
    rw [e]; exact (hderR x).ofReal_comp
  have hodd : ∀ x : ℝ, mMu (wS k b kp ξ₁ ζ₁ β) a μ (-(x : ℂ)) = -mMu (wS k b kp ξ₁ ζ₁ β) a μ x := by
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
    exact ((S.ellR_continuous).add (continuous_id.mul (S.ellR1_continuous))).add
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
    exact ((S.ellR_integrable).add (S.mul_ellR1_integrable)).add (hli.const_mul a)
  have hgi : Integrable fun x : ℝ => ((gR x : ℝ) : ℂ) := hgRi.ofReal
  have ha2 : a ^ 2 ≤ (0.2444 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [neg_le_of_abs_le haA]) (le_of_abs_le haA)
  have hN2 : 1 / (4 * Real.pi) * ∫ x : ℝ, ‖mMu (wS k b kp ξ₁ ζ₁ β) a μ (x : ℂ)‖ ^ 2 ≤ (0.0386 : ℝ) ^ 2 := by
    have e : (fun x : ℝ => ‖mMu (wS k b kp ξ₁ ζ₁ β) a μ (x : ℂ)‖ ^ 2) = fun x => mR x ^ 2 := by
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
    refine inv_four_pi_mul_le (B := 1.01 * 0.0185
      + 101 * (0.2444 : ℝ) ^ 2 * (8 / (3 * μ))) ?_ (by positivity) ?_
    · refine hle.trans (add_le_add (mul_le_mul_of_nonneg_left b1 (by norm_num)) ?_)
      have h8 : 0 ≤ 8 / (3 * μ) := by positivity
      calc 101 * a ^ 2 * ∫ x : ℝ, (x / (x ^ 2 + μ ^ 2)) ^ 2
          ≤ 101 * a ^ 2 * (8 / (3 * μ)) := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ ≤ 101 * (0.2444 : ℝ) ^ 2 * (8 / (3 * μ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h8
    · rw [hμd]; norm_num
  have hQ2 : 1 / (4 * Real.pi) * ∫ x : ℝ, ‖((gR x : ℝ) : ℂ)‖ ^ 2 ≤ (0.03652 : ℝ) ^ 2 := by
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
    refine inv_four_pi_mul_le (B := 1.01 * 0.01658
      + 101 * (0.2444 : ℝ) ^ 2 * (8 / (3 * μ ^ 3))) ?_ (by positivity) ?_
    · refine hle.trans (add_le_add (mul_le_mul_of_nonneg_left c1 (by norm_num)) ?_)
      have h8 : 0 ≤ 8 / (3 * μ ^ 3) := by positivity
      calc 101 * a ^ 2 * ∫ x : ℝ, ((μ ^ 2 - x ^ 2) / (x ^ 2 + μ ^ 2) ^ 2) ^ 2
          ≤ 101 * a ^ 2 * (8 / (3 * μ ^ 3)) := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ ≤ 101 * (0.2444 : ℝ) ^ 2 * (8 / (3 * μ ^ 3)) :=
          mul_le_mul_of_nonneg_right (by linarith) h8
    · rw [hμd]; norm_num
  have hL := lamF_L1_bound_L2_odd hσ hdm hbm hodd hg hgc hgi (S := 1) (by norm_num)
    (by norm_num : (0 : ℝ) < 0.0386) (by norm_num : (0 : ℝ) < 0.03652) hN2 hQ2
  rw [Real.sqrt_one] at hL
  have hLx := (lap_real_norm_le (lamF (mMu (wS k b kp ξ₁ ζ₁ β) a μ)) x).trans hL
  have hl0 : ‖lamF (wS k b kp ξ₁ ζ₁ β) 0‖ ≤ 0.02286 := (lamF_norm_le _ 0).trans hP
  have n1 : ‖I * (lamF (wS k b kp ξ₁ ζ₁ β) 0 + (a : ℂ) * (1 / (2 * (μ : ℂ))))‖ ≤ 0.02286 + |a| / (2 * μ) := by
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
  have hamu : |a| / (2 * μ) ≤ 0.000001 := by
    rw [div_le_iff₀ (by positivity), hμd]; nlinarith
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  linarith [n1, n3, hLx]

end sup

end LatticeFracture

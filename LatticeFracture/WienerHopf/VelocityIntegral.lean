/-
Integration of the real-axis bounds on the remainder of the velocity transform.
-/
import LatticeFracture.WienerHopf.VelocityBound

open Complex MeasureTheory Set Filter Topology

namespace LatticeFracture

/-! ### Three elementary integrals -/

/-- The inverse square root singularity, to the right of the singular point. -/
theorem sing_right (p : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x : ℝ => (Real.sqrt |x - p|)⁻¹) (Ioc p (p + R)) ∧
      ∫ x in Ioc p (p + R), (Real.sqrt |x - p|)⁻¹ = 2 * Real.sqrt R := by
  have hab : p ≤ p + R := by linarith
  have hc : ContinuousOn (fun x : ℝ => 2 * Real.sqrt (x - p)) (Icc p (p + R)) := by fun_prop
  have hd : ∀ x ∈ Ioo p (p + R),
      HasDerivAt (fun x : ℝ => 2 * Real.sqrt (x - p)) ((Real.sqrt |x - p|)⁻¹) x := by
    intro x hx
    have h0 : 0 < x - p := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ => x - p) 1 x := (hasDerivAt_id' x).sub_const p
    have h2 := (h1.sqrt h0.ne').const_mul 2
    refine h2.congr_deriv ?_
    rw [abs_of_pos h0]
    have : 0 < Real.sqrt (x - p) := Real.sqrt_pos.mpr h0
    field_simp
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun x _ => by positivity)
  refine ⟨hi, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi)
  rw [intervalIntegral.integral_of_le hab] at h
  rw [h]; simp

/-- The inverse square root singularity, to the left of the singular point. -/
theorem sing_left (p : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x : ℝ => (Real.sqrt |x - p|)⁻¹) (Ioc (p - R) p) ∧
      ∫ x in Ioc (p - R) p, (Real.sqrt |x - p|)⁻¹ = 2 * Real.sqrt R := by
  have hab : p - R ≤ p := by linarith
  have hc : ContinuousOn (fun x : ℝ => -(2 * Real.sqrt (p - x))) (Icc (p - R) p) := by fun_prop
  have hd : ∀ x ∈ Ioo (p - R) p,
      HasDerivAt (fun x : ℝ => -(2 * Real.sqrt (p - x))) ((Real.sqrt |x - p|)⁻¹) x := by
    intro x hx
    have h0 : 0 < p - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun x : ℝ => p - x) (-1) x := (hasDerivAt_id' x).const_sub p
    have h2 := ((h1.sqrt h0.ne').const_mul 2).neg
    refine h2.congr_deriv ?_
    rw [abs_sub_comm, abs_of_pos h0]
    have : 0 < Real.sqrt (p - x) := Real.sqrt_pos.mpr h0
    field_simp
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun x _ => by positivity)
  refine ⟨hi, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi)
  rw [intervalIntegral.integral_of_le hab] at h
  rw [h]; simp

/-- The inverse square root singularity at a point `|p| ≤ 4`, over the central zone. -/
theorem sing_int {p : ℝ} (hp : |p| ≤ 4) :
    IntegrableOn (fun x : ℝ => (Real.sqrt |x - p|)⁻¹) (Icc (-(9 / 2)) (9 / 2)) ∧
      ∫ x in Icc (-(9 / 2) : ℝ) (9 / 2), (Real.sqrt |x - p|)⁻¹ ≤ 12 := by
  obtain ⟨i1, e1⟩ := sing_left p (R := 9) (by norm_num)
  obtain ⟨i2, e2⟩ := sing_right p (R := 9) (by norm_num)
  have hu : Ioc (p - 9) p ∪ Ioc p (p + 9) = Ioc (p - 9) (p + 9) :=
    Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  have hI : IntegrableOn (fun x : ℝ => (Real.sqrt |x - p|)⁻¹) (Ioc (p - 9) (p + 9)) := by
    rw [← hu]; exact i1.union i2
  have hsub : Icc (-(9 / 2) : ℝ) (9 / 2) ⊆ Ioc (p - 9) (p + 9) := by
    intro x hx
    have := abs_le.mp hp
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨hI.mono_set hsub, ?_⟩
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  calc ∫ x in Icc (-(9 / 2) : ℝ) (9 / 2), (Real.sqrt |x - p|)⁻¹
      ≤ ∫ x in Ioc (p - 9) (p + 9), (Real.sqrt |x - p|)⁻¹ :=
        setIntegral_mono_set hI (Eventually.of_forall fun x => by positivity)
          (Eventually.of_forall hsub)
    _ = 12 := by
        rw [← hu, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i1 i2, e1, e2, h9]
        norm_num

/-- Weight of the far zone. -/
noncomputable def farW (x : ℝ) : ℝ := if 9 / 2 < |x| then 1 / x ^ 2 else 0

theorem farW_int : Integrable farW ∧ ∫ x, farW x = 4 / 9 := by
  have he : ∀ t, farW (-t) = farW t := fun t => by unfold farW; rw [abs_neg, neg_sq]
  have i1 : IntegrableOn farW (Ioc 0 (9 / 2)) := by
    refine (integrableOn_zero).congr_fun (fun x hx => ?_) measurableSet_Ioc
    unfold farW
    rw [if_neg (by rw [abs_of_pos hx.1]; exact not_lt.mpr hx.2)]
  have e1 : ∫ x in Ioc (0 : ℝ) (9 / 2), farW x = 0 := by
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioc (fun x hx => by
      unfold farW
      rw [if_neg (by rw [abs_of_pos hx.1]; exact not_lt.mpr hx.2)])]
    simp
  have hcong : EqOn (fun x : ℝ => x ^ (-2 : ℝ)) farW (Ioi (9 / 2)) := fun x hx => by
    have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 9 / 2) hx
    beta_reduce
    unfold farW
    rw [if_pos (by rw [abs_of_pos hx0]; exact hx), rpow_neg_two_eq hx0]; simp
  have i2 : IntegrableOn farW (Ioi (9 / 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num)).congr_fun hcong
      measurableSet_Ioi
  have e2 : ∫ x in Ioi (9 / 2 : ℝ), farW x = 2 / 9 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hcong,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num)]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have hu : Ioc (0 : ℝ) (9 / 2) ∪ Ioi (9 / 2) = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
  have i0 : IntegrableOn farW (Ioi 0) := by rw [← hu]; exact i1.union i2
  obtain ⟨hi, e⟩ := integrable_of_even he i0
  refine ⟨hi, ?_⟩
  rw [e, ← hu, setIntegral_union (by
    rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_le.mpr hx')) measurableSet_Ioi i1 i2,
    e1, e2]
  norm_num

theorem lorentz_shift (p : ℝ) :
    Integrable (fun x : ℝ => (1 + (x - p) ^ 2)⁻¹) ∧ ∫ x : ℝ, (1 + (x - p) ^ 2)⁻¹ = Real.pi := by
  refine ⟨integrable_inv_one_add_sq.comp_sub_right p, ?_⟩
  rw [integral_sub_right_eq_self (fun x : ℝ => (1 + x ^ 2)⁻¹) p, integral_univ_inv_one_add_sq]

section data

variable {k b kp ξ₁ β Hc Pm P1 : ℝ} {Lp : ℂ → ℂ} {L : ℝ → ℂ} {P : ℝ → ℝ}
  (D : RealAxisData k b kp ξ₁ β Hc Pm P1 Lp L P)
include D

set_option maxHeartbeats 1600000 in
/-- **Explicit bound on the integral of the remainder over the real axis.** -/
theorem RealAxisData.rem_integral_le {ζ₁ σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) :
    ∫ x : ℝ, ‖RemF k b kp ξ₁ Lp β (x : ℂ)‖
      ≤ 12 * (1 / ξ₁ ^ 2 * (kp * (2 * Hc / Pm))
              + 1 / ξ₁ ^ 2 * (kp * Real.exp (1 / 2) * Real.sqrt β / (Pm * ξ₁)))
        + 24 * (1 / (2 * ξ₁ ^ 2) * (kp * Real.exp (1 / 2) * (2 * Hc / Pm)))
        + 9 * (1 / ξ₁ ^ 2 * (kp * β * P1 / (Pm * P 0))
              + 1 / ξ₁ ^ 2 * (kp * β * Real.exp (1 / 2) * (8.5 * P1 / (Pm ^ 2 * ξ₁))
                  + kp * β * Real.exp (1 / 2) / (ξ₁ * Pm)))
        + 4 / 9 * (kp * β * Real.exp (1 / 2) * 20 / k
              + ‖Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)‖ * β / ξ₁ ^ 2)
        + Real.pi * (1.12 / ξ₁ ^ 2 * ‖Qf k b kp ξ₁ Lp (ξ₁ : ℂ)‖
              + 1.12 / ξ₁ ^ 2 * ‖Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ)‖) := by
  have hkp := D.hkp; have hβ := D.hβ; have hPm := D.hPm; have hHc := D.hHc; have hP1 := D.hP1
  have hξ := D.hξ; have hξ4 := D.hξ4; have hk := D.hk
  have hP0 := D.P_pos (x := 0) (by norm_num)
  have hπ := Real.pi_pos
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (1 / 2) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  rw [← he]
  obtain ⟨a₀, ha₀⟩ : ∃ a : ℝ, a = 1 / ξ₁ ^ 2 * (kp * (2 * Hc / Pm))
      + 1 / ξ₁ ^ 2 * (kp * e * Real.sqrt β / (Pm * ξ₁)) := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a : ℝ, a = 1 / (2 * ξ₁ ^ 2) * (kp * e * (2 * Hc / Pm)) := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a : ℝ, a = 1 / ξ₁ ^ 2 * (kp * β * P1 / (Pm * P 0))
      + 1 / ξ₁ ^ 2 * (kp * β * e * (8.5 * P1 / (Pm ^ 2 * ξ₁)) + kp * β * e / (ξ₁ * Pm)) :=
    ⟨_, rfl⟩
  obtain ⟨c₄, hc₄⟩ : ∃ c : ℝ, c = kp * β * e * 20 / k
      + ‖Qf k b kp ξ₁ Lp ((0 : ℝ) : ℂ)‖ * β / ξ₁ ^ 2 := ⟨_, rfl⟩
  obtain ⟨c₅, hc₅⟩ : ∃ c : ℝ, c = 1.12 / ξ₁ ^ 2 * ‖Qf k b kp ξ₁ Lp (ξ₁ : ℂ)‖ := ⟨_, rfl⟩
  obtain ⟨c₆, hc₆⟩ : ∃ c : ℝ, c = 1.12 / ξ₁ ^ 2 * ‖Qf k b kp ξ₁ Lp ((-ξ₁ : ℝ) : ℂ)‖ :=
    ⟨_, rfl⟩
  rw [← ha₀, ← ha₁, ← ha₃, ← hc₄, ← hc₅, ← hc₆]
  have ha₀0 : 0 ≤ a₀ := by rw [ha₀]; positivity
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have ha₃0 : 0 ≤ a₃ := by rw [ha₃]; positivity
  have hc₄0 : 0 ≤ c₄ := by rw [hc₄]; positivity
  have hc₅0 : 0 ≤ c₅ := by rw [hc₅]; positivity
  have hc₆0 : 0 ≤ c₆ := by rw [hc₆]; positivity
  obtain ⟨F₁, hF₁⟩ : ∃ F : ℝ → ℝ, F = fun x => a₀ * (Real.sqrt |x - 0|)⁻¹
      + a₁ * (Real.sqrt |x - ξ₁|)⁻¹ + a₁ * (Real.sqrt |x - -ξ₁|)⁻¹ + a₃ := ⟨_, rfl⟩
  obtain ⟨s0, b0⟩ := sing_int (p := 0) (by norm_num)
  obtain ⟨s1, b1⟩ := sing_int (p := ξ₁) (by rw [abs_of_pos hξ]; exact hξ4)
  obtain ⟨s2, b2⟩ := sing_int (p := -ξ₁) (by rw [abs_neg, abs_of_pos hξ]; exact hξ4)
  have hconst : IntegrableOn (fun _ : ℝ => a₃) (Icc (-(9 / 2)) (9 / 2)) :=
    integrableOn_const (by simp)
  have j0 : IntegrableOn (fun x : ℝ => a₀ * (Real.sqrt |x - 0|)⁻¹) (Icc (-(9 / 2)) (9 / 2)) :=
    s0.const_mul a₀
  have j1 : IntegrableOn (fun x : ℝ => a₁ * (Real.sqrt |x - ξ₁|)⁻¹) (Icc (-(9 / 2)) (9 / 2)) :=
    s1.const_mul a₁
  have j2 : IntegrableOn (fun x : ℝ => a₁ * (Real.sqrt |x - -ξ₁|)⁻¹) (Icc (-(9 / 2)) (9 / 2)) :=
    s2.const_mul a₁
  have j01 : IntegrableOn (fun x : ℝ => a₀ * (Real.sqrt |x - 0|)⁻¹
      + a₁ * (Real.sqrt |x - ξ₁|)⁻¹) (Icc (-(9 / 2)) (9 / 2)) := j0.add j1
  have j012 : IntegrableOn (fun x : ℝ => a₀ * (Real.sqrt |x - 0|)⁻¹
      + a₁ * (Real.sqrt |x - ξ₁|)⁻¹ + a₁ * (Real.sqrt |x - -ξ₁|)⁻¹) (Icc (-(9 / 2)) (9 / 2)) :=
    j01.add j2
  have hF₁i : IntegrableOn F₁ (Icc (-(9 / 2)) (9 / 2)) := by
    rw [hF₁]
    exact j012.add hconst
  have hF₁int : ∫ x in Icc (-(9 / 2) : ℝ) (9 / 2), F₁ x ≤ 12 * a₀ + 24 * a₁ + 9 * a₃ := by
    rw [hF₁]
    beta_reduce
    rw [integral_add j012 hconst, integral_add j01 j2, integral_add j0 j1, integral_const_mul,
      integral_const_mul, integral_const_mul, setIntegral_const]
    have hv : volume.real (Icc (-(9 / 2) : ℝ) (9 / 2)) = 9 := by
      rw [Real.volume_real_Icc]; norm_num
    rw [hv, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left b0 ha₀0, mul_le_mul_of_nonneg_left b1 ha₁0,
      mul_le_mul_of_nonneg_left b2 ha₁0]
  obtain ⟨fi, fe⟩ := farW_int
  obtain ⟨l1, m1⟩ := lorentz_shift ξ₁
  obtain ⟨l2, m2⟩ := lorentz_shift (-ξ₁)
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun x => (Icc (-(9 / 2) : ℝ) (9 / 2)).indicator F₁ x
      + c₄ * farW x + c₅ * (1 + (x - ξ₁) ^ 2)⁻¹ + c₆ * (1 + (x - -ξ₁) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hInd : Integrable ((Icc (-(9 / 2) : ℝ) (9 / 2)).indicator F₁) :=
    hF₁i.integrable_indicator measurableSet_Icc
  have g1 : Integrable (fun x : ℝ => c₄ * farW x) := fi.const_mul c₄
  have g2 : Integrable (fun x : ℝ => c₅ * (1 + (x - ξ₁) ^ 2)⁻¹) := l1.const_mul c₅
  have g3 : Integrable (fun x : ℝ => c₆ * (1 + (x - -ξ₁) ^ 2)⁻¹) := l2.const_mul c₆
  have g01 : Integrable (fun x : ℝ => (Icc (-(9 / 2) : ℝ) (9 / 2)).indicator F₁ x
      + c₄ * farW x) := hInd.add g1
  have g012 : Integrable (fun x : ℝ => (Icc (-(9 / 2) : ℝ) (9 / 2)).indicator F₁ x
      + c₄ * farW x + c₅ * (1 + (x - ξ₁) ^ 2)⁻¹) := g01.add g2
  have hGi : Integrable G := by
    rw [hG]
    exact g012.add g3
  have hGint : ∫ x, G x = (∫ x in Icc (-(9 / 2) : ℝ) (9 / 2), F₁ x) + c₄ * (4 / 9)
      + c₅ * Real.pi + c₆ * Real.pi := by
    rw [hG]
    beta_reduce
    rw [integral_add g012 g3, integral_add g01 g2,
      integral_add hInd g1, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_indicator measurableSet_Icc, fe, m1, m2]
  have hF₁0 : ∀ x, 0 ≤ F₁ x := fun x => by rw [hF₁]; positivity
  have hfar0 : ∀ x, 0 ≤ farW x := fun x => by unfold farW; split_ifs <;> positivity
  have hae : ∀ᵐ x : ℝ, x ∉ ({0, ξ₁, -ξ₁} : Set ℝ) :=
    (Set.toFinite ({0, ξ₁, -ξ₁} : Set ℝ)).countable.ae_notMem volume
  have hpt : ∀ᵐ x : ℝ, ‖RemF k b kp ξ₁ Lp β (x : ℂ)‖ ≤ G x := by
    filter_upwards [hae] with x hx
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
    obtain ⟨hx0, hx1, hx2⟩ := hx
    rw [hG]
    beta_reduce
    rcases le_or_gt |x| (9 / 2) with h | h
    · have hmem : x ∈ Icc (-(9 / 2) : ℝ) (9 / 2) := abs_le.mp h
      rw [indicator_of_mem hmem]
      have d0 := D.D0_le hx0 h
      have d1 := D.Dp_le (p := ξ₁) (abs_of_pos hξ) hx1 hx0 h
      have d2 := D.Dp_le (p := -ξ₁) (by rw [abs_neg, abs_of_pos hξ]) hx2 hx0 h
      rw [← he] at d1 d2
      have hξ2 : ‖(ξ₁ : ℂ) ^ 2‖ = ξ₁ ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hξ.le]
      have n1 : ‖RemF k b kp ξ₁ Lp β (x : ℂ)‖
          ≤ 1 / ξ₁ ^ 2 * ‖DpF k b kp ξ₁ Lp β 0 (x : ℂ)‖
            + 1 / (2 * ξ₁ ^ 2) * (‖DpF k b kp ξ₁ Lp 1 ξ₁ (x : ℂ)‖
              + ‖DpF k b kp ξ₁ Lp 1 (-ξ₁) (x : ℂ)‖) := by
        unfold RemF
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
        · rw [norm_mul, norm_neg, norm_div, norm_one, hξ2]
        · rw [norm_mul, norm_div, norm_one, norm_mul, hξ2]
          simp only [Complex.norm_ofNat]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      have n2 := add_le_add (mul_le_mul_of_nonneg_left d0 (by positivity : (0 : ℝ) ≤ 1 / ξ₁ ^ 2))
        (mul_le_mul_of_nonneg_left (add_le_add d1 d2)
          (by positivity : (0 : ℝ) ≤ 1 / (2 * ξ₁ ^ 2)))
      have e1 : 1 / ξ₁ ^ 2 * (kp * (2 * Hc / (Pm * Real.sqrt |x|)) + kp * β * P1 / (Pm * P 0))
          + 1 / (2 * ξ₁ ^ 2) * (kp * e * (2 * Hc / (Pm * Real.sqrt |x - ξ₁|))
            + kp * e * (Real.sqrt β / Real.sqrt |x|) / (Pm * ξ₁)
            + kp * β * e * (8.5 * P1 / (Pm ^ 2 * ξ₁)) + kp * β * e / (ξ₁ * Pm)
            + (kp * e * (2 * Hc / (Pm * Real.sqrt |x - -ξ₁|))
            + kp * e * (Real.sqrt β / Real.sqrt |x|) / (Pm * ξ₁)
            + kp * β * e * (8.5 * P1 / (Pm ^ 2 * ξ₁)) + kp * β * e / (ξ₁ * Pm))) = F₁ x := by
        rw [hF₁, ha₀, ha₁, ha₃]; beta_reduce; rw [sub_zero]; ring
      rw [e1] at n2
      have r1 : 0 ≤ c₄ * farW x := mul_nonneg hc₄0 (hfar0 x)
      have r2 : 0 ≤ c₅ * (1 + (x - ξ₁) ^ 2)⁻¹ := by positivity
      have r3 : 0 ≤ c₆ * (1 + (x - -ξ₁) ^ 2)⁻¹ := by positivity
      linarith
    · have hnm : x ∉ Icc (-(9 / 2) : ℝ) (9 / 2) := fun hm => absurd (abs_le.mpr hm) (not_le.mpr h)
      rw [indicator_of_notMem hnm, zero_add]
      have hf := D.far_le W h
      rw [← he, ← hc₄, ← hc₅, ← hc₆] at hf
      unfold farW
      rw [if_pos h]
      refine hf.trans (le_of_eq ?_)
      ring
  calc ∫ x : ℝ, ‖RemF k b kp ξ₁ Lp β (x : ℂ)‖ ≤ ∫ x, G x :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hGi hpt
    _ = (∫ x in Icc (-(9 / 2) : ℝ) (9 / 2), F₁ x) + c₄ * (4 / 9) + c₅ * Real.pi + c₆ * Real.pi :=
        hGint
    _ ≤ 12 * a₀ + 24 * a₁ + 9 * a₃ + 4 / 9 * c₄ + Real.pi * (c₅ + c₆) := by linarith

end data

end LatticeFracture

/-
Hölder continuity (exponent 1/2) of a one-sided transform on the real axis, from a weighted
`L²` bound on its density.  Used for the explicit bound on the velocity profile of the crack.
-/
import LatticeFracture.WienerHopf.SoftAdmissible

open Complex MeasureTheory Set Filter Topology

namespace LatticeFracture

theorem norm_cexp_sub_le_min (x y s : ℝ) (hs : 0 ≤ s) :
    ‖cexp (I * x * s) - cexp (I * y * s)‖ ^ 2 ≤ 8 * (x - y) ^ 2 * s ^ 2 / (1 + ((x - y) * s) ^ 2) := by
  have e : cexp (I * x * s) - cexp (I * y * s) = cexp (I * y * s) * (cexp (I * ((x - y) * s : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  have n1 : ‖cexp (I * y * s)‖ = 1 := by
    have : I * y * s = ((y * s : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have n2 : ‖cexp (I * ((x - y) * s : ℝ)) - 1‖ ≤ |(x - y) * s| := by
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := (x - y) * s)
  have n3 : ‖cexp (I * ((x - y) * s : ℝ)) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have : I * (((x - y) * s : ℝ) : ℂ) = (((x - y) * s : ℝ) : ℂ) * I := by ring
    rw [this, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [e, norm_mul, n1, one_mul]
  set w := ‖cexp (I * ((x - y) * s : ℝ)) - 1‖
  set t := |(x - y) * s| with ht
  have hw : 0 ≤ w := norm_nonneg _
  have ht0 : 0 ≤ t := abs_nonneg _
  have e2 : (x - y) ^ 2 * s ^ 2 = t ^ 2 := by rw [ht, sq_abs]; ring
  have e3 : ((x - y) * s) ^ 2 = t ^ 2 := by rw [ht, sq_abs]
  rw [mul_assoc, e2, e3, le_div_iff₀ (by positivity)]
  by_cases h : t ≤ 2
  · have h1 : w ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hw n2 2
    have h2 : t ^ 2 ≤ 4 := by nlinarith
    have h3 : w ^ 2 * (1 + t ^ 2) ≤ t ^ 2 * (1 + t ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith [sq_nonneg t]
  · have h' : 2 < t := not_le.mp h
    have h1 : w ^ 2 ≤ 4 := by nlinarith
    have h3 : w ^ 2 * (1 + t ^ 2) ≤ 4 * (1 + t ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith [sq_nonneg t]

theorem integral_Ioi_lorentz {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun s : ℝ => (1 + (d * s) ^ 2)⁻¹) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (1 + (d * s) ^ 2)⁻¹ = Real.pi / (2 * d) := by
  constructor
  · exact ((integrable_inv_one_add_sq).comp_mul_left' hd.ne').integrableOn
  · have h := integral_comp_mul_left_Ioi (fun x : ℝ => (1 + x ^ 2)⁻¹) 0 hd
    rw [h, mul_zero, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, smul_eq_mul]
    field_simp

/-- Hölder bound for a one-sided transform on the real axis. -/
theorem lap_holder {f : ℝ → ℂ} (hf : Continuous f) (hfi : IntegrableOn f (Ioi 0)) {Q : ℝ}
    (hQ : 0 < Q) (hi : IntegrableOn (fun s => (s * ‖f s‖) ^ 2) (Ioi 0))
    (hle : ∫ s in Ioi (0 : ℝ), (s * ‖f s‖) ^ 2 ≤ Q ^ 2) (x y : ℝ) :
    ‖lap f x - lap f y‖ ≤ 2 * Real.sqrt Real.pi * Q * Real.sqrt |x - y| := by
  have hπ := Real.pi_pos
  have hmeas : ∀ z : ℝ, AEStronglyMeasurable (fun s : ℝ => f s * cexp (I * z * s))
      (volume.restrict (Ioi 0)) := fun z =>
    (hf.mul (by fun_prop)).aestronglyMeasurable
  have hint : ∀ z : ℝ, IntegrableOn (fun s : ℝ => f s * cexp (I * z * s)) (Ioi 0) := fun z => by
    refine Integrable.mono' hfi.norm (hmeas z) (Eventually.of_forall fun s => ?_)
    have : I * z * s = ((z * s : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have e : lap f x - lap f y = ∫ s in Ioi (0 : ℝ), f s * (cexp (I * x * s) - cexp (I * y * s)) := by
    unfold lap
    rw [← integral_sub (hint x) (hint y)]
    congr 1; funext s; ring
  rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h0 | hd
  · have : x = y := by
      have := abs_eq_zero.mp h0.symm; linarith
    rw [this]; simp
  set d := |x - y| with hdd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = 2 * Real.sqrt Real.pi * Real.sqrt d / Q := ⟨_, rfl⟩
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hπ
  have hθ : 0 < θ := by rw [hθd]; positivity
  obtain ⟨hL, eL⟩ := integral_Ioi_lorentz hd
  have dsq : (x - y) ^ 2 = d ^ 2 := by rw [hdd, sq_abs]
  have pt : ∀ s ∈ Ioi (0 : ℝ), ‖f s * (cexp (I * x * s) - cexp (I * y * s))‖ ≤
      θ / 2 * (s * ‖f s‖) ^ 2 + 4 * d ^ 2 / θ * (1 + (d * s) ^ 2)⁻¹ := by
    intro s hs
    have hs0 : 0 < s := hs
    have hw := norm_cexp_sub_le_min x y s hs0.le
    rw [dsq, show ((x - y) * s) ^ 2 = (d * s) ^ 2 by rw [mul_pow, dsq, mul_pow]] at hw
    set w := ‖cexp (I * x * s) - cexp (I * y * s)‖
    have hw0 : 0 ≤ w := norm_nonneg _
    rw [norm_mul]
    have hD : 0 < 1 + (d * s) ^ 2 := by positivity
    have h2 : (w / s) ^ 2 ≤ 8 * d ^ 2 * (1 + (d * s) ^ 2)⁻¹ := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc w ^ 2 ≤ 8 * d ^ 2 * s ^ 2 / (1 + (d * s) ^ 2) := hw
        _ = 8 * d ^ 2 * (1 + (d * s) ^ 2)⁻¹ * s ^ 2 := by field_simp
    have h3 : ‖f s‖ * w = (s * ‖f s‖) * (w / s) := by field_simp
    have h4 : (s * ‖f s‖) * (w / s) ≤ θ / 2 * (s * ‖f s‖) ^ 2 + (w / s) ^ 2 / (2 * θ) := by
      have := sq_nonneg (θ * (s * ‖f s‖) - w / s)
      have e4 : θ / 2 * (s * ‖f s‖) ^ 2 + (w / s) ^ 2 / (2 * θ) - (s * ‖f s‖) * (w / s)
          = (θ * (s * ‖f s‖) - w / s) ^ 2 / (2 * θ) := by field_simp; ring
      have : 0 ≤ (θ * (s * ‖f s‖) - w / s) ^ 2 / (2 * θ) := by positivity
      linarith
    rw [h3]
    refine h4.trans ?_
    have : (w / s) ^ 2 / (2 * θ) ≤ 8 * d ^ 2 * (1 + (d * s) ^ 2)⁻¹ / (2 * θ) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have e5 : 8 * d ^ 2 * (1 + (d * s) ^ 2)⁻¹ / (2 * θ) = 4 * d ^ 2 / θ * (1 + (d * s) ^ 2)⁻¹ := by
      field_simp; ring
    linarith
  have hI : IntegrableOn (fun s : ℝ => θ / 2 * (s * ‖f s‖) ^ 2 + 4 * d ^ 2 / θ * (1 + (d * s) ^ 2)⁻¹)
      (Ioi 0) := (hi.const_mul _).add (hL.const_mul _)
  rw [e]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_mono_on ?_ hI measurableSet_Ioi pt).trans ?_
  · refine Integrable.mono' hI ?_ ?_
    · exact (hf.mul (by fun_prop)).norm.aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
      rw [norm_norm]; exact pt s hs
  rw [integral_add (hi.const_mul _) (hL.const_mul _), integral_const_mul, integral_const_mul, eL]
  have h6 : θ / 2 * ∫ s in Ioi (0 : ℝ), (s * ‖f s‖) ^ 2 ≤ θ / 2 * Q ^ 2 :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  refine (add_le_add h6 le_rfl).trans (le_of_eq ?_)
  have q1 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hπ.le
  have q2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  rw [hθd]
  field_simp
  rw [q1, q2]; ring

end LatticeFracture

/-
# The free-body cut for a solution close to a multiple of a profile

`AffSol.slope_cut_profile`: the slope condition on the first stiff spacing when the solution is a
multiple `c` of a profile `Hf` right of the window up to the rest `restW` (`restP`).  The
condition only contains integrals of the profile: over the spacings `[s + 1, s + 2]`, `[s, s + 1]`,
`[ηs + 1, ηs + 2]` and, for the glue, over the part of `[s, s + 1]` ahead of the tip.
-/
import LatticeFracture.Fracture.SlopeCut
import LatticeFracture.Analytic.SysFields

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

theorem exp_neg_seven_half_le16 : exp (-(7 / 2)) ≤ 1 / 16 := by
  have h1 : (23 / 16 : ℝ) ≤ exp (7 / 16) := by linarith [add_one_le_exp (7 / 16 : ℝ)]
  have h2 : exp (7 / 2) = exp (7 / 16) ^ 8 := by
    rw [← exp_nat_mul]; norm_num
  have h3 : (16 : ℝ) ≤ exp (7 / 2) := by
    rw [h2]
    calc (16 : ℝ) ≤ (23 / 16) ^ 8 := by norm_num
      _ ≤ exp (7 / 16) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h3

/-- The rest integrated over one spacing. -/
theorem restW_integral_le {F dc u y : ℝ} (hF : 0 ≤ F) (hu : ηs + 1 + y ≤ u) :
    ∫ x in u..(u + 1), restW ηs F dc x ≤ F * (2 / 7) * exp (-(7 / 2) * y) + dc := by
  have hd : ∀ x ∈ uIcc u (u + 1),
      HasDerivAt (fun x : ℝ => -(2 / 7) * F * exp (-(7 / 2) * (x - ηs - 1)) + dc * x)
        (restW ηs F dc x) x := by
    intro x _
    have e1 : HasDerivAt (fun x : ℝ => -(7 / 2) * (x - ηs - 1)) (-(7 / 2)) x := by
      have := (((hasDerivAt_id x).sub_const ηs).sub_const 1).const_mul (-(7 / 2 : ℝ))
      simpa using this
    have e2 := e1.exp
    have e3 : HasDerivAt (fun x : ℝ => -(2 / 7) * F * exp (-(7 / 2) * (x - ηs - 1)) + dc * x)
        (-(2 / 7) * F * (exp (-(7 / 2) * (x - ηs - 1)) * (-(7 / 2))) + dc * 1) x :=
      (e2.const_mul _).add ((hasDerivAt_id x).const_mul dc)
    convert e3 using 1
    unfold restW
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (restW_continuous.intervalIntegrable _ _)]
  have a1 : exp (-(7 / 2) * (u - ηs - 1)) ≤ exp (-(7 / 2) * y) := exp_le_exp.mpr (by linarith)
  have a2 : 0 ≤ exp (-(7 / 2) * (u + 1 - ηs - 1)) := (exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left a1 hF, mul_nonneg hF a2]

theorem restW_nonneg {F dc s : ℝ} (hF : 0 ≤ F) (hdc : 0 ≤ dc) : 0 ≤ restW ηs F dc s := by
  unfold restW
  have := mul_nonneg hF (exp_pos (-(7 / 2) * (s - ηs - 1))).le
  linarith

/-- **The free-body cut for a multiple of a profile.** -/
theorem AffSol.slope_cut_profile (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k)
    (hkp : 0 ≤ kp) (hb : 0 < b) {Hf : ℝ → ℝ} (hH : Continuous Hf) {c F dc s wL : ℝ}
    (hr : restP U Hf c ηs F dc) (hdc : 0 ≤ dc)
    (h1 : ηs + 1 ≤ s) (h2 : s ≤ ηs + 2)
    (hw : ∀ t, ηs ≤ t → t ≤ ηs + 1 → wL ≤ U (t + 1) - U t)
    (hcond : k * (c * ((∫ x in (s + 1)..(s + 2), Hf x) - 2 * (∫ x in s..(s + 1), Hf x)
            + ∫ x in (ηs + 1)..(ηs + 2), Hf x) + (7 / 8 * F + 4 * dc) - (ηs + 2 - s) * wL)
        - kp * (c * (∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then Hf x else 0))
            - (2 / 7 * F + dc)) ≤ 0) :
    U1 (s + 1) - U1 s ≤ 0 := by
  obtain ⟨hF, hr2⟩ := hr
  have hc := h.cont
  have hcH : Continuous fun x => c * Hf x := continuous_const.mul hH
  have hR : Continuous (restW ηs F dc) := restW_continuous
  have e0 : exp (-(7 / 2) * (0 : ℝ)) = 1 := by simp
  have e1 : exp (-(7 / 2) * (1 : ℝ)) ≤ 1 / 16 := by
    rw [mul_one]; exact exp_neg_seven_half_le16
  -- one spacing right of the window: the integral of `U` against that of the profile
  have up : ∀ u, ηs + 1 ≤ u → ∫ x in u..(u + 1), U x
      ≤ c * (∫ x in u..(u + 1), Hf x) + ∫ x in u..(u + 1), restW ηs F dc x := by
    intro u hu
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hcH.intervalIntegrable _ _) (hR.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      ((hcH.add hR).intervalIntegrable _ _) (fun x hx => by
        have := (abs_le.mp (hr2 x (by linarith [hx.1]))).2
        show U x ≤ c * Hf x + restW ηs F dc x
        linarith)
  have lo : ∀ u, ηs + 1 ≤ u → c * (∫ x in u..(u + 1), Hf x)
      - ∫ x in u..(u + 1), restW ηs F dc x ≤ ∫ x in u..(u + 1), U x := by
    intro u hu
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hcH.intervalIntegrable _ _) (hR.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on (by linarith) ((hcH.sub hR).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) (fun x hx => by
        have := (abs_le.mp (hr2 x (by linarith [hx.1]))).1
        show c * Hf x - restW ηs F dc x ≤ U x
        linarith)
  have A1 := up (s + 1) (by linarith)
  have A2 := lo s h1
  have A3 := up (ηs + 1) le_rfl
  have R1 := restW_integral_le (ηs := ηs) (dc := dc) (u := s + 1) (y := 1) hF (by linarith)
  have R2 := restW_integral_le (ηs := ηs) (dc := dc) (u := s) (y := 0) hF (by linarith)
  have R3 := restW_integral_le (ηs := ηs) (dc := dc) (u := ηs + 1) (y := 0) hF (by linarith)
  rw [e0] at R2 R3
  have R1' : ∫ x in (s + 1)..(s + 1 + 1), restW ηs F dc x ≤ F * (2 / 7) * (1 / 16) + dc := by
    have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ F * (2 / 7) by positivity)
    linarith
  rw [show s + 1 + 1 = s + 2 by ring] at A1 R1'
  rw [show ηs + 1 + 1 = ηs + 2 by ring] at A3 R3
  -- the glue
  have ig : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun x => if x ∈ Ioi (0 : ℝ) then f x else 0) volume s (s + 1) :=
    fun f hf => intervalIntegrable_ite hf measurableSet_Ioi s (s + 1)
  have G1 : c * (∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then Hf x else 0))
      - ∫ x in s..(s + 1), restW ηs F dc x
      ≤ ∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then U x else 0) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ig Hf hH).const_mul c) (hR.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on (by linarith)
      (((ig Hf hH).const_mul c).sub (hR.intervalIntegrable _ _)) (ig U hc) (fun x hx => by
        have a := (abs_le.mp (hr2 x (by linarith [hx.1]))).1
        have b0 := restW_nonneg (ηs := ηs) (s := x) hF hdc
        show c * (if x ∈ Ioi (0 : ℝ) then Hf x else 0) - restW ηs F dc x
          ≤ if x ∈ Ioi (0 : ℝ) then U x else 0
        split_ifs
        · linarith
        · linarith)
  refine h.slope_cut hk hb h1 h2 hw ?_
  have m1 : k * ((∫ x in (s + 1)..(s + 2), U x) - 2 * (∫ x in s..(s + 1), U x)
        + (∫ x in (ηs + 1)..(ηs + 2), U x) - (ηs + 2 - s) * wL)
      ≤ k * (c * ((∫ x in (s + 1)..(s + 2), Hf x) - 2 * (∫ x in s..(s + 1), Hf x)
            + ∫ x in (ηs + 1)..(ηs + 2), Hf x) + (7 / 8 * F + 4 * dc) - (ηs + 2 - s) * wL) :=
    mul_le_mul_of_nonneg_left (by linarith) hk
  have m2 : kp * (c * (∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then Hf x else 0))
        - (2 / 7 * F + dc))
      ≤ kp * ∫ x in s..(s + 1), (if x ∈ Ioi (0 : ℝ) then U x else 0) :=
    mul_le_mul_of_nonneg_left (by linarith) hkp
  linarith

end LatticeFracture

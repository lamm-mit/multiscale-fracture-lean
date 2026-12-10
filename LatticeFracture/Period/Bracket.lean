/-
The switch time: by the intermediate value theorem there is a switch time in the bracket at
which the strain of bond `-2` on the periodic orbit equals the threshold `1` exactly.
-/
import LatticeFracture.Period.CertC
import Mathlib.Topology.Order.IntermediateValue

namespace LatticeFracture.Period

open LatticeFracture.Cert

noncomputable def τm : ℝ := 2230450065886 / 10 ^ 13
noncomputable def τp : ℝ := 2230450069886 / 10 ^ 13
noncomputable def τc : ℝ := 2230450067886 / 10 ^ 13

theorem in_Q0 {τ : ℝ} (h1 : τm ≤ τ) (h2 : τ ≤ τp) : |τ - τ₀| ≤ 4 / 10 ^ 9 := by
  unfold τm at h1; unfold τp at h2; unfold τ₀
  rw [abs_le]; constructor <;> linarith

private theorem parAt_h1 (tn : ℕ) (hq : ℚ) (τ : ℝ) (h : |τ - (tn : ℝ) / 10 ^ 13| ≤ (hq : ℝ)) :
    |τ - 4 * ((((parAt tn hq).a1 : ℕ) : ℝ) / ((parAt tn hq).b1 : ℕ))| ≤ (((parAt tn hq).h : ℚ) : ℝ) := by
  have e : 4 * ((((parAt tn hq).a1 : ℕ) : ℝ) / ((parAt tn hq).b1 : ℕ)) = (tn : ℝ) / 10 ^ 13 := by
    show 4 * ((tn : ℝ) / ((4 * 10 ^ 13 : ℕ) : ℝ)) = _
    push_cast; ring
  rw [e]; exact h

private theorem parAt_h2 (tn : ℕ) (htn : 19 * tn ≤ 20 * 10 ^ 13) (hq : ℚ) (τ : ℝ)
    (h : |τ - (tn : ℝ) / 10 ^ 13| ≤ (hq : ℝ)) :
    |20 / 19 - τ - 16 * ((((parAt tn hq).a2 : ℕ) : ℝ) / ((parAt tn hq).b2 : ℕ))|
      ≤ (((parAt tn hq).h : ℚ) : ℝ) := by
  have e : 16 * ((((parAt tn hq).a2 : ℕ) : ℝ) / ((parAt tn hq).b2 : ℕ))
      = 20 / 19 - (tn : ℝ) / 10 ^ 13 := by
    show 16 * (((20 * 10 ^ 13 - 19 * tn : ℕ) : ℝ) / ((19 * 10 ^ 13 * 16 : ℕ) : ℝ)) = _
    rw [Nat.cast_sub htn]
    push_cast; ring
  rw [e]
  have : 20 / 19 - τ - (20 / 19 - (tn : ℝ) / 10 ^ 13) = -(τ - (tn : ℝ) / 10 ^ 13) := by ring
  rw [this, abs_neg]; exact h

theorem strain_τm : strain τm < 1 := by
  have hc := Cm_cert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have h0 : |τm - ((2230450065886 : ℕ) : ℝ) / 10 ^ 13| ≤ ((0 : ℚ) : ℝ) := by
    unfold τm; norm_num
  have hs := (point_sound Cm hc.1 τm (in_Q0 le_rfl (by unfold τm τp; norm_num))
    (parAt_h1 _ _ _ h0) (parAt_h2 _ (by norm_num) _ _ h0)).2
  have hlt : ((Cm.sv + Cm.sb : ℚ) : ℝ) < 1 := by exact_mod_cast hc.2
  push_cast at hlt
  have := (abs_le.mp hs).2
  linarith

theorem strain_τp : 1 < strain τp := by
  have hc := Cp_cert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have h0 : |τp - ((2230450069886 : ℕ) : ℝ) / 10 ^ 13| ≤ ((0 : ℚ) : ℝ) := by
    unfold τp; norm_num
  have hs := (point_sound Cp hc.1 τp (in_Q0 (by unfold τm τp; norm_num) le_rfl)
    (parAt_h1 _ _ _ h0) (parAt_h2 _ (by norm_num) _ _ h0)).2
  have hlt : (1 : ℝ) < ((Cp.sv - Cp.sb : ℚ) : ℝ) := by exact_mod_cast hc.2
  push_cast at hlt
  have := (abs_le.mp hs).1
  linarith

theorem continuousAt_strain {τ : ℝ} (h : |τ - τ₀| ≤ 4 / 10 ^ 9) : ContinuousAt strain τ := by
  have hz : ContinuousAt zstar τ :=
    ((continuous_exp_smul _).continuousAt).clm_apply (continuousAt_xstar h)
  have hl : Continuous ℓs := by
    have : ℓs = fun z : E => 5 / 3 * E.eval (-2) z - 25 / 9 * E.eval (-4) z := rfl
    rw [this]
    exact (continuous_const.mul (E.eval (-2)).continuous).sub
      (continuous_const.mul (E.eval (-4)).continuous)
  exact hl.continuousAt.comp hz

/-- **The switch time.** -/
theorem exists_switch_time : ∃ τ : ℝ, τm ≤ τ ∧ τ ≤ τp ∧ strain τ = 1 := by
  have hle : τm ≤ τp := by unfold τm τp; norm_num
  have hcont : ContinuousOn strain (Set.Icc τm τp) := fun τ hτ =>
    (continuousAt_strain (in_Q0 hτ.1 hτ.2)).continuousWithinAt
  have := intermediate_value_Icc hle hcont
  obtain ⟨τ, hτ, hs⟩ := this ⟨strain_τm.le, strain_τp.le⟩
  exact ⟨τ, hτ.1, hτ.2, hs⟩

end LatticeFracture.Period

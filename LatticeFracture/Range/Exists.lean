/-
From certified hypotheses to the crack, for a general period `T` (crack speed `1 / T`):
contraction on a bracket of switch times, the strain of the switching bond on both sides of
the threshold at the ends of the bracket, and a certified window of states along the orbit
give a steady crack of the nonlinear lattice with all its properties.
-/
import LatticeFracture.Range.Signs
import LatticeFracture.Range.SwitchPert
import LatticeFracture.Range.LocCert
import Mathlib.Topology.Order.IntermediateValue

namespace LatticeFracture.Range

open LatticeFracture.Cert LatticeFracture
open LatticeFracture.Period (E eZ dZ ddZ evR evR_eF evR_dF evR_ddF tOf tOf_nonneg
  continuous_exp_smul)

theorem RPchk.win {z : E} (h : RPchk z) : Win z := by
  obtain ⟨hc, hn⟩ := h
  have st : ∀ m : ℤ, (eF m, (-1000 : ℚ), (1 : ℚ)) ∈ rchecks → eZ z m ≤ 1 := by
    intro m hm
    have := (hc _ hm).2
    rw [evR_eF] at this
    simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hn⟩
  · intro m h1 h2
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8
        ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact st _ (by simp [rchecks])
  · have := (hc (dF (-1), 0, 1000) (by simp [rchecks])).1
    rw [evR_dF] at this
    simpa using this
  · have := (hc (eF (-2), 101 / 100, 1000) (by simp [rchecks])).1
    rw [evR_eF] at this
    have e : (((101 / 100 : ℚ)) : ℝ) = 101 / 100 := by norm_num
    rwa [e] at this
  · have := (hc (eF (-3), 103 / 100, 1000) (by simp [rchecks])).1
    rw [evR_eF] at this
    have e : (((103 / 100 : ℚ)) : ℝ) = 103 / 100 := by norm_num
    rwa [e] at this
  · have := hc (ddF (-4), -1 / 50, 1 / 50) (by simp [rchecks])
    rw [evR_ddF] at this
    rw [abs_le]
    have e1 : (((-1 / 50 : ℚ)) : ℝ) = -(1 / 50) := by norm_num
    have e2 : (((1 / 50 : ℚ)) : ℝ) = 1 / 50 := by norm_num
    rw [e1, e2] at this
    exact this
  · have := hc (ddF (-3), -1 / 50, 1 / 50) (by simp [rchecks])
    rw [evR_ddF] at this
    rw [abs_le]
    have e1 : (((-1 / 50 : ℚ)) : ℝ) = -(1 / 50) := by norm_num
    have e2 : (((1 / 50 : ℚ)) : ℝ) = 1 / 50 := by norm_num
    rw [e1, e2] at this
    exact this

variable {T τ : ℝ}

/-- The bond strain along the profile crosses the onset stretch exactly once, at
`ηs = -1 - w τ`: ahead of this point the bonds are stiff, behind it they are soft. -/
theorem switch_point (b1 : 0 < τ) (b2 : τ < T) (S : Signs T τ) :
    (∀ η, -1 - (wc T) * τ < η → Uf T τ (η + 1) - Uf T τ η ≤ 1)
    ∧ (∀ η, η < -1 - (wc T) * τ → 1 ≤ Uf T τ (η + 1) - Uf T τ η) := by
  have hT := b1.trans b2
  have b2' := wτ_lt b1 b2
  have b0 := mul_pos (wc_pos hT) b1
  have key : ∀ η : ℝ, ((⌈η⌉ : ℤ) : ℝ) = η + (wc T) * tOf (wc T) η := by
    intro η
    unfold tOf
    have := (wc_pos hT).ne'
    field_simp
    ring
  constructor
  · intro η hη
    have t0 := tOf_nonneg (wc_pos hT) η
    have t1 := tOf_lt' hT η
    have k := key η
    have a0 := mul_nonneg (wc_pos hT).le t0
    rcases profile_at T τ η with ⟨ht, e0, ep, -, -⟩ | ⟨ht, e0, ep, -, -⟩
    · rw [e0, ep]
      have a1 := mul_le_mul_of_nonneg_left ht (wc_pos hT).le
      have : ((-2 : ℤ) : ℝ) < ((⌈η⌉ : ℤ) : ℝ) := by push_cast; linarith
      have : -2 < ⌈η⌉ := by exact_mod_cast this
      exact S.A_stiff _ t0 ht _ (by omega)
    · rw [e0, ep]
      have a1 := mul_lt_mul_of_pos_left ht (wc_pos hT)
      have : ((-1 : ℤ) : ℝ) < ((⌈η⌉ : ℤ) : ℝ) := by push_cast; linarith
      have : -1 < ⌈η⌉ := by exact_mod_cast this
      exact S.B_stiff _ ht t1 _ (by omega)
  · intro η hη
    have t0 := tOf_nonneg (wc_pos hT) η
    have t1 := tOf_lt' hT η
    have k := key η
    have a0 := mul_nonneg (wc_pos hT).le t0
    rcases profile_at T τ η with ⟨ht, e0, ep, -, -⟩ | ⟨ht, e0, ep, -, -⟩
    · rw [e0, ep]
      have a1 := mul_le_mul_of_nonneg_left ht (wc_pos hT).le
      have : ((⌈η⌉ : ℤ) : ℝ) < ((-1 : ℤ) : ℝ) := by push_cast; linarith
      have : ⌈η⌉ < -1 := by exact_mod_cast this
      exact S.A_soft _ t0 ht _ (by omega)
    · rw [e0, ep]
      have a2 : (wc T) * tOf (wc T) η < 1 := by
        have h := mul_lt_mul_of_pos_left t1 (wc_pos hT)
        have e : wc T * T = 1 := by unfold wc; field_simp
        linarith
      have : ((⌈η⌉ : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
      have : ⌈η⌉ < 0 := by exact_mod_cast this
      exact S.B_soft _ ht t1 _ (by omega)

/-- The displacement decays geometrically ahead of the tip. -/
theorem profile_decay (hQ : Contr T τ) (b1 : 0 < τ) (b2 : τ < T) (Wd : Window T τ) (η : ℝ) :
    |Uf T τ η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉ := by
  obtain ⟨z, W, e0, -, -, -⟩ := profile_win hQ b1 b2 Wd η
  rw [e0, mul_comm 250]
  exact W.wle _ _


/-- The displacement of the tip atom when its glue bond breaks is a coordinate of the fixed
point. -/
theorem tip_eq (b1 : 0 < τ) (T : ℝ) : Uf T τ 0 = xstar T τ 1 := by
  have c0 : ⌈(0 : ℝ)⌉ = 0 := by simp
  have t0 : tOf (wc T) (0 : ℝ) = 0 := by unfold tOf; simp
  rcases profile_at T τ 0 with ⟨-, e0, -⟩ | ⟨ht, -⟩
  · rw [e0, c0, t0]
    show (3 / 5 : ℝ) ^ (0 : ℤ) * XA T τ 0 (idxOf 0 0) = _
    rw [XA_zero]
    have : idxOf 0 0 = 1 := by decide
    rw [this]; simp
  · rw [t0] at ht; linarith

theorem continuousAt_strain (h : Contr T τ) : ContinuousAt (strain T) τ := by
  have hz : ContinuousAt (zstar T) τ :=
    ((continuous_exp_smul _).continuousAt).clm_apply (continuousAt_xstar h)
  have hl : Continuous ℓs := by
    have : ℓs = fun z : E => Period.E.eval 1 z - 5 / 3 * Period.E.eval (-2) z := rfl
    rw [this]
    exact (Period.E.eval 1).continuous.sub (continuous_const.mul (Period.E.eval (-2)).continuous)
  exact hl.continuousAt.comp hz

/-- **The crack from certified hypotheses.** -/
theorem crack_of_bracket (T τm τp : ℝ) (hle : τm ≤ τp) (h0 : 0 < τm) (hT : τp < T)
    (hTu : T ≤ 27 / 25)
    (hC : ∀ τ, τm ≤ τ → τ ≤ τp → Contr T τ)
    (hm : strain T τm ≤ 1) (hp : 1 ≤ strain T τp)
    (hW : ∀ τ, τm ≤ τ → τ ≤ τp → Window T τ) :
    ∃ τ : ℝ, τm ≤ τ ∧ τ ≤ τp
      ∧ SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (wc T)
          (Uf T τ) (U1f T τ) (U2f T τ)
      ∧ (∀ η, -1 - wc T * τ < η → Uf T τ (η + 1) - Uf T τ η ≤ 1)
      ∧ (∀ η, η < -1 - wc T * τ → 1 ≤ Uf T τ (η + 1) - Uf T τ η)
      ∧ (∀ η, |Uf T τ η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ Uf T τ 0 = xstar T τ 1 := by
  have hcont : ContinuousOn (strain T) (Set.Icc τm τp) := fun τ hτ =>
    (continuousAt_strain (hC τ hτ.1 hτ.2)).continuousWithinAt
  obtain ⟨τ, hτ, hs⟩ := intermediate_value_Icc hle hcont ⟨hm, hp⟩
  have b1 : 0 < τ := lt_of_lt_of_le h0 hτ.1
  have b2 : τ < T := lt_of_le_of_lt hτ.2 hT
  have hQ := hC τ hτ.1 hτ.2
  have Wd := hW τ hτ.1 hτ.2
  have S := signs hQ b1 b2 Wd hTu hs
  obtain ⟨s1, s2⟩ := switch_point b1 b2 S
  exact ⟨τ, hτ.1, hτ.2, crack_of_signs hQ b1 b2 hs S, s1, s2, profile_decay hQ b1 b2 Wd,
    tip_eq b1 T⟩

end LatticeFracture.Range

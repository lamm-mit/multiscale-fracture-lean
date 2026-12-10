/-
Existence of the supersonic crack of the bilinear (softening) lattice, without hypotheses.

Parameters (the supersonic case of Sect. 6.4 of Buehler, *Atomistic Modeling of Materials
Failure*): bond stiffness `1` below the onset stretch `1` and `1/4` above it (softening by
75 %), glue stiffness `1/10`, mass `1`, lattice spacing `1`.  The crack runs at the speed
`19/20`: this is 1.9 times the sound speed `1/2` of the stretched (soft) chain behind the tip
and 0.95 times the sound speed `1` of the unstretched chain.

The proof is computer assisted.  All computations are integer computations checked by the
Lean kernel (`decide +kernel`, no `native_decide`); see `Contract32`, `Bracket`, `CertC0`,
`CertS` for the four certificates and `SignsProof` for the analytic part.
-/
import LatticeFracture.Period.SignsProof

namespace LatticeFracture.Period

open LatticeFracture.Cert LatticeFracture

variable {τ : ℝ}

/-- The bond strain along the profile crosses the onset stretch exactly once, at
`ηs = -2 - w τ`: ahead of this point the bonds are stiff, behind it they are soft. -/
theorem switch_point (h1 : τm ≤ τ) (h2 : τ ≤ τp) (hs : strain τ = 1) :
    (∀ η, -2 - wc * τ < η → Uf τ (η + 1) - Uf τ η ≤ 1)
    ∧ (∀ η, η < -2 - wc * τ → 1 ≤ Uf τ (η + 1) - Uf τ η) := by
  have S := signs h1 h2 hs
  obtain ⟨b1, b2⟩ := switch_bounds h1 h2
  have b0 := mul_pos wc_pos b1
  have key : ∀ η : ℝ, ((⌈η⌉ : ℤ) : ℝ) = η + wc * tOf wc η := by
    intro η
    unfold tOf
    have := wc_pos.ne'
    field_simp
    ring
  constructor
  · intro η hη
    have t0 := tOf_nonneg wc_pos η
    have t1 := tOf_lt' η
    have k := key η
    have a0 := mul_nonneg wc_pos.le t0
    rcases profile_at τ η with ⟨ht, e0, ep, -, -⟩ | ⟨ht, e0, ep, -, -⟩
    · rw [e0, ep]
      have a1 := mul_le_mul_of_nonneg_left ht wc_pos.le
      have : ((-3 : ℤ) : ℝ) < ((⌈η⌉ : ℤ) : ℝ) := by push_cast; linarith
      have : -3 < ⌈η⌉ := by exact_mod_cast this
      exact S.A_stiff _ t0 ht _ (by omega)
    · rw [e0, ep]
      have a1 := mul_lt_mul_of_pos_left ht wc_pos
      have : ((-2 : ℤ) : ℝ) < ((⌈η⌉ : ℤ) : ℝ) := by push_cast; linarith
      have : -2 < ⌈η⌉ := by exact_mod_cast this
      exact S.B_stiff _ ht t1 _ (by omega)
  · intro η hη
    have t0 := tOf_nonneg wc_pos η
    have t1 := tOf_lt' η
    have k := key η
    have a0 := mul_nonneg wc_pos.le t0
    rcases profile_at τ η with ⟨ht, e0, ep, -, -⟩ | ⟨ht, e0, ep, -, -⟩
    · rw [e0, ep]
      have a1 := mul_le_mul_of_nonneg_left ht wc_pos.le
      have : ((⌈η⌉ : ℤ) : ℝ) < ((-2 : ℤ) : ℝ) := by push_cast; linarith
      have : ⌈η⌉ < -2 := by exact_mod_cast this
      exact S.A_soft _ t0 ht _ (by omega)
    · rw [e0, ep]
      have a2 : wc * tOf wc η < 1 := by unfold wc at t1 ⊢; linarith
      have : ((⌈η⌉ : ℤ) : ℝ) < ((-1 : ℤ) : ℝ) := by push_cast; linarith
      have : ⌈η⌉ < -1 := by exact_mod_cast this
      exact S.B_soft _ ht t1 _ (by omega)

/-- The displacement decays geometrically ahead of the tip. -/
theorem profile_decay (h1 : τm ≤ τ) (h2 : τ ≤ τp) (η : ℝ) :
    |Uf τ η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉ := by
  obtain ⟨z, W, e0, -, -, -⟩ := profile_win h1 h2 η
  rw [e0, mul_comm 250]
  exact W.wle _ _

theorem Vc_tip :
    -50410069 * 2 ^ 64 < 10 ^ 8 * Vc.rsum 1 ∧ 10 ^ 8 * Vc.rsum 1 < -50410061 * 2 ^ 64 := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- The displacement of the tip atom when its glue bond breaks. -/
theorem tip_value (h1 : τm ≤ τ) (h2 : τ ≤ τp) :
    -5041008 / 10 ^ 7 < Uf τ 0 ∧ Uf τ 0 < -5041006 / 10 ^ 7 := by
  have hc := Cs_ok
  unfold SCert.ok at hc
  simp only [Bool.and_eq_true] at hc
  have hV : Vc.vecOK PCert.MV = true := hc.1.1.1.1.1.1
  have cl := xstar_close h1 h2
  have b := E.abs_apply_le_norm (xstar τ - op Vc (2 ^ 64) one) 1
  rw [E.sub_apply, op_one_apply hV] at b
  have b' := abs_le.mp (le_trans b cl)
  obtain ⟨v1, v2⟩ := Vc_tip
  generalize Vc.rsum 1 = R at b' v1 v2
  clear hc hV cl b
  have w1 : ((-50410069 * 2 ^ 64 : ℤ) : ℝ) < ((10 ^ 8 * R : ℤ) : ℝ) := by exact_mod_cast v1
  have w2 : ((10 ^ 8 * R : ℤ) : ℝ) < ((-50410061 * 2 ^ 64 : ℤ) : ℝ) := by exact_mod_cast v2
  push_cast at w1 w2 b'
  have e : Uf τ 0 = xstar τ 1 := by
    have c0 : ⌈(0 : ℝ)⌉ = 0 := by simp
    have t0 : tOf wc (0 : ℝ) = 0 := by unfold tOf; simp
    obtain ⟨b1, -⟩ := switch_bounds h1 h2
    rcases profile_at τ 0 with ⟨-, e0, -⟩ | ⟨ht, -⟩
    · rw [e0, c0, t0]
      show (3 / 5 : ℝ) ^ (0 : ℤ) * XA τ 0 (idxOf 0 0) = _
      rw [XA_zero]
      have : idxOf 0 0 = 1 := by decide
      rw [this]; simp
    · rw [t0] at ht; linarith
  rw [e]
  have hp : (0 : ℝ) < 2 ^ 64 := by positivity
  have hr1 : (-50410069 : ℝ) / 10 ^ 8 < (R : ℝ) / 2 ^ 64 := by
    rw [lt_div_iff₀ hp]; linarith
  have hr2 : (R : ℝ) / 2 ^ 64 < (-50410061 : ℝ) / 10 ^ 8 := by
    rw [div_lt_iff₀ hp]; linarith
  constructor <;> linarith [b'.1, b'.2]

/-- **Existence of the supersonic crack.**  The lattice with bilinear softening bonds
(stiffness `1` up to the stretch `1`, then `1/4`), glued to a substrate ahead of the tip with
stiffness `1/10`, has a steady crack that runs at the speed `19/20`, which is `1.9` times the
sound speed of the soft chain behind the tip.  The bond stretch exceeds the onset stretch
exactly behind the point `ηs ≈ -2.21189` (so the bonds near the tip are stiff, a zone of a
little more than two lattice spacings behind the tip), and the displacement decays
geometrically ahead of the tip.  The glue bond of the tip atom breaks at the stretch
`-U(0) ≈ 0.5041007` (in units of the onset stretch).  No hypotheses. -/
theorem supersonic_crack_exists :
    ∃ (U U1 U2 : ℝ → ℝ) (ηs : ℝ),
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (19 / 20) U U1 U2
      ∧ -22118928 / 10 ^ 7 < ηs ∧ ηs < -22118927 / 10 ^ 7
      ∧ (∀ η, ηs < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < ηs → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ -5041008 / 10 ^ 7 < U 0 ∧ U 0 < -5041006 / 10 ^ 7 := by
  obtain ⟨τ, h1, h2, hs⟩ := exists_switch_time
  obtain ⟨s1, s2⟩ := switch_point h1 h2 hs
  have hτm := h1
  have hτp := h2
  unfold τm at hτm
  unfold τp at hτp
  refine ⟨Uf τ, U1f τ, U2f τ, -2 - wc * τ, crack_of_signs h1 h2 hs (signs h1 h2 hs), ?_, ?_,
    s1, s2, profile_decay h1 h2, (tip_value h1 h2).1, (tip_value h1 h2).2⟩
  · unfold wc; norm_num at hτm hτp ⊢; linarith
  · unfold wc; norm_num at hτm hτp ⊢; linarith

end LatticeFracture.Period

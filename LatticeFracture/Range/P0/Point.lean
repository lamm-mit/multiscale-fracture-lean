/-
Existence of the supersonic crack at the speed `9341185/10^7`, without hypotheses.  This is
1.868237 times the sound speed `1/2` of the stretched (soft) chain, and the speed at which the
glue bond of the tip atom breaks at the stretch `0.65` (in units of the onset stretch `d_on`),
the supersonic point of Fig. 6.20 of Buehler, *Atomistic Modeling of Materials Failure*
(`r / d_on = 0.65`, Mach 1.867).  Parameters as in `Period/Supersonic`: bond stiffness `1`
below the stretch `1` and `1/4` above it, glue stiffness `1/10`, mass and spacing `1`.

The proof is computer assisted; the six certificates `CertA`, `CertB`, `CertM`, `CertP`,
`CertC`, `CertS` are integer computations checked by the Lean kernel.
-/
import LatticeFracture.Range.P0.CertS

namespace LatticeFracture.Range.P0

open LatticeFracture.Cert LatticeFracture LatticeFracture.Range
open LatticeFracture.Period (E op one op_one_apply)

/-- The period: the crack speed is `1 / Tp = 9341185/10^7`. -/
noncomputable def Tp : ℝ := 2000000 / 1868237

/-- The bracket of switch times and its centre. -/
noncomputable def τm : ℝ := 9345985252 / 10 ^ 10
noncomputable def τp : ℝ := 9345985260 / 10 ^ 10
noncomputable def τc : ℝ := 9345985256 / 10 ^ 10

theorem par_h1 (tn : ℕ) (hq : ℚ) (τ : ℝ) (h : |τ - (tn : ℝ) / 10 ^ 10| ≤ (hq : ℝ)) :
    |τ - 2 ^ (parAt tn hq).kA * ((((parAt tn hq).a1 : ℕ) : ℝ) / ((parAt tn hq).b1 : ℕ))|
      ≤ (((parAt tn hq).h : ℚ) : ℝ) := by
  have e : (2 : ℝ) ^ (parAt tn hq).kA
      * ((((parAt tn hq).a1 : ℕ) : ℝ) / ((parAt tn hq).b1 : ℕ)) = (tn : ℝ) / 10 ^ 10 := by
    show (2 : ℝ) ^ 4 * ((tn : ℝ) / ((16 * 10 ^ 10 : ℕ) : ℝ)) = _
    push_cast; ring
  rw [e]; exact h

theorem par_h2 (tn : ℕ) (htn : 1868237 * tn ≤ 2000000 * 10 ^ 10) (hq : ℚ) (τ : ℝ)
    (h : |τ - (tn : ℝ) / 10 ^ 10| ≤ (hq : ℝ)) :
    |Tp - τ - 2 ^ (parAt tn hq).kB * ((((parAt tn hq).a2 : ℕ) : ℝ) / ((parAt tn hq).b2 : ℕ))|
      ≤ (((parAt tn hq).h : ℚ) : ℝ) := by
  have e : (2 : ℝ) ^ (parAt tn hq).kB
      * ((((parAt tn hq).a2 : ℕ) : ℝ) / ((parAt tn hq).b2 : ℕ)) = Tp - (tn : ℝ) / 10 ^ 10 := by
    show (2 : ℝ) ^ 2 * (((2000000 * 10 ^ 10 - 1868237 * tn : ℕ) : ℝ)
      / ((1868237 * 10 ^ 10 * 4 : ℕ) : ℝ)) = _
    rw [Nat.cast_sub htn]
    unfold Tp
    push_cast; field_simp; ring
  rw [e]
  have : Tp - τ - (Tp - (tn : ℝ) / 10 ^ 10) = -(τ - (tn : ℝ) / 10 ^ 10) := by ring
  rw [this, abs_neg]; exact h

variable {τ : ℝ}

/-- 32 periods contract for every switch time of the bracket. -/
theorem contr (h1 : τm ≤ τ) (h2 : τ ≤ τp) : Contr Tp τ := by
  have hd : |τ - ((9345985256 : ℕ) : ℝ) / 10 ^ 10| ≤ (((4 / 10 ^ 9 : ℚ)) : ℝ) := by
    unfold τm at h1; unfold τp at h2
    push_cast; rw [abs_le]; constructor <;> linarith
  exact contr_of_cert Q0 Q0_okA Q0_okC Tp τ (par_h1 _ _ _ hd) (par_h2 _ (by norm_num) _ _ hd)

theorem strain_τm : strain Tp τm ≤ 1 := by
  have hc := Cm_cert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have h0 : |τm - ((9345985252 : ℕ) : ℝ) / 10 ^ 10| ≤ ((0 : ℚ) : ℝ) := by
    unfold τm; norm_num
  exact strain_le_of_cert Cm hc.1 hc.2 Tp τm (contr le_rfl (by unfold τm τp; norm_num))
    (par_h1 _ _ _ h0) (par_h2 _ (by norm_num) _ _ h0)

theorem strain_τp : 1 ≤ strain Tp τp := by
  have hc := Cp_cert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have h0 : |τp - ((9345985260 : ℕ) : ℝ) / 10 ^ 10| ≤ ((0 : ℚ) : ℝ) := by
    unfold τp; norm_num
  exact le_strain_of_cert Cp hc.1 hc.2 Tp τp (contr (by unfold τm τp; norm_num) le_rfl)
    (par_h1 _ _ _ h0) (par_h2 _ (by norm_num) _ _ h0)

/-- The approximate fixed point is within `10⁻¹¹` of the periodic orbit. -/
theorem xstar_close (h1 : τm ≤ τ) (h2 : τ ≤ τp) :
    ‖xstar Tp τ - op Vc (2 ^ 64) one‖ ≤ 1 / 10 ^ 11 := by
  have hc := Cc_cert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hτm := h1
  have hτp := h2
  unfold τm at hτm
  unfold τp at hτp
  have h0 : |τc - ((9345985256 : ℕ) : ℝ) / 10 ^ 10| ≤ ((0 : ℚ) : ℝ) := by
    unfold τc; norm_num
  have hδ : |τ - τc| ≤ (((4 / 10 ^ 10 : ℚ)) : ℝ) := by
    unfold τc; push_cast; rw [abs_le]; constructor <;> linarith
  have := (point_sound_bracket Cc (4 / 10 ^ 10) hc.1 Tp τc τ (contr h1 h2)
    (by unfold Tp τc; norm_num) (by unfold Tp τc; norm_num)
    (par_h1 _ _ _ h0) (par_h2 _ (by norm_num) _ _ h0) hδ).2
  have he : ((Cc.epsB (4 / 10 ^ 10) : ℚ) : ℝ) ≤ (((1 / 10 ^ 11 : ℚ)) : ℝ) := by
    exact_mod_cast hc.2
  push_cast at he
  exact le_trans this he

/-- The checks hold on the whole periodic orbit. -/
theorem window (h1 : τm ≤ τ) (h2 : τ ≤ τp) : Window Tp τ := by
  have hτm := h1
  have hτp := h2
  unfold τm at hτm
  unfold τp at hτp
  have hx : ‖xstar Tp τ - op Cs.V Cs.S one‖ ≤ ((Cs.eps0 : ℚ) : ℝ) := by
    have := xstar_close h1 h2
    show ‖xstar Tp τ - op Vc (2 ^ 64) one‖ ≤ (((1 / 10 ^ 11 : ℚ)) : ℝ)
    push_cast
    exact this
  have hτ : |τ - (Cs.nA : ℕ) * (((Cs.a1 : ℕ) : ℝ) / ((Cs.b1 : ℕ) : ℝ))| ≤ ((Cs.h : ℚ) : ℝ) := by
    show |τ - ((17 : ℕ) : ℝ) * (((9345985256 : ℕ) : ℝ) / ((17 * 10 ^ 10 : ℕ) : ℝ))|
      ≤ (((4 / 10 ^ 10 : ℚ)) : ℝ)
    push_cast; rw [abs_le]; constructor <;> linarith
  have hT : Tp - τ ≤ (Cs.nB : ℕ) * (((Cs.a2 : ℕ) : ℝ) / ((Cs.b2 : ℕ) : ℝ)) + ((Cs.h : ℚ) : ℝ) := by
    show Tp - τ ≤ ((3 : ℕ) : ℝ) * (((2000000 * 10 ^ 10 - 1868237 * 9345985256 : ℕ) : ℝ)
      / ((1868237 * 10 ^ 10 * 3 : ℕ) : ℝ)) + (((4 / 10 ^ 10 : ℚ)) : ℝ)
    unfold Tp
    norm_num
    linarith
  exact window_of_cert Cs Cs_ok Tp τ (contr h1 h2) hx hτ hT

set_option maxRecDepth 10000 in
/-- The displacement of the tip atom when its glue bond breaks. -/
theorem tip_value (h1 : τm ≤ τ) (h2 : τ ≤ τp) :
    -6500002 / 10 ^ 7 < xstar Tp τ 1 ∧ xstar Tp τ 1 < -6500001 / 10 ^ 7 := by
  have hc := Cs_ok
  unfold RSCert.ok at hc
  simp only [Bool.and_eq_true] at hc
  have hV : Vc.vecOK PCert.MV = true := hc.1.1.1.1.1.1.1
  have cl := xstar_close h1 h2
  have b := Period.E.abs_apply_le_norm (xstar Tp τ - op Vc (2 ^ 64) one) 1
  rw [Period.E.sub_apply, op_one_apply hV] at b
  have b' := abs_le.mp (le_trans b cl)
  obtain ⟨v1, v2⟩ := Vc_tip
  generalize Vc.rsum 1 = R at b' v1 v2
  clear hc hV cl b
  have w1 : ((-65000019 * 2 ^ 64 : ℤ) : ℝ) < ((10 ^ 8 * R : ℤ) : ℝ) := by exact_mod_cast v1
  have w2 : ((10 ^ 8 * R : ℤ) : ℝ) < ((-65000018 * 2 ^ 64 : ℤ) : ℝ) := by exact_mod_cast v2
  push_cast at w1 w2 b'
  have hp : (0 : ℝ) < 2 ^ 64 := by positivity
  have hr1 : (-65000019 : ℝ) / 10 ^ 8 < (R : ℝ) / 2 ^ 64 := by
    rw [lt_div_iff₀ hp]; linarith
  have hr2 : (R : ℝ) / 2 ^ 64 < (-65000018 : ℝ) / 10 ^ 8 := by
    rw [div_lt_iff₀ hp]; linarith
  constructor <;> linarith [b'.1, b'.2]

/-- **Existence of the supersonic crack at Mach 1.868237**, the speed at which the glue
breaks at `0.65 d_on`.  The lattice with bilinear softening bonds (stiffness `1` up to the
stretch `1`, then `1/4`), glued to a substrate ahead of the tip with stiffness `1/10`, has a
steady crack that runs at the speed `9341185/10^7`, which is `1.868237` times the sound speed
of the soft chain behind the tip.  The bond stretch exceeds the onset stretch exactly behind
the point `ηs ≈ -1.87302577`, the displacement decays geometrically ahead of the tip, and the
glue bond of the tip atom breaks at the stretch `-U(0)` with `0.6500001 < -U(0) < 0.6500002`.
No hypotheses. -/
theorem supersonic_crack_exists_r065 :
    ∃ (U U1 U2 : ℝ → ℝ) (ηs : ℝ),
      SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (9341185 / 10 ^ 7)
        U U1 U2
      ∧ -18730258 / 10 ^ 7 < ηs ∧ ηs < -18730257 / 10 ^ 7
      ∧ (∀ η, ηs < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < ηs → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ -6500002 / 10 ^ 7 < U 0 ∧ U 0 < -6500001 / 10 ^ 7 := by
  obtain ⟨τ, h1, h2, hcr, s1, s2, hdec, htip⟩ := crack_of_bracket Tp τm τp
    (by unfold τm τp; norm_num) (by unfold τm; norm_num) (by unfold τp Tp; norm_num)
    (by unfold Tp; norm_num) (fun τ a b => contr a b) strain_τm strain_τp
    (fun τ a b => window a b)
  have hw : wc Tp = 9341185 / 10 ^ 7 := by unfold wc Tp; norm_num
  have hτm := h1
  have hτp := h2
  unfold τm at hτm
  unfold τp at hτp
  rw [hw] at hcr s1 s2
  refine ⟨Uf Tp τ, U1f Tp τ, U2f Tp τ, -1 - 9341185 / 10 ^ 7 * τ, hcr, ?_, ?_, s1, s2, hdec, ?_, ?_⟩
  · norm_num at hτm hτp ⊢; linarith
  · norm_num at hτm hτp ⊢; linarith
  · rw [htip]; exact (tip_value h1 h2).1
  · rw [htip]; exact (tip_value h1 h2).2

end LatticeFracture.Range.P0

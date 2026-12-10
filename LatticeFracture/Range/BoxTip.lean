/-
From the box theorem to statements in terms of the crack speed: every speed `w` whose period
`1 / w` lies in the box has a steady crack, with the switch time in the bracket and the
displacement of the tip atom close to the interpolant of the node vectors.
-/
import LatticeFracture.Range.BoxLine

namespace LatticeFracture.Range

open LatticeFracture.Cert LatticeFracture
open LatticeFracture.Period (E op one op_one_apply)

/-- The displacement of the tip atom of a node vector, from its table. -/
theorem node_tip (n : RPCert) (m bx br be bs : ℚ) (h : LCert.nodeOK n m bx br be bs = true)
    (a b : ℤ) (h1 : a * (n.P.S : ℤ) < 10 ^ 8 * n.V.rsum 1)
    (h2 : 10 ^ 8 * n.V.rsum 1 < b * (n.P.S : ℤ)) :
    (a : ℝ) / 10 ^ 8 < xt n 1 ∧ xt n 1 < (b : ℝ) / 10 ^ 8 := by
  obtain ⟨-, -, -, -, -, hS⟩ := nodeOK_facts _ _ _ _ _ _ h
  unfold LCert.nodeOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hk := h.1.1.1.1.1
  unfold RPCert.ok at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  have hV : n.V.vecOK PCert.MV = true := hk.1.1.1.1.2
  unfold xt
  rw [op_one_apply hV]
  have w1 : ((a * (n.P.S : ℤ) : ℤ) : ℝ) < ((10 ^ 8 * n.V.rsum 1 : ℤ) : ℝ) := by exact_mod_cast h1
  have w2 : ((10 ^ 8 * n.V.rsum 1 : ℤ) : ℝ) < ((b * (n.P.S : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at w1 w2
  constructor
  · rw [div_lt_div_iff₀ (by positivity) hS]; linarith only [w1]
  · rw [div_lt_div_iff₀ hS (by positivity)]; linarith only [w2]

/-- **The crack at every speed of a box.** -/
theorem box_crack (c : BCert) (hLm : c.Lm.Ok) (hLp : c.Lp.Ok)
    (Qu : IsUnit (1 - Lτ ((c.Lm.τ1 : ℝ) + c.Lm.t21) c.Lm.τ1))
    (Qa : ∀ y : E, ‖y‖ ≤ (c.C0 : ℝ) * ‖y - Lτ ((c.Lm.τ1 : ℝ) + c.Lm.t21) c.Lm.τ1 y‖)
    (hs0 : (signCert c.Lm.n0 c.sa c.sb).okG (tighten c.μ rchecks) 249 = true)
    (hs1 : (signCert c.Lm.n1 c.sa c.sb).okG (tighten c.μ rchecks) 249 = true)
    (hs2 : (signCert c.Lm.n2 c.sa c.sb).okG (tighten c.μ rchecks) 249 = true)
    (hs3 : (signCert c.Lm.n3 c.sa c.sb).okG (tighten c.μ rchecks) 249 = true)
    (hok : c.okB = true) (hσ : 0 < c.Lm.κq + c.Lm.κp) (w : ℝ) (hw : 0 < w)
    (h1 : ((c.Lm.τ1 + c.Lm.t21 - 3 * (c.Lm.κq + c.Lm.κp) : ℚ) : ℝ) ≤ 1 / w)
    (h2 : 1 / w ≤ ((c.Lm.τ1 + c.Lm.t21 + 3 * (c.Lm.κq + c.Lm.κp) : ℚ) : ℝ)) :
    ∃ (u τ : ℝ) (U U1 U2 : ℝ → ℝ), |u| ≤ 3
      ∧ ((c.Lm.τ1 + c.Lm.t21 : ℚ) : ℝ) + ((c.Lm.κq + c.Lm.κp : ℚ) : ℝ) * u = 1 / w
      ∧ (c.Lm.τ1 : ℝ) + c.Lm.κq * u ≤ τ ∧ τ ≤ (c.Lp.τ1 : ℝ) + c.Lm.κq * u
      ∧ SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) w U U1 U2
      ∧ (∀ η, -1 - w * τ < η → U (η + 1) - U η ≤ 1)
      ∧ (∀ η, η < -1 - w * τ → 1 ≤ U (η + 1) - U η)
      ∧ (∀ η, |U η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ |U 0 - c.Lm.xl u 1| ≤ (c.Lm.epsL c.hb : ℝ)
      ∧ (∀ v : ℝ, |v| ≤ 3 → |c.Lm.xl u 1 - c.Lm.xl v 1| ≤ |u - v| * (c.Lm.X.lip : ℝ)) := by
  have rσ : (0 : ℝ) < ((c.Lm.κq + c.Lm.κp : ℚ) : ℝ) := by exact_mod_cast hσ
  set σ := ((c.Lm.κq + c.Lm.κp : ℚ) : ℝ) with hσd
  set Tc := ((c.Lm.τ1 + c.Lm.t21 : ℚ) : ℝ) with hTc
  have e1 : ((c.Lm.τ1 + c.Lm.t21 - 3 * (c.Lm.κq + c.Lm.κp) : ℚ) : ℝ) = Tc - 3 * σ := by
    rw [hTc, hσd]; push_cast; ring
  have e2 : ((c.Lm.τ1 + c.Lm.t21 + 3 * (c.Lm.κq + c.Lm.κp) : ℚ) : ℝ) = Tc + 3 * σ := by
    rw [hTc, hσd]; push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  have hu : |(1 / w - Tc) / σ| ≤ 3 := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ rσ]; linarith only [h1]
    · rw [div_le_iff₀ rσ]; linarith only [h2]
  have eT : c.T ((1 / w - Tc) / σ) = 1 / w := by
    unfold BCert.T
    have : (c.Lm.τ1 : ℝ) + c.Lm.κq * ((1 / w - Tc) / σ) + ((c.Lm.t21 : ℝ) + c.Lm.κp * ((1 / w - Tc) / σ))
        = Tc + σ * ((1 / w - Tc) / σ) := by rw [hTc, hσd]; push_cast; ring
    rw [this, mul_div_cancel₀ _ rσ.ne']; ring
  have ew : wc (1 / w) = w := by unfold wc; rw [one_div_one_div]
  obtain ⟨τ, t1, t2, cr, s1, s2, dec, tip⟩ := box_sound c hLm hLp Qu Qa hs0 hs1 hs2 hs3 hok
    ((1 / w - Tc) / σ) hu
  rw [eT, ew] at cr s1 s2
  rw [eT] at dec tip
  obtain ⟨m0, m1, m2, m3, mv, mr⟩ := hLm
  have llip := (line_sound c.Lm m0 m1 m2 m3 mv mr ((1 / w - Tc) / σ) hu).2.2.2.2.2.1
  refine ⟨(1 / w - Tc) / σ, τ, Uf (1 / w) τ, U1f (1 / w) τ, U2f (1 / w) τ, hu, ?_, t1, t2, cr, s1,
    s2, dec, tip, fun v hv => ?_⟩
  · rw [mul_div_cancel₀ _ rσ.ne']; ring
  · have := Period.E.abs_apply_le_norm (c.Lm.xl ((1 / w - Tc) / σ) - c.Lm.xl v) 1
    rw [Period.E.sub_apply] at this
    exact le_trans this (llip v hv)

end LatticeFracture.Range

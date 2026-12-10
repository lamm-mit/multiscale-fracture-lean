/-
From kernel-checked certificates to the hypotheses of `crack_of_bracket`: contraction from a
chain of squarings, the strain at the ends of the bracket from point certificates, the window
from the sign certificate.
-/
import LatticeFracture.Range.Exists

namespace LatticeFracture.Cert

/-- Stage B of the contraction certificate: five squarings, 32 periods contract with factor
at most `9/10`, partial geometric sum at most `141`. -/
def RCPar.okC (Q : Range.RCPar) : Bool :=
  Q.okN 5 && Q.okN 4 && Q.okN 3 && Q.okN 2 && Q.okN 1 && Q.okN 0
    && decide (Q.nb 5 ≤ 9 / 10)
    && decide ((1 + Q.nb 0) * (1 + Q.nb 1) * (1 + Q.nb 2) * (1 + Q.nb 3) * (1 + Q.nb 4) ≤ 141)
    && decide (Q.B = 2 ^ 256 ∧ Q.ns = -1)

end LatticeFracture.Cert

namespace LatticeFracture.Range

open LatticeFracture.Cert Finset
open LatticeFracture.Period (E op one norm_geom_pow_two_le)

/-- **Contraction from the certificate**, for all phase durations within its tolerance. -/
theorem contr_of_cert (Q : RCPar) (hA : Q.okA = true) (hC : RCPar.okC Q = true) (T τ : ℝ)
    (h1 : |τ - 2 ^ Q.kA * ((Q.a1 : ℝ) / Q.b1)| ≤ Q.h)
    (h2 : |T - τ - 2 ^ Q.kB * ((Q.a2 : ℝ) / Q.b2)| ≤ Q.h) : Contr T τ := by
  unfold RCPar.okC at hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k5, k4⟩, k3⟩, k2⟩, k1⟩, k0⟩, b5⟩, bg⟩, hB, hns⟩ := hC
  have key : ∀ k, Q.okN k = true → ‖Lτ T τ ^ 2 ^ k‖ ≤ (Q.nb k : ℝ) := by
    intro k hk
    have := Rnorm_pow_le Q k hA hk τ (T - τ) h1 h2
    rw [hB, hns] at this
    exact this
  have p5 : ‖Lτ T τ ^ 32‖ ≤ 9 / 10 := by
    have := key 5 k5
    have h5 : ((Q.nb 5 : ℚ) : ℝ) ≤ ((9 / 10 : ℚ) : ℝ) := by exact_mod_cast b5
    push_cast at h5
    exact le_trans this h5
  have g5 : ‖∑ i ∈ range 32, Lτ T τ ^ i‖ ≤ 141 := by
    have hb : ∀ j < 5, ‖Lτ T τ ^ 2 ^ j‖ ≤ (fun j => ((Q.nb j : ℚ) : ℝ)) j := by
      intro j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
      · exact key 0 k0
      · exact key 1 k1
      · exact key 2 k2
      · exact key 3 k3
      · exact key 4 k4
    have := norm_geom_pow_two_le ContinuousLinearMap.norm_id_le (Lτ T τ) _ 5 hb
    refine le_trans this ?_
    simp only [prod_range_succ, prod_range_zero, one_mul]
    have hg : (((1 + Q.nb 0) * (1 + Q.nb 1) * (1 + Q.nb 2) * (1 + Q.nb 3) * (1 + Q.nb 4) : ℚ) : ℝ)
        ≤ ((141 : ℚ) : ℝ) := by exact_mod_cast bg
    push_cast at hg
    exact hg
  exact Contr.of_pow 32 (9 / 10) 141 p5 (by norm_num) g5 (by norm_num)

theorem strain_le_of_cert (c : RPCert) (hok : c.ok = true) (hlt : c.sv + c.sb ≤ 1) (T τ : ℝ)
    (hC : Contr T τ) (h1 : |τ - 2 ^ c.P.kA * ((c.P.a1 : ℝ) / c.P.b1)| ≤ c.P.h)
    (h2 : |T - τ - 2 ^ c.P.kB * ((c.P.a2 : ℝ) / c.P.b2)| ≤ c.P.h) : strain T τ ≤ 1 := by
  have hs := (point_sound c hok T τ hC h1 h2).2
  have h : ((c.sv + c.sb : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hlt
  push_cast at h
  have := (abs_le.mp hs).2
  linarith

theorem le_strain_of_cert (c : RPCert) (hok : c.ok = true) (hlt : 1 ≤ c.sv - c.sb) (T τ : ℝ)
    (hC : Contr T τ) (h1 : |τ - 2 ^ c.P.kA * ((c.P.a1 : ℝ) / c.P.b1)| ≤ c.P.h)
    (h2 : |T - τ - 2 ^ c.P.kB * ((c.P.a2 : ℝ) / c.P.b2)| ≤ c.P.h) : 1 ≤ strain T τ := by
  have hs := (point_sound c hok T τ hC h1 h2).2
  have h : (1 : ℝ) ≤ ((c.sv - c.sb : ℚ) : ℝ) := by exact_mod_cast hlt
  push_cast at h
  have := (abs_le.mp hs).1
  linarith

/-- **The window from the sign certificate.** -/
theorem window_of_cert (c : RSCert) (hok : c.ok = true) (T τ : ℝ) (hC : Contr T τ)
    (hx : ‖xstar T τ - op c.V c.S one‖ ≤ (c.eps0 : ℝ))
    (hτ : |τ - c.nA * ((c.a1 : ℝ) / c.b1)| ≤ (c.h : ℝ))
    (hT : T - τ ≤ c.nB * ((c.a2 : ℝ) / c.b2) + (c.h : ℝ)) : Window T τ := by
  obtain ⟨pa, pb⟩ := cert_sound c hok (xstar T τ) (xstar_zero hC) hx T τ hτ hT
  refine ⟨fun t ht0 ht => (pa t ht0 ht).win, fun t ht0 ht => ?_⟩
  have := pb (t - τ) (by linarith) (by linarith)
  exact this.win

end LatticeFracture.Range

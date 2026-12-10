/-
Certificate at one switch time (or uniformly on a small box of phase durations), switching
bond `-1`: an approximate fixed point `x̃`, its residual, the resulting bound for the distance
to the true periodic orbit, and an enclosure of the strain of bond `-1` at the switch.
Port of `Period/PointCert` to the general parameters.
-/
import LatticeFracture.Range.Trajectory
import LatticeFracture.Period.PointCert

namespace LatticeFracture.Range

open LatticeFracture.Cert
open LatticeFracture.Period (E genOp op one op_one_apply norm_op_one_le op_mul op_lin op_neg
  op_widen op_scale norm_op_le)

structure RPCert where
  P : RPar
  V : Tab

namespace RPCert


/-- Period-map table times `x̃`. -/
def X (c : RPCert) : Tab := c.P.M.T.mul c.V (mulWin c.P.M.T c.V).1 (mulWin c.P.M.T c.V).2

def MX (c : RPCert) : ℕ := up (c.P.M.T.len * (PCert.MA * PCert.MV))

/-- Residual table `M x̃ - x̃` at scale `S²`. -/
def D (c : RPCert) : Tab :=
  Tab.lin 1 c.X c.P.S (c.V.widen (mulWin c.P.M.T c.V).1 (mulWin c.P.M.T c.V).2).neg

/-- Phase-A flow table times `x̃`: the state at the switch. -/
def Z (c : RPCert) : Tab := c.P.E1.T.mul c.V (mulWin c.P.E1.T c.V).1 (mulWin c.P.E1.T c.V).2

/-- Bound for `‖x̃‖`. -/
def xn (c : RPCert) : ℚ := (c.V.rsMax : ℚ) / c.P.S

/-- Bound for the residual `‖M x̃ - x̃‖` with the true period map. -/
def res (c : RPCert) : ℚ := (c.D.rsMax : ℚ) / (c.P.S * c.P.S) + c.P.M.err * c.xn

/-- Bound for the distance of `x̃` to the periodic orbit. -/
def eps (c : RPCert) : ℚ := 141 * c.res / (1 - 9 / 10)

/-- Strain of bond `-1` at the switch, computed from the tables. -/
def sv (c : RPCert) : ℚ :=
  (c.Z.rsum 1 - 5 / 3 * c.Z.rsum (-2)) / (c.P.S * c.P.S)

/-- Error bound for `sv`. -/
def sb (c : RPCert) : ℚ :=
  8 / 3 * (c.P.E1.err * c.xn + ((c.P.E1.T.nrmF : ℚ) / c.P.S + c.P.E1.err) * c.eps)

def ok (c : RPCert) : Bool :=
  c.P.okM && decide (c.P.B = 2 ^ 256 ∧ c.P.ns = -1)
    && c.P.M.T.mulOK c.V (mulWin c.P.M.T c.V).1 (mulWin c.P.M.T c.V).2 PCert.MA PCert.MV
    && Tab.linOK 1 c.X c.P.S (c.V.widen (mulWin c.P.M.T c.V).1 (mulWin c.P.M.T c.V).2).neg c.MX PCert.MV
    && decide (2 ≤ c.V.rows.length ∧ 2 ≤ (mulWin c.P.M.T c.V).2 ∧ (mulWin c.P.M.T c.V).1 ≤ c.V.lo
      ∧ c.V.lo + c.V.rows.length ≤ (mulWin c.P.M.T c.V).1 + (mulWin c.P.M.T c.V).2)
    && c.D.vecOK (up (c.MX + c.P.S * PCert.MV)) && c.V.vecOK PCert.MV && decide (c.V.rsum 0 = c.P.S)
    && c.P.E1.T.mulOK c.V (mulWin c.P.E1.T c.V).1 (mulWin c.P.E1.T c.V).2 PCert.MA PCert.MV
    && c.Z.vecOK (up (c.P.E1.T.len * (PCert.MA * PCert.MV))) && c.P.E1.T.nrmOK c.P.E1.T PCert.MA PCert.MA

end RPCert

theorem abs_ℓs_sub_le (z w : E) : |ℓs z - ℓs w| ≤ 8 / 3 * ‖z - w‖ := by
  have h1 := Period.E.abs_apply_le_norm (z - w) 1
  have h2 := Period.E.abs_apply_le_norm (z - w) (-2)
  simp only [Period.E.sub_apply] at h1 h2
  unfold ℓs
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The approximate fixed point of a certificate. -/
noncomputable def xt (c : RPCert) : E := op c.V c.P.S one

/-- **Soundness of a point certificate.** -/
theorem point_sound (c : RPCert) (hok : c.ok = true) (T τ : ℝ) (hτ : Contr T τ)
    (h1 : |τ - 2 ^ c.P.kA * ((c.P.a1 : ℝ) / c.P.b1)| ≤ c.P.h)
    (h2 : |T - τ - 2 ^ c.P.kB * ((c.P.a2 : ℝ) / c.P.b2)| ≤ c.P.h) :
    ‖xstar T τ - xt c‖ ≤ (c.eps : ℝ) ∧ |strain T τ - (c.sv : ℝ)| ≤ (c.sb : ℝ) := by
  unfold RPCert.ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hB, hns⟩, hmul⟩, hlin⟩, hw1, hw2, hw3, hw4⟩, hD⟩, hV⟩, hV0⟩, hmulE⟩, hZ⟩, hnE⟩ := hok
  have hS : 0 < c.P.S := by
    unfold RPar.okM at hM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
    exact hM.2.1
  have hSr : (0 : ℝ) < c.P.S := by exact_mod_cast hS
  obtain ⟨sM, sE⟩ := RM_sound c.P hM τ (T - τ) h1 h2
  rw [hB, hns] at sM sE
  -- the approximate fixed point
  have hx0 : xt c 0 = 1 := by
    unfold xt
    rw [op_one_apply hV, hV0]
    push_cast
    exact div_self hSr.ne'
  have hxn : ‖xt c‖ ≤ (c.xn : ℝ) := by
    unfold xt RPCert.xn
    push_cast
    exact norm_op_one_le hV _
  -- residual with the table
  have hX : op c.X (c.P.S * c.P.S) = (op c.P.M.T c.P.S).comp (op c.V c.P.S) := op_mul hmul _ _
  have hDop : op c.D (c.P.S * c.P.S) one = op c.P.M.T c.P.S (xt c) - xt c := by
    have := op_lin hlin (c.P.S * c.P.S)
    rw [op_neg, op_widen c.V _ _ _ hw1 hw2 hw3 hw4, op_scale c.V c.P.S c.P.S, hX] at this
    unfold RPCert.D xt
    rw [this]
    simp only [Nat.cast_one, one_smul, smul_neg, smul_smul, mul_inv_cancel₀ hSr.ne']
    rfl
  have hres0 : ‖op c.P.M.T c.P.S (xt c) - xt c‖ ≤ (c.D.rsMax : ℝ) / (c.P.S * c.P.S) := by
    rw [← hDop]
    have := norm_op_one_le hD (c.P.S * c.P.S)
    push_cast at this
    exact this
  have hres : ‖Mτ T τ (xt c) - xt c‖ ≤ (c.res : ℝ) := by
    have e : Mτ T τ (xt c) - xt c
        = (Mτ T τ - op c.P.M.T c.P.S) (xt c) + (op c.P.M.T c.P.S (xt c) - xt c) := by
      simp only [ContinuousLinearMap.sub_apply]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    have h3 : ‖(Mτ T τ - op c.P.M.T c.P.S) (xt c)‖ ≤ (c.P.M.err : ℝ) * (c.xn : ℝ) :=
      le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul sM hxn (norm_nonneg _) (le_trans (norm_nonneg _) sM))
    have er : (c.res : ℝ)
        = (c.D.rsMax : ℝ) / (c.P.S * c.P.S) + (c.P.M.err : ℝ) * (c.xn : ℝ) := by
      unfold RPCert.res; push_cast; ring
    rw [er]
    linarith [h3, hres0]
  have heps : ‖xstar T τ - xt c‖ ≤ (c.eps : ℝ) := by
    refine le_trans (xstar_apost hτ (xt c) hx0) ?_
    have ee : (c.eps : ℝ) = 141 * (c.res : ℝ) / (1 - 9 / 10) := by
      unfold RPCert.eps; push_cast; ring
    rw [ee]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  refine ⟨heps, ?_⟩
  -- the strain
  have hZop : op c.Z (c.P.S * c.P.S) one = op c.P.E1.T c.P.S (xt c) := by
    have : op c.Z (c.P.S * c.P.S) = (op c.P.E1.T c.P.S).comp (op c.V c.P.S) := op_mul hmulE _ _
    rw [this]; rfl
  have hsv : ℓs (op c.P.E1.T c.P.S (xt c)) = (c.sv : ℝ) := by
    rw [← hZop]
    unfold ℓs RPCert.sv
    rw [op_one_apply hZ, op_one_apply hZ]
    push_cast
    ring
  have hEn : ‖op c.P.E1.T c.P.S‖ ≤ (c.P.E1.T.nrmF : ℝ) / c.P.S := by
    refine le_trans (norm_op_le _ _) ?_
    have h' : (c.P.E1.T.nrm : ℝ) ≤ (c.P.E1.T.nrmF : ℝ) := by exact_mod_cast Tab.nrm_le_nrmF hnE
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
  set Eτ := NormedSpace.exp (τ • genOp (2 ^ 256) (-1)) with hEτ
  have hEτn : ‖Eτ‖ ≤ (c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ) := by
    have : Eτ = op c.P.E1.T c.P.S + (Eτ - op c.P.E1.T c.P.S) := by abel
    rw [this]
    exact le_trans (norm_add_le _ _) (add_le_add hEn sE)
  have hz : ‖zstar T τ - op c.P.E1.T c.P.S (xt c)‖
      ≤ (c.P.E1.err : ℝ) * (c.xn : ℝ)
        + ((c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ)) * (c.eps : ℝ) := by
    have e : zstar T τ - op c.P.E1.T c.P.S (xt c)
        = (Eτ - op c.P.E1.T c.P.S) (xt c) + Eτ (xstar T τ - xt c) := by
      unfold zstar
      simp only [ContinuousLinearMap.sub_apply, map_sub]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · exact le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul sE hxn (norm_nonneg _) (le_trans (norm_nonneg _) sE))
    · exact le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul hEτn heps (norm_nonneg _) (le_trans (norm_nonneg _) hEτn))
  unfold strain
  rw [← hsv]
  refine le_trans (abs_ℓs_sub_le _ _) ?_
  have es : (c.sb : ℝ) = 8 / 3 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)
      + ((c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ)) * (c.eps : ℝ)) := by
    unfold RPCert.sb; push_cast; ring
  rw [es]
  linarith

end LatticeFracture.Range

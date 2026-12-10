/-
Certificate at one switch time (or uniformly on a small interval): an approximate fixed point
`x̃` (a diagonal table applied to the constant sequence), its residual, the resulting bound for
the distance to the true periodic orbit, and an enclosure of the strain of bond `-2` at the
switch.
-/
import LatticeFracture.Period.Orbit
import LatticeFracture.Period.Vec

namespace LatticeFracture.Cert

/-- Window of rows for a product. -/
def mulWin (A C : Tab) : ℤ × ℕ :=
  let lo := min A.lo (C.lo - (A.off + A.len - 1))
  let hi := max (A.lo + A.rows.length) (C.lo + C.rows.length - A.off)
  (lo, (hi - lo).toNat)

structure PCert where
  P : Par
  V : Tab

namespace PCert

def MA : ℕ := 2 ^ 68 - 1
def MV : ℕ := 2 ^ 65 - 1

/-- Period-map table times `x̃`. -/
def X (c : PCert) : Tab := c.P.M.T.mul c.V (mulWin c.P.M.T c.V).1 (mulWin c.P.M.T c.V).2

def MX (c : PCert) : ℕ := up (c.P.M.T.len * (MA * MV))

/-- Residual table `M x̃ - x̃` at scale `S²`. -/
def D (c : PCert) : Tab :=
  Tab.lin 1 c.X c.P.S (c.V.widen (mulWin c.P.M.T c.V).1 (mulWin c.P.M.T c.V).2).neg

/-- Phase-A flow table times `x̃`: the state at the switch. -/
def Z (c : PCert) : Tab := c.P.E1.T.mul c.V (mulWin c.P.E1.T c.V).1 (mulWin c.P.E1.T c.V).2

/-- Bound for `‖x̃‖`. -/
def xn (c : PCert) : ℚ := (c.V.rsMax : ℚ) / c.P.S

/-- Bound for the residual `‖M x̃ - x̃‖` with the true period map. -/
def res (c : PCert) : ℚ := (c.D.rsMax : ℚ) / (c.P.S * c.P.S) + c.P.M.err * c.xn

/-- Bound for the distance of `x̃` to the periodic orbit. -/
def eps (c : PCert) : ℚ := 141 * c.res / (1 - 807 / 1000)

/-- Strain of bond `-2` at the switch, computed from the tables. -/
def sv (c : PCert) : ℚ :=
  (5 / 3 * c.Z.rsum (-2) - 25 / 9 * c.Z.rsum (-4)) / (c.P.S * c.P.S)

/-- Error bound for `sv`. -/
def sb (c : PCert) : ℚ :=
  40 / 9 * (c.P.E1.err * c.xn + ((c.P.E1.T.nrmF : ℚ) / c.P.S + c.P.E1.err) * c.eps)

def ok (c : PCert) : Bool :=
  c.P.okM && decide (c.P.B = 2 ^ 256)
    && c.P.M.T.mulOK c.V (mulWin c.P.M.T c.V).1 (mulWin c.P.M.T c.V).2 MA MV
    && Tab.linOK 1 c.X c.P.S (c.V.widen (mulWin c.P.M.T c.V).1 (mulWin c.P.M.T c.V).2).neg c.MX MV
    && decide (2 ≤ c.V.rows.length ∧ 2 ≤ (mulWin c.P.M.T c.V).2 ∧ (mulWin c.P.M.T c.V).1 ≤ c.V.lo
      ∧ c.V.lo + c.V.rows.length ≤ (mulWin c.P.M.T c.V).1 + (mulWin c.P.M.T c.V).2)
    && c.D.vecOK (up (c.MX + c.P.S * MV)) && c.V.vecOK MV && decide (c.V.rsum 0 = c.P.S)
    && c.P.E1.T.mulOK c.V (mulWin c.P.E1.T c.V).1 (mulWin c.P.E1.T c.V).2 MA MV
    && c.Z.vecOK (up (c.P.E1.T.len * (MA * MV))) && c.P.E1.T.nrmOK c.P.E1.T MA MA

end PCert

end LatticeFracture.Cert

namespace LatticeFracture.Period

open LatticeFracture.Cert

/-- Strain functional of bond `-2` in weighted coordinates: `u₋₁ - u₋₂`. -/
noncomputable def ℓs (z : E) : ℝ := 5 / 3 * z (-2) - 25 / 9 * z (-4)

theorem abs_ℓs_sub_le (z w : E) : |ℓs z - ℓs w| ≤ 40 / 9 * ‖z - w‖ := by
  have h1 := E.abs_apply_le_norm (z - w) (-2)
  have h2 := E.abs_apply_le_norm (z - w) (-4)
  simp only [E.sub_apply] at h1 h2
  unfold ℓs
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- State at the switch on the periodic orbit, and the strain of bond `-2` there. -/
noncomputable def zstar (τ : ℝ) : E := NormedSpace.exp (τ • genOp (2 ^ 256) (-2)) (xstar τ)

noncomputable def strain (τ : ℝ) : ℝ := ℓs (zstar τ)

/-- The approximate fixed point of a certificate. -/
noncomputable def xt (c : PCert) : E := op c.V c.P.S one

/-- **Soundness of a point certificate.** -/
theorem point_sound (c : PCert) (hok : c.ok = true) (τ : ℝ) (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9)
    (h1 : |τ - 4 * ((c.P.a1 : ℝ) / c.P.b1)| ≤ c.P.h)
    (h2 : |20 / 19 - τ - 16 * ((c.P.a2 : ℝ) / c.P.b2)| ≤ c.P.h) :
    ‖xstar τ - xt c‖ ≤ (c.eps : ℝ) ∧ |strain τ - (c.sv : ℝ)| ≤ (c.sb : ℝ) := by
  unfold PCert.ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hB⟩, hmul⟩, hlin⟩, hw1, hw2, hw3, hw4⟩, hD⟩, hV⟩, hV0⟩, hmulE⟩, hZ⟩, hnE⟩ := hok
  have hS : 0 < c.P.S := by
    unfold Par.okM at hM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
    exact hM.2.1
  have hSr : (0 : ℝ) < c.P.S := by exact_mod_cast hS
  obtain ⟨sM, sE⟩ := M_sound c.P hM τ (20 / 19 - τ) h1 h2
  rw [hB] at sM sE
  -- the approximate fixed point
  have hx0 : xt c 0 = 1 := by
    unfold xt
    rw [op_one_apply hV, hV0]
    push_cast
    exact div_self hSr.ne'
  have hxn : ‖xt c‖ ≤ (c.xn : ℝ) := by
    unfold xt PCert.xn
    push_cast
    exact norm_op_one_le hV _
  -- residual with the table
  have hX : op c.X (c.P.S * c.P.S) = (op c.P.M.T c.P.S).comp (op c.V c.P.S) := op_mul hmul _ _
  have hDop : op c.D (c.P.S * c.P.S) one = op c.P.M.T c.P.S (xt c) - xt c := by
    have := op_lin hlin (c.P.S * c.P.S)
    rw [op_neg, op_widen c.V _ _ _ hw1 hw2 hw3 hw4, op_scale c.V c.P.S c.P.S, hX] at this
    unfold PCert.D xt
    rw [this]
    simp only [Nat.cast_one, one_smul, smul_neg, smul_smul, mul_inv_cancel₀ hSr.ne']
    rfl
  have hres0 : ‖op c.P.M.T c.P.S (xt c) - xt c‖ ≤ (c.D.rsMax : ℝ) / (c.P.S * c.P.S) := by
    rw [← hDop]
    have := norm_op_one_le hD (c.P.S * c.P.S)
    push_cast at this
    exact this
  have hres : ‖Mτ τ (xt c) - xt c‖ ≤ (c.res : ℝ) := by
    have e : Mτ τ (xt c) - xt c
        = (Mτ τ - op c.P.M.T c.P.S) (xt c) + (op c.P.M.T c.P.S (xt c) - xt c) := by
      simp only [ContinuousLinearMap.sub_apply]; abel
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    have h3 : ‖(Mτ τ - op c.P.M.T c.P.S) (xt c)‖ ≤ (c.P.M.err : ℝ) * (c.xn : ℝ) :=
      le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul sM hxn (norm_nonneg _) (le_trans (norm_nonneg _) sM))
    have er : (c.res : ℝ)
        = (c.D.rsMax : ℝ) / (c.P.S * c.P.S) + (c.P.M.err : ℝ) * (c.xn : ℝ) := by
      unfold PCert.res; push_cast; ring
    rw [er]
    linarith [h3, hres0]
  have heps : ‖xstar τ - xt c‖ ≤ (c.eps : ℝ) := by
    refine le_trans (xstar_apost hτ (xt c) hx0) ?_
    have ee : (c.eps : ℝ) = 141 * (c.res : ℝ) / (1 - 807 / 1000) := by
      unfold PCert.eps; push_cast; ring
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
    unfold ℓs PCert.sv
    rw [op_one_apply hZ, op_one_apply hZ]
    push_cast
    ring
  have hEn : ‖op c.P.E1.T c.P.S‖ ≤ (c.P.E1.T.nrmF : ℝ) / c.P.S := by
    refine le_trans (norm_op_le _ _) ?_
    have h' : (c.P.E1.T.nrm : ℝ) ≤ (c.P.E1.T.nrmF : ℝ) := by exact_mod_cast Tab.nrm_le_nrmF hnE
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
  set Eτ := NormedSpace.exp (τ • genOp (2 ^ 256) (-2)) with hEτ
  have hEτn : ‖Eτ‖ ≤ (c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ) := by
    have : Eτ = op c.P.E1.T c.P.S + (Eτ - op c.P.E1.T c.P.S) := by abel
    rw [this]
    exact le_trans (norm_add_le _ _) (add_le_add hEn sE)
  have hz : ‖zstar τ - op c.P.E1.T c.P.S (xt c)‖
      ≤ (c.P.E1.err : ℝ) * (c.xn : ℝ)
        + ((c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ)) * (c.eps : ℝ) := by
    have e : zstar τ - op c.P.E1.T c.P.S (xt c)
        = (Eτ - op c.P.E1.T c.P.S) (xt c) + Eτ (xstar τ - xt c) := by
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
  have es : (c.sb : ℝ) = 40 / 9 * ((c.P.E1.err : ℝ) * (c.xn : ℝ)
      + ((c.P.E1.T.nrmF : ℝ) / c.P.S + (c.P.E1.err : ℝ)) * (c.eps : ℝ)) := by
    unfold PCert.sb; push_cast; ring
  rw [es]
  linarith

end LatticeFracture.Period

/-
Certificates on a line of periods and switch times.  Four point certificates at equally
spaced nodes of a line `τ = τ₁ + κq u`, `T - τ = t₂₁ + κp u` (`u = -3, -1, 1, 3`) give, for
every `u ∈ [-3, 3]`, an approximate fixed point of the period map (the cubic interpolant of
the four vectors) with a small residual: the residual is a cubic polynomial in `u` up to a
tiny error, and it is small at the nodes.  The same holds for the strain of the switching
bond at the switch.
-/
import LatticeFracture.Range.Near

namespace LatticeFracture.Range

open LatticeFracture.Cert
open LatticeFracture.Period (E genOp shiftOp op one op_one_apply norm_op_one_le op_lin op_neg
  exp_add_smul norm_genOp_le norm_exp_le_of exp_apply_zero cubic Cub)

/-- `a X + b Y - (c Z + d W)` for vector tables. -/
def comb (a : ℕ) (X : Tab) (b : ℕ) (Y : Tab) (c : ℕ) (Z : Tab) (d : ℕ) (W : Tab) : Tab :=
  Tab.lin 1 (Tab.lin a X b Y) 1 (Tab.lin c Z d W).neg

def combOK (a : ℕ) (X : Tab) (b : ℕ) (Y : Tab) (c : ℕ) (Z : Tab) (d : ℕ) (W : Tab) (M : ℕ) :
    Bool :=
  Tab.linOK a X b Y PCert.MV PCert.MV && Tab.linOK c Z d W PCert.MV PCert.MV
    && Tab.linOK 1 (Tab.lin a X b Y) 1 (Tab.lin c Z d W).neg M M
    && (comb a X b Y c Z d W).vecOK (2 * M + 1)

/-- Nominal durations of the two phases of a parameter set. -/
def RPar.τn (P : RPar) : ℚ := 2 ^ P.kA * ((P.a1 : ℚ) / P.b1)
def RPar.t2n (P : RPar) : ℚ := 2 ^ P.kB * ((P.a2 : ℚ) / P.b2)

/-- Line certificate: point certificates at the nodes `u = -3, -1, 1, 3`, the centre
`(τ1, t21)` and the direction `(κq, κp)` of the line, and a reference value `m` for the
strain of the switching bond at the switch. -/
structure LCert where
  n0 : RPCert
  n1 : RPCert
  n2 : RPCert
  n3 : RPCert
  τ1 : ℚ
  t21 : ℚ
  κq : ℚ
  κp : ℚ
  m : ℚ
  /-- Bounds for the node data: norm of the vectors, residuals, norm of the flow of phase A,
  deviation of the strain from `m`. -/
  bx : ℚ
  br : ℚ
  be : ℚ
  bs : ℚ
  /-- Bounds for the coefficients of the interpolant. -/
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ

namespace LCert

def S (c : LCert) : ℕ := c.n0.P.S

/-- `48 C₁`, `16 C₂`, `48 C₃` for the coefficients of the cubic interpolant. -/
def T1 (c : LCert) : Tab := comb 1 c.n0.V 27 c.n2.V 27 c.n1.V 1 c.n3.V
def T2 (c : LCert) : Tab := comb 1 c.n0.V 1 c.n3.V 1 c.n1.V 1 c.n2.V
def T3 (c : LCert) : Tab := comb 3 c.n1.V 1 c.n3.V 1 c.n0.V 3 c.n2.V

/-- Bounds for the coefficients of the interpolant. -/
def X (c : LCert) : CB := ⟨5 / 4 * c.bx, c.c1, c.c2, c.c3, 0⟩

def ζq (c : LCert) : ℚ := |c.κq| * Par.alpha
def ζp (c : LCert) : ℚ := |c.κp| * Par.alpha

/-- Bound for the flow of phase A up to the switch time of the centre. -/
def N1 (c : LCert) : ℚ :=
  (1 + 2 * c.ζq) * c.be

/-- Bounds for the state at the switch along the line. -/
def Bz (c : LCert) : CB := (c.X.map c.N1).exp c.ζq

/-- Bounds for the residual along the line. -/
def BG (c : LCert) : CB := ((c.Bz.exp c.ζp).map (11 / 5)).sub c.X

/-- Residual of the interpolant on the whole line. -/
def res (c : LCert) : ℚ := 22 * (c.br + c.BG.r) + c.BG.r

def sdN (n : RPCert) (m : ℚ) : ℚ := |n.sv - m| + 8 / 3 * (n.P.E1.err * n.xn)

/-- Deviation of the strain at the switch from `m` on the whole line. -/
def sdev (c : LCert) : ℚ := 22 * (c.bs + 8 / 3 * c.Bz.r) + 8 / 3 * c.Bz.r

/-- The check of one node: the point certificate and the literal bounds. -/
def nodeOK (n : RPCert) (m bx br be bs : ℚ) : Bool :=
  n.ok && decide (n.P.h = 0) && decide (n.xn ≤ bx) && decide (n.res ≤ br)
    && decide ((n.P.E1.T.nrmF : ℚ) / n.P.S + n.P.E1.err ≤ be) && decide (sdN n m ≤ bs)

/-- The check of the coefficient tables of the interpolant. -/
def okV (c : LCert) : Bool :=
  combOK 1 c.n0.V 27 c.n2.V 27 c.n1.V 1 c.n3.V (2 ^ 70 - 1)
    && combOK 1 c.n0.V 1 c.n3.V 1 c.n1.V 1 c.n2.V (2 ^ 70 - 1)
    && combOK 3 c.n1.V 1 c.n3.V 1 c.n0.V 3 c.n2.V (2 ^ 70 - 1)
    && decide ((c.T1.rsMax : ℚ) / (48 * c.S) ≤ c.c1 ∧ (c.T2.rsMax : ℚ) / (16 * c.S) ≤ c.c2
      ∧ (c.T3.rsMax : ℚ) / (48 * c.S) ≤ c.c3)

/-- The light checks: the nodes lie on the line. -/
def okR (c : LCert) : Bool :=
  decide (c.n1.P.S = c.n0.P.S ∧ c.n2.P.S = c.n0.P.S ∧ c.n3.P.S = c.n0.P.S)
    && decide (c.n0.P.τn = c.τ1 + c.κq * (-3) ∧ c.n1.P.τn = c.τ1 + c.κq * (-1)
      ∧ c.n2.P.τn = c.τ1 + c.κq * 1 ∧ c.n3.P.τn = c.τ1 + c.κq * 3)
    && decide (c.n0.P.t2n = c.t21 + c.κp * (-3) ∧ c.n1.P.t2n = c.t21 + c.κp * (-1)
      ∧ c.n2.P.t2n = c.t21 + c.κp * 1 ∧ c.n3.P.t2n = c.t21 + c.κp * 3)
    && decide (3 * c.ζq ≤ 1 ∧ 6 * c.ζp ≤ 5 ∧ 0 ≤ c.t21 ∧ c.t21 * Par.alpha ≤ 3 / 5)

end LCert

private theorem hB : 1535 < 2 ^ 256 := by norm_num

theorem comb_sound {a b c d : ℕ} {X Y Z W : Tab} {M : ℕ}
    (h : combOK a X b Y c Z d W M = true) (S : ℕ) :
    op (comb a X b Y c Z d W) S one
        = (a : ℝ) • op X S one + (b : ℝ) • op Y S one
          - ((c : ℝ) • op Z S one + (d : ℝ) • op W S one)
      ∧ ‖op (comb a X b Y c Z d W) S one‖ ≤ ((comb a X b Y c Z d W).rsMax : ℝ) / S := by
  unfold combOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, norm_op_one_le h4 S⟩
  unfold comb
  rw [op_lin h3, op_neg, op_lin h1, op_lin h2]
  simp only [Nat.cast_one, one_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply]
  abel

/-- The facts of a point certificate without tolerance, at its nominal durations. -/
theorem node_facts (n : RPCert) (hok : n.ok = true) (hh : n.P.h = 0) :
    xt n 0 = 1 ∧ ‖xt n‖ ≤ (n.xn : ℝ)
    ∧ ‖Mτ ((n.P.τn : ℝ) + (n.P.t2n : ℝ)) (n.P.τn : ℝ) (xt n) - xt n‖ ≤ (n.res : ℝ)
    ∧ ‖NormedSpace.exp ((n.P.τn : ℝ) • genOp (2 ^ 256) (-1))‖
        ≤ (n.P.E1.T.nrmF : ℝ) / n.P.S + (n.P.E1.err : ℝ)
    ∧ ∀ m : ℚ, |ℓs (NormedSpace.exp ((n.P.τn : ℝ) • genOp (2 ^ 256) (-1)) (xt n)) - (m : ℝ)|
        ≤ (LCert.sdN n m : ℝ) := by
  have h1 : |(n.P.τn : ℝ) - 2 ^ n.P.kA * ((n.P.a1 : ℝ) / n.P.b1)| ≤ (n.P.h : ℝ) := by
    rw [hh]; unfold RPar.τn; push_cast; simp
  have h2 : |(n.P.τn : ℝ) + (n.P.t2n : ℝ) - (n.P.τn : ℝ) - 2 ^ n.P.kB * ((n.P.a2 : ℝ) / n.P.b2)|
      ≤ (n.P.h : ℝ) := by
    rw [hh]; unfold RPar.t2n; push_cast; simp
  obtain ⟨hx0, hxn, hres, -, sE, hEn, hsv⟩ := point_facts n hok _ _ h1 h2
  refine ⟨hx0, hxn, hres, ?_, fun m => ?_⟩
  · have e : NormedSpace.exp ((n.P.τn : ℝ) • genOp (2 ^ 256) (-1))
        = op n.P.E1.T n.P.S
          + (NormedSpace.exp ((n.P.τn : ℝ) • genOp (2 ^ 256) (-1)) - op n.P.E1.T n.P.S) := by abel
    rw [e]
    refine le_trans (norm_add_le _ _) (add_le_add hEn sE)
  · set z := NormedSpace.exp ((n.P.τn : ℝ) • genOp (2 ^ 256) (-1)) (xt n) with hz
    have hzd : ‖z - op n.P.E1.T n.P.S (xt n)‖ ≤ (n.P.E1.err : ℝ) * (n.xn : ℝ) := by
      have e : z - op n.P.E1.T n.P.S (xt n)
          = (NormedSpace.exp ((n.P.τn : ℝ) • genOp (2 ^ 256) (-1)) - op n.P.E1.T n.P.S) (xt n) := by
        simp only [ContinuousLinearMap.sub_apply, hz]
      rw [e]
      exact le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul sE hxn (norm_nonneg _) (le_trans (norm_nonneg _) sE))
    have t1 := abs_ℓs_sub_le z (op n.P.E1.T n.P.S (xt n))
    rw [hsv] at t1
    have e : ℓs z - (m : ℝ) = (ℓs z - (n.sv : ℝ)) + ((n.sv : ℝ) - (m : ℝ)) := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    unfold LCert.sdN
    push_cast
    have := mul_le_mul_of_nonneg_left hzd (by norm_num : (0 : ℝ) ≤ 8 / 3)
    linarith

/-- The facts of a checked node, with the literal bounds. -/
theorem nodeOK_facts (n : RPCert) (m bx br be bs : ℚ) (h : LCert.nodeOK n m bx br be bs = true) :
    xt n 0 = 1 ∧ ‖xt n‖ ≤ (bx : ℝ)
    ∧ ‖Mτ ((n.P.τn : ℝ) + (n.P.t2n : ℝ)) (n.P.τn : ℝ) (xt n) - xt n‖ ≤ (br : ℝ)
    ∧ ‖NormedSpace.exp ((n.P.τn : ℝ) • genOp (2 ^ 256) (-1))‖ ≤ (be : ℝ)
    ∧ |ℓs (NormedSpace.exp ((n.P.τn : ℝ) • genOp (2 ^ 256) (-1)) (xt n)) - (m : ℝ)| ≤ (bs : ℝ)
    ∧ (0 : ℝ) < n.P.S := by
  unfold LCert.nodeOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨k, hh⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨x0, xn, r, e, s⟩ := node_facts n k hh
  have hS : (0 : ℝ) < n.P.S := by
    have hM := k
    unfold RPCert.ok at hM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
    have hM' := hM.1.1.1.1.1.1.1.1.1.1
    unfold RPar.okM at hM'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hM'
    exact_mod_cast hM'.2.1
  refine ⟨x0, le_trans xn (by exact_mod_cast h1), le_trans r (by exact_mod_cast h2),
    le_trans e ?_, le_trans (s m) (by exact_mod_cast h4), hS⟩
  have : (((n.P.E1.T.nrmF : ℚ) / n.P.S + n.P.E1.err : ℚ) : ℝ) ≤ (be : ℝ) := by exact_mod_cast h3
  push_cast at this
  exact this

namespace LCert

/-- Coefficients of the cubic interpolant of the four approximate fixed points. -/
noncomputable def C0 (c : LCert) : E :=
  (1 / 48 : ℝ) • ((27 : ℝ) • xt c.n1 + (27 : ℝ) • xt c.n2 - ((3 : ℝ) • xt c.n0 + (3 : ℝ) • xt c.n3))
noncomputable def C1 (c : LCert) : E :=
  (1 / 48 : ℝ) • (xt c.n0 + (27 : ℝ) • xt c.n2 - ((27 : ℝ) • xt c.n1 + xt c.n3))
noncomputable def C2 (c : LCert) : E :=
  (1 / 16 : ℝ) • (xt c.n0 + xt c.n3 - (xt c.n1 + xt c.n2))
noncomputable def C3 (c : LCert) : E :=
  (1 / 48 : ℝ) • ((3 : ℝ) • xt c.n1 + xt c.n3 - (xt c.n0 + (3 : ℝ) • xt c.n2))

/-- The interpolant: the approximate fixed point at the parameter `u`. -/
noncomputable def xl (c : LCert) (u : ℝ) : E := cubic c.C0 c.C1 c.C2 c.C3 u

theorem xl_n0 (c : LCert) : c.xl (-3) = xt c.n0 := by
  unfold xl cubic C0 C1 C2 C3; module
theorem xl_n1 (c : LCert) : c.xl (-1) = xt c.n1 := by
  unfold xl cubic C0 C1 C2 C3; module
theorem xl_n2 (c : LCert) : c.xl 1 = xt c.n2 := by
  unfold xl cubic C0 C1 C2 C3; module
theorem xl_n3 (c : LCert) : c.xl 3 = xt c.n3 := by
  unfold xl cubic C0 C1 C2 C3; module

/-- Bound for the orbit distance from the interpolant, for switch times within `hb` of the
line. -/
def epsL (c : LCert) (hb : ℚ) : ℚ :=
  1410 * (c.res + 3 * (5 * (hb * Par.alpha) ^ 2 * c.Bz.sup + hb * (3 / 4) * (|c.m - 1| + c.sdev)))

end LCert

/-- **Soundness of a line certificate.**  For every `u ∈ [-3, 3]` the interpolant has constant
coordinate 1, a small residual under the period map with the durations `τ₁ + κq u` and
`t₂₁ + κp u`, and its state at the switch is bounded with the strain of the switching bond
within `sdev` of `m`. -/
theorem line_sound (c : LCert) (k0 : LCert.nodeOK c.n0 c.m c.bx c.br c.be c.bs = true)
    (k1 : LCert.nodeOK c.n1 c.m c.bx c.br c.be c.bs = true)
    (k2 : LCert.nodeOK c.n2 c.m c.bx c.br c.be c.bs = true)
    (k3 : LCert.nodeOK c.n3 c.m c.bx c.br c.be c.bs = true)
    (hv : c.okV = true) (hok : c.okR = true) (u : ℝ) (hu : |u| ≤ 3) :
    c.xl u 0 = 1
    ∧ ‖Mτ ((c.τ1 : ℝ) + c.κq * u + ((c.t21 : ℝ) + c.κp * u)) ((c.τ1 : ℝ) + c.κq * u) (c.xl u)
        - c.xl u‖ ≤ (c.res : ℝ)
    ∧ ‖NormedSpace.exp (((c.τ1 : ℝ) + c.κq * u) • genOp (2 ^ 256) (-1)) (c.xl u)‖
        ≤ (c.Bz.sup : ℝ)
    ∧ |ℓs (NormedSpace.exp (((c.τ1 : ℝ) + c.κq * u) • genOp (2 ^ 256) (-1)) (c.xl u)) - (c.m : ℝ)|
        ≤ (c.sdev : ℝ)
    ∧ ‖NormedSpace.exp (((c.τ1 : ℝ) + c.κq * u) • genOp (2 ^ 256) (-1))‖
        ≤ ((1 + 6 * c.ζq) * c.N1 : ℚ)
    ∧ (∀ v : ℝ, |v| ≤ 3 → ‖c.xl u - c.xl v‖ ≤ |u - v| * (c.X.lip : ℝ))
    ∧ ‖c.xl u‖ ≤ (c.X.sup : ℝ) := by
  unfold LCert.okR at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hS1, hS2, hS3⟩, hτ0, hτ1, hτ2, hτ3⟩, ht0, ht1, ht2, ht3⟩, hζq3, hζp, ht21, ht21α⟩ := hok
  unfold LCert.okV at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, hl1, hl2, hl3⟩ := hv
  obtain ⟨x00, xn0, r0, -, s0, hSp⟩ := nodeOK_facts _ _ _ _ _ _ k0
  obtain ⟨x10, xn1, r1, e1, s1, -⟩ := nodeOK_facts _ _ _ _ _ _ k1
  obtain ⟨x20, xn2, r2, -, s2, -⟩ := nodeOK_facts _ _ _ _ _ _ k2
  obtain ⟨x30, xn3, r3, -, s3, -⟩ := nodeOK_facts _ _ _ _ _ _ k3
  have hζq : 6 * c.ζq ≤ 5 := by linarith
  set A := genOp (2 ^ 256) (-1) with hA
  set Bo := genOp (2 ^ 256) 0 with hBo
  have nA : ‖A‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inl rfl))
  have nB : ‖Bo‖ ≤ 437 / 100 := norm_genOp_le (Or.inr (Or.inr rfl))
  have one_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  -- the coefficients
  have v0 : xt c.n0 = op c.n0.V c.S one := rfl
  have v1 : xt c.n1 = op c.n1.V c.S one := by unfold xt LCert.S; rw [hS1]
  have v2 : xt c.n2 = op c.n2.V c.S one := by unfold xt LCert.S; rw [hS2]
  have v3 : xt c.n3 = op c.n3.V c.S one := by unfold xt LCert.S; rw [hS3]
  have hSpos : (0 : ℝ) < c.S := hSp
  obtain ⟨q1, q1n⟩ := comb_sound hc1 c.S
  obtain ⟨q2, q2n⟩ := comb_sound hc2 c.S
  obtain ⟨q3, q3n⟩ := comb_sound hc3 c.S
  have b0 : ‖c.C0‖ ≤ (c.X.b0 : ℝ) := by
    unfold LCert.C0 LCert.X
    push_cast
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 48)]
    have t : ‖(27 : ℝ) • xt c.n1 + (27 : ℝ) • xt c.n2 - ((3 : ℝ) • xt c.n0 + (3 : ℝ) • xt c.n3)‖
        ≤ 27 * (c.bx : ℝ) + 27 * (c.bx : ℝ) + (3 * (c.bx : ℝ) + 3 * (c.bx : ℝ)) := by
      refine le_trans (norm_sub_le _ _) (add_le_add (le_trans (norm_add_le _ _) ?_)
        (le_trans (norm_add_le _ _) ?_))
      · rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 27)]
        linarith
      · rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
    linarith
  have b1 : ‖c.C1‖ ≤ (c.X.b1 : ℝ) := by
    have e : c.C1 = (1 / 48 : ℝ) • op c.T1 c.S one := by
      unfold LCert.C1 LCert.T1; rw [q1, ← v0, ← v1, ← v2, ← v3]; simp
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 48)]
    have : ‖op c.T1 c.S one‖ ≤ (c.T1.rsMax : ℝ) / c.S := q1n
    have hl : (((c.T1.rsMax : ℚ) / (48 * c.S) : ℚ) : ℝ) ≤ (c.c1 : ℝ) := by exact_mod_cast hl1
    push_cast at hl
    show _ ≤ (c.c1 : ℝ)
    calc 1 / 48 * ‖op c.T1 c.S one‖ ≤ 1 / 48 * ((c.T1.rsMax : ℝ) / c.S) := by linarith
      _ = (c.T1.rsMax : ℝ) / (48 * c.S) := by field_simp
      _ ≤ _ := hl
  have b2 : ‖c.C2‖ ≤ (c.X.b2 : ℝ) := by
    have e : c.C2 = (1 / 16 : ℝ) • op c.T2 c.S one := by
      unfold LCert.C2 LCert.T2; rw [q2, ← v0, ← v1, ← v2, ← v3]; simp
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    have : ‖op c.T2 c.S one‖ ≤ (c.T2.rsMax : ℝ) / c.S := q2n
    have hl : (((c.T2.rsMax : ℚ) / (16 * c.S) : ℚ) : ℝ) ≤ (c.c2 : ℝ) := by exact_mod_cast hl2
    push_cast at hl
    show _ ≤ (c.c2 : ℝ)
    calc 1 / 16 * ‖op c.T2 c.S one‖ ≤ 1 / 16 * ((c.T2.rsMax : ℝ) / c.S) := by linarith
      _ = (c.T2.rsMax : ℝ) / (16 * c.S) := by field_simp
      _ ≤ _ := hl
  have b3 : ‖c.C3‖ ≤ (c.X.b3 : ℝ) := by
    have e : c.C3 = (1 / 48 : ℝ) • op c.T3 c.S one := by
      unfold LCert.C3 LCert.T3; rw [q3, ← v0, ← v1, ← v2, ← v3]; simp
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 48)]
    have : ‖op c.T3 c.S one‖ ≤ (c.T3.rsMax : ℝ) / c.S := q3n
    have hl : (((c.T3.rsMax : ℚ) / (48 * c.S) : ℚ) : ℝ) ≤ (c.c3 : ℝ) := by exact_mod_cast hl3
    push_cast at hl
    show _ ≤ (c.c3 : ℝ)
    calc 1 / 48 * ‖op c.T3 c.S one‖ ≤ 1 / 48 * ((c.T3.rsMax : ℝ) / c.S) := by linarith
      _ = (c.T3.rsMax : ℝ) / (48 * c.S) := by field_simp
      _ ≤ _ := hl
  have cx : Cub c.xl c.X := Cub.of_cubic c.C0 c.C1 c.C2 c.C3 _ _ _ _ b0 b1 b2 b3
  -- the flow of phase A at the centre
  have hζq' : ‖(c.κq : ℝ) • A‖ ≤ (c.ζq : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs]
    unfold LCert.ζq Par.alpha; push_cast
    exact mul_le_mul_of_nonneg_left nA (abs_nonneg _)
  have hζp' : ‖(c.κp : ℝ) • Bo‖ ≤ (c.ζp : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs]
    unfold LCert.ζp Par.alpha; push_cast
    exact mul_le_mul_of_nonneg_left nB (abs_nonneg _)
  have hζq6 : 6 * (c.ζq : ℝ) ≤ 5 := by exact_mod_cast hζq
  have hζq0 : (0 : ℝ) ≤ c.ζq := le_trans (norm_nonneg _) hζq'
  set E1c := NormedSpace.exp ((c.τ1 : ℝ) • A) with hE1c
  have nE1 : ‖E1c‖ ≤ (c.N1 : ℝ) := by
    have e : E1c = NormedSpace.exp ((c.κq : ℝ) • A)
        * NormedSpace.exp ((c.n1.P.τn : ℝ) • A) := by
      have h := exp_add_smul A (c.κq : ℝ) (c.n1.P.τn : ℝ)
      have e' : (c.κq : ℝ) + (c.n1.P.τn : ℝ) = (c.τ1 : ℝ) := by rw [hτ1]; push_cast; ring
      rw [e'] at h
      exact h
    rw [e]
    refine le_trans (norm_mul_le _ _) ?_
    have := norm_exp_le_of one_le _ hζq' (by linarith)
    unfold LCert.N1
    push_cast
    exact mul_le_mul this e1 (norm_nonneg _) (by linarith)
  have flowA : ∀ v : ℝ, NormedSpace.exp (((c.τ1 : ℝ) + c.κq * v) • A)
      = NormedSpace.exp (v • ((c.κq : ℝ) • A)) * E1c := by
    intro v
    have h := exp_add_smul A (v * (c.κq : ℝ)) (c.τ1 : ℝ)
    rw [hE1c, smul_smul, ← h]
    congr 2; ring
  have flowB : ∀ v : ℝ, NormedSpace.exp (((c.t21 : ℝ) + c.κp * v) • Bo)
      = NormedSpace.exp ((c.t21 : ℝ) • Bo) * NormedSpace.exp (v • ((c.κp : ℝ) • Bo)) := by
    intro v
    have h := exp_add_smul Bo (c.t21 : ℝ) (v * (c.κp : ℝ))
    rw [smul_smul, ← h]
    congr 2; ring
  -- the state at the switch along the line
  have cz : Cub (fun v => NormedSpace.exp (v • ((c.κq : ℝ) • A)) (E1c (c.xl v))) c.Bz :=
    (cx.map E1c c.N1 nE1).exp _ c.ζq hζq' hζq
  have zeq : ∀ v : ℝ, NormedSpace.exp (((c.τ1 : ℝ) + c.κq * v) • A) (c.xl v)
      = NormedSpace.exp (v • ((c.κq : ℝ) • A)) (E1c (c.xl v)) := by
    intro v; rw [flowA]; rfl
  -- the residual along the line
  set SE := shiftOp (2 ^ 256) * NormedSpace.exp ((c.t21 : ℝ) • Bo) with hSE
  have nSE : ‖SE‖ ≤ ((11 / 5 : ℚ) : ℝ) := by
    push_cast
    refine norm_shift_exp_le _ (by exact_mod_cast ht21) ?_
    have : ((c.t21 * Par.alpha : ℚ) : ℝ) ≤ ((3 / 5 : ℚ) : ℝ) := by exact_mod_cast ht21α
    unfold Par.alpha at this; push_cast at this; exact this
  have cG : Cub (fun v => SE (NormedSpace.exp (v • ((c.κp : ℝ) • Bo))
      (NormedSpace.exp (v • ((c.κq : ℝ) • A)) (E1c (c.xl v)))) - c.xl v) c.BG :=
    ((cz.exp _ c.ζp hζp' hζp).map SE (11 / 5) nSE).sub cx
  have Geq : ∀ v : ℝ, Mτ ((c.τ1 : ℝ) + c.κq * v + ((c.t21 : ℝ) + c.κp * v))
        ((c.τ1 : ℝ) + c.κq * v) (c.xl v) - c.xl v
      = SE (NormedSpace.exp (v • ((c.κp : ℝ) • Bo))
          (NormedSpace.exp (v • ((c.κq : ℝ) • A)) (E1c (c.xl v)))) - c.xl v := by
    intro v
    unfold Mτ periodOpN
    have e0 : ((-1 : ℤ) + 1) = 0 := by norm_num
    have e1 : (c.τ1 : ℝ) + c.κq * v + ((c.t21 : ℝ) + c.κp * v) - ((c.τ1 : ℝ) + c.κq * v)
        = (c.t21 : ℝ) + c.κp * v := by ring
    rw [e0, e1, ← hA, ← hBo, flowA, flowB]
    rfl
  have τe0 : (c.n0.P.τn : ℝ) = (c.τ1 : ℝ) + c.κq * (-3) := by rw [hτ0]; push_cast; ring
  have τe1 : (c.n1.P.τn : ℝ) = (c.τ1 : ℝ) + c.κq * (-1) := by rw [hτ1]; push_cast; ring
  have τe2 : (c.n2.P.τn : ℝ) = (c.τ1 : ℝ) + c.κq * 1 := by rw [hτ2]; push_cast; ring
  have τe3 : (c.n3.P.τn : ℝ) = (c.τ1 : ℝ) + c.κq * 3 := by rw [hτ3]; push_cast; ring
  have te0 : (c.n0.P.t2n : ℝ) = (c.t21 : ℝ) + c.κp * (-3) := by rw [ht0]; push_cast; ring
  have te1 : (c.n1.P.t2n : ℝ) = (c.t21 : ℝ) + c.κp * (-1) := by rw [ht1]; push_cast; ring
  have te2 : (c.n2.P.t2n : ℝ) = (c.t21 : ℝ) + c.κp * 1 := by rw [ht2]; push_cast; ring
  have te3 : (c.n3.P.t2n : ℝ) = (c.t21 : ℝ) + c.κp * 3 := by rw [ht3]; push_cast; ring
  rw [τe0, te0, ← c.xl_n0] at r0
  rw [τe1, te1, ← c.xl_n1] at r1
  rw [τe2, te2, ← c.xl_n2] at r2
  rw [τe3, te3, ← c.xl_n3] at r3
  rw [Geq] at r0 r1 r2 r3
  have hres := cG.interp (c.br : ℝ) r0 r1 r2 r3 u hu
  -- the strain at the switch
  have cψ : Cub (fun v => ℓsL (NormedSpace.exp (v • ((c.κq : ℝ) • A)) (E1c (c.xl v))) - (c.m : ℝ))
      ((c.Bz.map (8 / 3)).sub ⟨|c.m|, 0, 0, 0, 0⟩) := by
    have hm : Cub (fun _ : ℝ => (c.m : ℝ)) ⟨|c.m|, 0, 0, 0, 0⟩ := by
      have := Cub.of_cubic ((c.m : ℝ)) (0 : ℝ) 0 0 |c.m| 0 0 0
        (by rw [Real.norm_eq_abs]; push_cast; exact le_rfl) (by simp) (by simp) (by simp)
      have e : cubic ((c.m : ℝ)) (0 : ℝ) 0 0 = fun _ : ℝ => (c.m : ℝ) := by
        funext v; simp [cubic]
      rwa [e] at this
    exact (cz.map ℓsL (8 / 3) (by push_cast; exact norm_ℓsL_le)).sub hm
  have s0' := s0
  have s1' := s1
  have s2' := s2
  have s3' := s3
  rw [τe0, ← c.xl_n0, zeq] at s0'
  rw [τe1, ← c.xl_n1, zeq] at s1'
  rw [τe2, ← c.xl_n2, zeq] at s2'
  rw [τe3, ← c.xl_n3, zeq] at s3'
  have hψ := cψ.interp (c.bs : ℝ) (by rw [Real.norm_eq_abs, ℓsL_apply]; exact s0')
    (by rw [Real.norm_eq_abs, ℓsL_apply]; exact s1')
    (by rw [Real.norm_eq_abs, ℓsL_apply]; exact s2')
    (by rw [Real.norm_eq_abs, ℓsL_apply]; exact s3') u hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cx.norm_le u hu⟩
  · unfold LCert.xl cubic LCert.C0 LCert.C1 LCert.C2 LCert.C3
    simp only [Period.E.add_apply, Period.E.smul_apply, Period.E.sub_apply, x00, x10, x20, x30]
    ring
  · rw [Geq]
    unfold LCert.res
    push_cast
    exact hres
  · rw [zeq]
    exact cz.norm_le u hu
  · rw [zeq, ← ℓsL_apply, ← Real.norm_eq_abs]
    refine le_trans hψ (le_of_eq ?_)
    unfold LCert.sdev CB.sub CB.map
    push_cast
    ring
  · rw [flowA]
    refine le_trans (norm_mul_le _ _) ?_
    have hx : ‖u • ((c.κq : ℝ) • A)‖ ≤ 3 * (c.ζq : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hu hζq' (norm_nonneg _) (by norm_num)
    have h31 : 3 * (c.ζq : ℝ) ≤ 1 := by exact_mod_cast hζq3
    have := norm_exp_le_of one_le _ hx h31
    push_cast
    refine le_trans (mul_le_mul this nE1 (norm_nonneg _) (by linarith)) (le_of_eq ?_)
    ring
  · intro v hv
    have := Period.cubic_lip c.C0 c.C1 c.C2 c.C3 _ _ _ b1 b2 b3 u v hu hv
    unfold CB.lip
    push_cast
    exact this

end LatticeFracture.Range

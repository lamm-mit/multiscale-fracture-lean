/-
The crack for every period of a box.  Two line certificates (one below and one above the
curve of switch times on which the strain of the switching bond is at the threshold), a
contraction certificate at the centre and sign certificates at the nodes give, for every
period `T` of the box, a switch time and a steady crack at the speed `1 / T`.
-/
import LatticeFracture.Range.Line
import LatticeFracture.Range.Stable
import LatticeFracture.Range.Box

namespace LatticeFracture.Cert

/-- Bound for the flow over the time `t` from `64` substeps (rational version). -/
def fl (t : ℚ) : ℚ := (1 + t * (437 / 100) / 2 ^ 6 + (t * (437 / 100) / 2 ^ 6) ^ 2) ^ 2 ^ 6

/-- The sign certificate at a node of a line: same vector, same switch time, `17` substeps in
phase A and `3` substeps of length `sa / sb` in phase B, no tolerances. -/
def signCert (n : Range.RPCert) (sa sb : ℕ) : RSCert :=
  { V := n.V, S := n.P.S, nA := 17, nB := 3, a1 := 2 ^ n.P.kA * n.P.a1, b1 := 17 * n.P.b1,
    a2 := sa, b2 := sb, h := 0, eps0 := 0, lo0 := -170, n0 := 348 }

/-- Certificate for a box of periods: line certificates below and above the curve of switch
times, the bound `C0` for the inverse of `1 - L` at the centre of the lower line, and the
parameters of the sign certificates. -/
structure BCert where
  Lm : Range.LCert
  Lp : Range.LCert
  C0 : ℚ
  sa : ℕ
  sb : ℕ
  θ : ℚ
  ν1 : ℚ
  ν2 : ℚ
  μ : ℚ

namespace BCert

/-- Width of the bracket of switch times. -/
def hb (c : BCert) : ℚ := c.Lp.τ1 - c.Lm.τ1

/-- Half-width of the box in the period. -/
def ds (c : BCert) : ℚ := 3 * |c.Lm.κq + c.Lm.κp|

def dq (c : BCert) : ℚ := 3 * |c.Lm.κq| + c.hb

/-- Bound for the flow of phase A up to the switch time along a line. -/
def NA (L : Range.LCert) : ℚ := (1 + 6 * L.ζq) * L.N1

/-- Bound for the change of the period map over the box. -/
def dM (c : BCert) : ℚ :=
  fl c.Lm.t21 * ((1 + 2 * (c.ds * (437 / 100))) * (5 * (c.dq * (437 / 100)) ^ 2 + c.dq * (11 / 4))
    + 2 * (c.ds * (437 / 100))) * NA c.Lm

def qm (c : BCert) : ℚ := |c.Lm.κq| + c.hb

/-- Distance of the periodic orbit from the node vector, on the part of the box of a node. -/
def d (c : BCert) : ℚ := c.Lm.epsL c.hb + c.Lm.X.lip

def bmax (c : BCert) : ℚ := c.Lm.t21 + 3 * |c.Lm.κp| + |c.Lm.κq|

/-- The light checks of a box. -/
def okB (c : BCert) : Bool :=
  decide (c.Lp.κq = c.Lm.κq ∧ c.Lp.κp = c.Lm.κp ∧ c.Lp.τ1 + c.Lp.t21 = c.Lm.τ1 + c.Lm.t21
      ∧ 0 ≤ c.hb)
    && decide (0 ≤ c.C0)
    && decide (c.ds * (437 / 100) ≤ 1 / 2 ∧ c.dq * (437 / 100) ≤ 1 / 2 ∧ c.C0 * c.dM < 1
      ∧ c.C0 ≤ 1410 * (1 - c.C0 * c.dM))
    && decide (c.Lm.m + c.Lm.sdev + 8 / 3 * (NA c.Lm * (1410 * c.Lm.res)) ≤ 1
      ∧ 1 ≤ c.Lp.m - c.Lp.sdev - 8 / 3 * (NA c.Lp * (1410 * c.Lp.res)))
    && decide (0 < c.Lm.τ1 - 3 * |c.Lm.κq| ∧ 0 < c.Lp.t21 - 3 * |c.Lm.κp|
      ∧ c.Lm.t21 + 3 * |c.Lm.κp| ≤ 57 / 250 ∧ c.Lm.τ1 + c.Lm.t21 + c.ds ≤ 27 / 25
      ∧ c.hb * (437 / 100) ≤ 1 / 2)
    && decide (c.bmax ≤ 3 * ((c.sa : ℚ) / c.sb) ∧ c.qm * (437 / 100) ≤ 1 / 2 ∧ c.qm ≤ c.bmax
      ∧ 1 ≤ c.ν2 ∧ c.μ ≤ 1 ∧ c.bmax * (437 / 100) / 2 ^ 6 ≤ 1 ∧ fl c.bmax ≤ c.ν2)
    && decide (0 ≤ c.θ ∧ c.θ ≤ c.Lm.τ1 - 3 * |c.Lm.κq| ∧ c.θ * (437 / 100) / 2 ^ 6 ≤ 1
      ∧ (c.Lm.τ1 + 3 * |c.Lm.κq| - c.θ) * (437 / 100) / 2 ^ 6 ≤ 1 ∧ fl c.θ ≤ c.ν1
      ∧ fl (c.Lm.τ1 + c.Lm.κq * (-3) - c.θ) * c.Lm.be ≤ c.ν1
      ∧ fl (c.Lm.τ1 + c.Lm.κq * (-1) - c.θ) * c.Lm.be ≤ c.ν1
      ∧ fl (c.Lm.τ1 + c.Lm.κq * 1 - c.θ) * c.Lm.be ≤ c.ν1
      ∧ fl (c.Lm.τ1 + c.Lm.κq * 3 - c.θ) * c.Lm.be ≤ c.ν1)
    && decide (c.ν2 * ((1 + 2 * (c.qm * (437 / 100)))
        * (5 * (c.qm * (437 / 100)) ^ 2 * (c.ν1 * (c.Lm.bx + c.d))
          + c.qm * (3 / 4) * ((c.Lm.bs + |c.Lm.m - 1|) + 8 / 3 * (c.ν1 * c.d)
            + 16 / 3 * (c.qm * (437 / 100)) * (c.ν1 * (c.Lm.bx + c.d)))
          + c.ν1 * c.d)) ≤ c.μ)

/-- The period at the parameter `u` of the box. -/
noncomputable def T (c : BCert) (u : ℝ) : ℝ :=
  (c.Lm.τ1 : ℝ) + c.Lm.κq * u + ((c.Lm.t21 : ℝ) + c.Lm.κp * u)

end BCert

end LatticeFracture.Cert

namespace LatticeFracture.Range

open LatticeFracture.Cert Finset LatticeFracture
open LatticeFracture.Period (E genOp shiftOp op one norm_geom_pow_two_le norm_genOp_le)

/-- Bound for the flow over the time `t` from `64` substeps. -/
noncomputable def flR (t : ℝ) : ℝ :=
  (1 + t * (437 / 100) / 2 ^ 6 + (t * (437 / 100) / 2 ^ 6) ^ 2) ^ 2 ^ 6

theorem fl_cast (t : ℚ) : ((fl t : ℚ) : ℝ) = flR (t : ℝ) := by
  unfold fl flR; push_cast; rfl

/-- **Bounded inverse from the norms of the powers** `L^(2^k)`, `k ≤ 6`: `64` periods
contract. -/
theorem resolvent_of_pows (L : E →L[ℝ] E) (b : ℕ → ℚ) (key : ∀ k, k ≤ 6 → ‖L ^ 2 ^ k‖ ≤ (b k : ℝ))
    (C₀ : ℚ) (hb7 : b 6 < 1)
    (hC : (1 + b 0) * (1 + b 1) * (1 + b 2) * (1 + b 3) * (1 + b 4) * (1 + b 5)
      ≤ C₀ * (1 - b 6)) :
    IsUnit (1 - L) ∧ ∀ y : E, ‖y‖ ≤ (C₀ : ℝ) * ‖y - L y‖ := by
  have hρ1 : (b 6 : ℝ) < 1 := by exact_mod_cast hb7
  have g := norm_geom_pow_two_le ContinuousLinearMap.norm_id_le L (fun j => (b j : ℝ)) 6
    (fun j hj => key j (by omega))
  obtain ⟨hu, ha⟩ := apost_of_pow L (2 ^ 6) (b 6 : ℝ) _ (key 6 le_rfl) hρ1 g
  refine ⟨hu, fun y => le_trans (ha y) ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hC' : (((1 + b 0) * (1 + b 1) * (1 + b 2) * (1 + b 3) * (1 + b 4) * (1 + b 5)
      : ℚ) : ℝ) ≤ ((C₀ * (1 - b 6) : ℚ) : ℝ) := by exact_mod_cast hC
  push_cast at hC'
  rw [div_le_iff₀ (by linarith)]
  simp only [prod_range_succ, prod_range_zero, one_mul]
  exact hC'

/-- The strain of the switching bond at the switch, from an approximate fixed point. -/
theorem strain_near (T τ : ℝ) (hQ : Contr T τ) (x : E) (hx0 : x 0 = 1) (res N : ℝ)
    (hres : ‖Mτ T τ x - x‖ ≤ res)
    (hN : ‖NormedSpace.exp (τ • genOp (2 ^ 256) (-1))‖ ≤ N) :
    |strain T τ - ℓs (NormedSpace.exp (τ • genOp (2 ^ 256) (-1)) x)|
      ≤ 8 / 3 * (N * (1410 * res)) := by
  unfold strain zstar
  refine le_trans (abs_ℓs_sub_le _ _) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← map_sub]
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  have hN0 : 0 ≤ N := le_trans (norm_nonneg _) hN
  refine mul_le_mul hN ?_ (norm_nonneg _) hN0
  refine le_trans (xstar_apost hQ x hx0) ?_
  have : (141 : ℝ) * ‖Mτ T τ x - x‖ / (1 - 9 / 10) = 1410 * ‖Mτ T τ x - x‖ := by ring
  rw [this]
  linarith

/-- **The sign window near a node**: the tightened sign certificate at the node vector covers
all periods and switch times near the node. -/
theorem box_window (n : RPCert) (m bx br be bs : ℚ)
    (hn : LCert.nodeOK n m bx br be bs = true) (sa sb : ℕ) (μ : ℚ)
    (hs : (signCert n sa sb).okG (tighten μ rchecks) 249 = true)
    (T τ qm d bmax θ ν1 ν2 : ℝ) (hQ : Contr T τ) (hd : ‖xstar T τ - xt n‖ ≤ d)
    (hτ0 : 0 ≤ τ) (hτr0 : 0 ≤ (n.P.τn : ℝ)) (hq : |τ - n.P.τn| ≤ qm)
    (hqα : qm * (437 / 100) ≤ 1 / 2) (hb : T - n.P.τn ≤ bmax) (hqb : qm ≤ bmax)
    (hbm : bmax ≤ 3 * ((sa : ℝ) / sb)) (hTτ : T - τ ≤ bmax)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ n.P.τn) (h1 : θ * (437 / 100) / 2 ^ 6 ≤ 1)
    (h2 : ((n.P.τn : ℝ) - θ) * (437 / 100) / 2 ^ 6 ≤ 1) (b1 : flR θ ≤ ν1)
    (b2 : flR ((n.P.τn : ℝ) - θ) * (be : ℝ) ≤ ν1)
    (hbm1 : bmax * (437 / 100) / 2 ^ 6 ≤ 1) (hν2 : flR bmax ≤ ν2) (hν21 : 1 ≤ ν2)
    (hμ : ν2 * ((1 + 2 * (qm * (437 / 100)))
        * (5 * (qm * (437 / 100)) ^ 2 * (ν1 * ((bx : ℝ) + d))
          + qm * (3 / 4) * (((bs : ℝ) + |(m : ℝ) - 1|) + 8 / 3 * (ν1 * d)
            + 16 / 3 * (qm * (437 / 100)) * (ν1 * ((bx : ℝ) + d)))
          + ν1 * d)) ≤ (μ : ℝ))
    (hμ1 : (μ : ℝ) ≤ 1) : Window T τ := by
  obtain ⟨x0, xn, -, e, s, -⟩ := nodeOK_facts _ _ _ _ _ _ hn
  have hsref : |ℓs (NormedSpace.exp ((n.P.τn : ℝ) • genOp (2 ^ 256) (-1)) (xt n)) - 1|
      ≤ (bs : ℝ) + |(m : ℝ) - 1| := by
    have e' : ℓs (NormedSpace.exp ((n.P.τn : ℝ) • genOp (2 ^ 256) (-1)) (xt n)) - 1
        = (ℓs (NormedSpace.exp ((n.P.τn : ℝ) • genOp (2 ^ 256) (-1)) (xt n)) - (m : ℝ))
          + ((m : ℝ) - 1) := by ring
    rw [e']
    exact le_trans (abs_add_le _ _) (add_le_add s le_rfl)
  have hν1 : ∀ t, 0 ≤ t → t ≤ (n.P.τn : ℝ)
      → ‖NormedSpace.exp (t • genOp (2 ^ 256) (-1))‖ ≤ ν1 :=
    sup_flow_le (n.P.τn : ℝ) θ (be : ℝ) ν1 hθ0 hθ e h1 h2 b1 b2
  have hν2' : ∀ s, 0 ≤ s → s ≤ T - τ → ‖NormedSpace.exp (s • genOp (2 ^ 256) 0)‖ ≤ ν2 := by
    intro s hs0 hs1
    refine le_trans (norm_flow_le (Or.inr (Or.inr rfl)) s bmax ?_ hbm1) hν2
    rw [abs_of_nonneg hs0]; exact le_trans hs1 hTτ
  have hx : ‖xt n - op (signCert n sa sb).V (signCert n sa sb).S one‖
      ≤ (((signCert n sa sb).eps0 : ℚ) : ℝ) := by
    show ‖xt n - op n.V n.P.S one‖ ≤ ((0 : ℚ) : ℝ)
    unfold xt; simp
  have hτc : |(n.P.τn : ℝ) - ((signCert n sa sb).nA : ℕ)
      * ((((signCert n sa sb).a1 : ℕ) : ℝ) / (((signCert n sa sb).b1 : ℕ) : ℝ))|
      ≤ (((signCert n sa sb).h : ℚ) : ℝ) := by
    show |(n.P.τn : ℝ) - ((17 : ℕ) : ℝ) * (((2 ^ n.P.kA * n.P.a1 : ℕ) : ℝ)
      / ((17 * n.P.b1 : ℕ) : ℝ))| ≤ ((0 : ℚ) : ℝ)
    have e1 : ((17 : ℕ) : ℝ) * (((2 ^ n.P.kA * n.P.a1 : ℕ) : ℝ) / ((17 * n.P.b1 : ℕ) : ℝ))
        = (n.P.τn : ℝ) := by
      unfold RPar.τn
      push_cast
      rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (17 : ℝ) ≠ 0), mul_div_assoc]
    rw [e1]; simp
  have hTc : (n.P.τn : ℝ) + bmax - n.P.τn ≤ ((signCert n sa sb).nB : ℕ)
      * ((((signCert n sa sb).a2 : ℕ) : ℝ) / (((signCert n sa sb).b2 : ℕ) : ℝ))
      + (((signCert n sa sb).h : ℚ) : ℝ) := by
    show (n.P.τn : ℝ) + bmax - n.P.τn ≤ ((3 : ℕ) : ℝ) * ((sa : ℝ) / (sb : ℝ)) + ((0 : ℚ) : ℝ)
    push_cast
    linarith only [hbm]
  obtain ⟨pa, pb⟩ := cert_soundG (tighten μ rchecks) 249 (signCert n sa sb) hs (xt n) x0 hx
    ((n.P.τn : ℝ) + bmax) (n.P.τn : ℝ) hτc hTc
  have e249 : ((249 : ℚ) : ℝ) = 249 := by norm_num
  rw [e249] at pa pb
  refine window_near T τ (n.P.τn : ℝ) bmax qm d (bx : ℝ) ν1 ν2 ((bs : ℝ) + |(m : ℝ) - 1|) μ
    (xt n) x0 xn hQ hd hτ0 hτr0 hq hqα hb hqb hν1 hν2' hν21 hsref pa ?_ hμ hμ1
  intro s hs0 hs1
  exact pb s hs0 (by linarith only [hs1])

/-- Cast a rational inequality to the reals. -/
macro "rcast " h:term : tactic =>
  `(tactic| (first
    | (have hh := (Rat.cast_le (K := ℝ)).mpr $h; push_cast at hh; exact hh)
    | (have hh := (Rat.cast_lt (K := ℝ)).mpr $h; push_cast at hh; exact hh)))

/-- The facts of one line used for a box. -/
def LCert.Ok (c : LCert) : Prop :=
  LCert.nodeOK c.n0 c.m c.bx c.br c.be c.bs = true
  ∧ LCert.nodeOK c.n1 c.m c.bx c.br c.be c.bs = true
  ∧ LCert.nodeOK c.n2 c.m c.bx c.br c.be c.bs = true
  ∧ LCert.nodeOK c.n3 c.m c.bx c.br c.be c.bs = true ∧ c.okV = true ∧ c.okR = true

set_option maxHeartbeats 1600000 in
/-- **The crack for every period of a box.** -/
theorem box_sound (c : BCert) (hLm : c.Lm.Ok) (hLp : c.Lp.Ok)
    (Qu : IsUnit (1 - Lτ ((c.Lm.τ1 : ℝ) + c.Lm.t21) c.Lm.τ1))
    (Qa : ∀ y : E, ‖y‖ ≤ (c.C0 : ℝ) * ‖y - Lτ ((c.Lm.τ1 : ℝ) + c.Lm.t21) c.Lm.τ1 y‖)
    (hs0 : (signCert c.Lm.n0 c.sa c.sb).okG (tighten c.μ rchecks) 249 = true)
    (hs1 : (signCert c.Lm.n1 c.sa c.sb).okG (tighten c.μ rchecks) 249 = true)
    (hs2 : (signCert c.Lm.n2 c.sa c.sb).okG (tighten c.μ rchecks) 249 = true)
    (hs3 : (signCert c.Lm.n3 c.sa c.sb).okG (tighten c.μ rchecks) 249 = true)
    (hok : c.okB = true) (u : ℝ) (hu : |u| ≤ 3) :
    ∃ τ : ℝ, (c.Lm.τ1 : ℝ) + c.Lm.κq * u ≤ τ ∧ τ ≤ (c.Lp.τ1 : ℝ) + c.Lm.κq * u
      ∧ SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (wc (c.T u))
          (Uf (c.T u) τ) (U1f (c.T u) τ) (U2f (c.T u) τ)
      ∧ (∀ η, -1 - wc (c.T u) * τ < η → Uf (c.T u) τ (η + 1) - Uf (c.T u) τ η ≤ 1)
      ∧ (∀ η, η < -1 - wc (c.T u) * τ → 1 ≤ Uf (c.T u) τ (η + 1) - Uf (c.T u) τ η)
      ∧ (∀ η, |Uf (c.T u) τ η| ≤ 250 * (3 / 5 : ℝ) ^ ⌈η⌉)
      ∧ |Uf (c.T u) τ 0 - c.Lm.xl u 1| ≤ (c.Lm.epsL c.hb : ℝ) := by
  obtain ⟨m0, m1, m2, m3, mv, mr⟩ := hLm
  obtain ⟨p0, p1, p2, p3, pv, pr⟩ := hLp
  unfold BCert.okB at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨eκq, eκp, eT, hhb⟩, hC0⟩,
    hdsα, hdqα, hCd, hCC⟩, hsm, hsp⟩, gτ, gt, g57, gT, ghb⟩, wb, wqα, wqb, wν2, wμ1, wbm1, wfl⟩,
    tθ0, tθ, tθ1, tθ2, tb1, tn0, tn1, tn2, tn3⟩, hμ⟩ := hok
  -- node positions on the lower line
  have mr' := mr
  unfold LCert.okR at mr'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at mr'
  obtain ⟨⟨⟨-, hτ0, hτ1, hτ2, hτ3⟩, -⟩, hζq3, -, ht21, ht21α⟩ := mr'
  have lm := line_sound c.Lm m0 m1 m2 m3 mv mr
  have lp := line_sound c.Lp p0 p1 p2 p3 pv pr
  obtain ⟨lx0, lres, lzn, lsd, lNA, llip, -⟩ := lm u hu
  obtain ⟨px0, pres, -, psd, pNA, -, -⟩ := lp u hu
  -- real versions of the light checks
  have rhb : (0 : ℝ) ≤ (c.hb : ℝ) := by exact_mod_cast hhb
  have ehb : (c.hb : ℝ) = (c.Lp.τ1 : ℝ) - c.Lm.τ1 := by unfold BCert.hb; push_cast; ring
  have reκq : (c.Lp.κq : ℝ) = c.Lm.κq := by exact_mod_cast eκq
  have reκp : (c.Lp.κp : ℝ) = c.Lm.κp := by exact_mod_cast eκp
  have reT : (c.Lp.τ1 : ℝ) + c.Lp.t21 = (c.Lm.τ1 : ℝ) + c.Lm.t21 := by exact_mod_cast eT
  have aq : |(c.Lm.κq : ℝ) * u| ≤ 3 * |(c.Lm.κq : ℝ)| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have ap : |(c.Lm.κp : ℝ) * u| ≤ 3 * |(c.Lm.κp : ℝ)| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have aqp : |((c.Lm.κq : ℝ) + c.Lm.κp) * u| ≤ (c.ds : ℝ) := by
    unfold BCert.ds; push_cast
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  obtain ⟨aq1, aq2⟩ := abs_le.mp aq
  obtain ⟨ap1, ap2⟩ := abs_le.mp ap
  obtain ⟨aqp1, aqp2⟩ := abs_le.mp aqp
  have rgτ : (0 : ℝ) < (c.Lm.τ1 : ℝ) - 3 * |(c.Lm.κq : ℝ)| := by rcast gτ
  have rgt : (0 : ℝ) < (c.Lp.t21 : ℝ) - 3 * |(c.Lm.κp : ℝ)| := by rcast gt
  have rg57 : (c.Lm.t21 : ℝ) + 3 * |(c.Lm.κp : ℝ)| ≤ 57 / 250 := by rcast g57
  have rgT : (c.Lm.τ1 : ℝ) + c.Lm.t21 + (c.ds : ℝ) ≤ 27 / 25 := by rcast gT
  have rghb : (c.hb : ℝ) * (437 / 100) ≤ 1 / 2 := by rcast ghb
  set T := c.T u with hT
  set τm := (c.Lm.τ1 : ℝ) + c.Lm.κq * u with hτm
  set τp := (c.Lp.τ1 : ℝ) + c.Lm.κq * u with hτp
  have eTm : T = τm + ((c.Lm.t21 : ℝ) + c.Lm.κp * u) := rfl
  have eTp : T = (c.Lp.τ1 : ℝ) + c.Lp.κq * u + ((c.Lp.t21 : ℝ) + c.Lp.κp * u) := by
    rw [eTm, hτm, reκq, reκp]; linarith only [reT]
  have hle : τm ≤ τp := by rw [hτm, hτp]; linarith only [rhb, ehb]
  have h0 : 0 < τm := by rw [hτm]; linarith only [rgτ, aq1]
  have hTp : τp < T := by
    rw [eTp, hτp, reκq, reκp]; linarith only [rgt, ap1]
  have hTu : T ≤ 27 / 25 := by
    have : T = (c.Lm.τ1 : ℝ) + c.Lm.t21 + ((c.Lm.κq : ℝ) + c.Lm.κp) * u := by rw [eTm, hτm]; ring
    rw [this]; linarith only [rgT, aqp2]
  -- contraction on the bracket
  have nA0 : ‖NormedSpace.exp ((c.Lm.τ1 : ℝ) • genOp (2 ^ 256) (-1))‖ ≤ (BCert.NA c.Lm : ℝ) := by
    have := (line_sound c.Lm m0 m1 m2 m3 mv mr 0 (by norm_num)).2.2.2.2.1
    rw [mul_zero, add_zero] at this
    exact this
  have nSE : ‖shiftOp (2 ^ 256) * NormedSpace.exp (((c.Lm.τ1 : ℝ) + c.Lm.t21 - c.Lm.τ1)
      • genOp (2 ^ 256) 0)‖ ≤ flR (c.Lm.t21 : ℝ) := by
    have e : (c.Lm.τ1 : ℝ) + c.Lm.t21 - c.Lm.τ1 = c.Lm.t21 := by ring
    rw [e]
    have r0 : (0 : ℝ) ≤ (c.Lm.t21 : ℝ) := by exact_mod_cast ht21
    have r1 : ((c.Lm.t21 * Par.alpha : ℚ) : ℝ) ≤ ((3 / 5 : ℚ) : ℝ) := by exact_mod_cast ht21α
    unfold Par.alpha at r1; push_cast at r1
    have hf := norm_flow_le (Or.inr (Or.inr rfl) : (0 : ℤ) = -2 ∨ (0 : ℤ) = -1 ∨ (0 : ℤ) = 0)
      (c.Lm.t21 : ℝ) (c.Lm.t21 : ℝ) (by rw [abs_of_nonneg r0]) (by linarith only [r1])
    refine le_trans (norm_mul_le _ _) ?_
    have := mul_le_mul norm_shiftOp_le hf (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    rw [one_mul] at this
    exact this
  have rdsα : (c.ds : ℝ) * (437 / 100) ≤ 1 / 2 := by rcast hdsα
  have rdqα : (c.dq : ℝ) * (437 / 100) ≤ 1 / 2 := by rcast hdqα
  have rC0 : (0 : ℝ) ≤ (c.C0 : ℝ) := by exact_mod_cast hC0
  have rCd : (c.C0 : ℝ) * (c.dM : ℝ) < 1 := by rcast hCd
  have rCC : (c.C0 : ℝ) ≤ 1410 * (1 - (c.C0 : ℝ) * (c.dM : ℝ)) := by rcast hCC
  have edq : (c.dq : ℝ) = 3 * |(c.Lm.κq : ℝ)| + c.hb := by unfold BCert.dq; push_cast; ring
  have hC : ∀ τ, τm ≤ τ → τ ≤ τp → Contr T τ := by
    intro τ h1 h2
    have hsT : |T - ((c.Lm.τ1 : ℝ) + c.Lm.t21)| ≤ (c.ds : ℝ) := by
      have : T - ((c.Lm.τ1 : ℝ) + c.Lm.t21) = ((c.Lm.κq : ℝ) + c.Lm.κp) * u := by
        rw [eTm, hτm]; ring
      rw [this]; exact aqp
    have hqτ : |τ - (c.Lm.τ1 : ℝ)| ≤ (c.dq : ℝ) := by
      rw [edq, abs_le]
      rw [hτm] at h1; rw [hτp] at h2
      constructor <;> linarith only [h1, h2, aq1, aq2, ehb, rhb]
    have hd := Mτ_near ((c.Lm.τ1 : ℝ) + c.Lm.t21) (c.Lm.τ1 : ℝ) T τ (BCert.NA c.Lm : ℝ)
      (flR (c.Lm.t21 : ℝ))
      (c.ds : ℝ) (c.dq : ℝ) nA0 nSE hsT hqτ rdsα rdqα
    have ed : flR (c.Lm.t21 : ℝ) * ((1 + 2 * ((c.ds : ℝ) * (437 / 100)))
        * (5 * ((c.dq : ℝ) * (437 / 100)) ^ 2 + (c.dq : ℝ) * (11 / 4))
        + 2 * ((c.ds : ℝ) * (437 / 100))) * (BCert.NA c.Lm : ℝ) = (c.dM : ℝ) := by
      unfold BCert.dM; rw [Rat.cast_mul, Rat.cast_mul, fl_cast]; push_cast; ring
    rw [ed] at hd
    exact contr_near _ _ T τ (c.C0 : ℝ) (c.dM : ℝ) Qu Qa hd rC0 rCd rCC
  -- the strain at the ends of the bracket
  have hm : strain T τm ≤ 1 := by
    have hQ := hC τm le_rfl hle
    have h := strain_near T τm hQ (c.Lm.xl u) lx0 (c.Lm.res : ℝ) (BCert.NA c.Lm : ℝ) lres lNA
    have r : ((c.Lm.m + c.Lm.sdev + 8 / 3 * (BCert.NA c.Lm * (1410 * c.Lm.res)) : ℚ) : ℝ)
        ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hsm
    push_cast at r
    have h' := (abs_le.mp h).2
    have l' := (abs_le.mp lsd).2
    clear h
    revert h' l' r
    generalize (8 / 3 * ((BCert.NA c.Lm : ℝ) * (1410 * (c.Lm.res : ℝ)))) = P
    generalize ℓs _ = L
    generalize strain T τm = X
    intro r h' l'
    linarith only [h', l', r]
  have hp : 1 ≤ strain T τp := by
    have hQ := hC τp hle le_rfl
    have eτp : τp = (c.Lp.τ1 : ℝ) + c.Lp.κq * u := by rw [hτp, reκq]
    rw [← eTp, ← eτp] at pres
    rw [← eτp] at psd pNA
    have h := strain_near T τp hQ (c.Lp.xl u) px0 (c.Lp.res : ℝ) (BCert.NA c.Lp : ℝ) pres pNA
    have r : ((1 : ℚ) : ℝ) ≤ ((c.Lp.m - c.Lp.sdev - 8 / 3 * (BCert.NA c.Lp * (1410 * c.Lp.res))
        : ℚ) : ℝ) := by exact_mod_cast hsp
    push_cast at r
    have h' := (abs_le.mp h).1
    have l' := (abs_le.mp psd).1
    clear h
    revert h' l' r
    generalize (8 / 3 * ((BCert.NA c.Lp : ℝ) * (1410 * (c.Lp.res : ℝ)))) = P
    generalize ℓs _ = L
    generalize strain T τp = X
    intro r h' l'
    linarith only [h', l', r]
  -- distance of the orbit from the interpolant
  have hx : ∀ τ, τm ≤ τ → τ ≤ τp → ‖xstar T τ - c.Lm.xl u‖ ≤ (c.Lm.epsL c.hb : ℝ) := by
    intro τ h1 h2
    have hδ : |τ - τm| ≤ (c.hb : ℝ) := by
      rw [abs_le]; rw [hτp] at h2
      constructor
      · linarith only [h1, rhb]
      · rw [hτm]; linarith only [h2, ehb]
    have hsd : |ℓs (NormedSpace.exp (τm • genOp (2 ^ 256) (-1)) (c.Lm.xl u)) - 1|
        ≤ |(c.Lm.m : ℝ) - 1| + (c.Lm.sdev : ℝ) := by
      have e : ℓs (NormedSpace.exp (τm • genOp (2 ^ 256) (-1)) (c.Lm.xl u)) - 1
          = (ℓs (NormedSpace.exp (τm • genOp (2 ^ 256) (-1)) (c.Lm.xl u)) - (c.Lm.m : ℝ))
            + ((c.Lm.m : ℝ) - 1) := by ring
      rw [e]
      refine le_trans (abs_add_le _ _) ?_
      linarith only [lsd]
    have := xstar_near T τm τ (c.hb : ℝ) (c.Lm.res : ℝ) (c.Lm.Bz.sup : ℝ)
      (|(c.Lm.m : ℝ) - 1| + (c.Lm.sdev : ℝ)) (c.Lm.xl u) lx0 (hC τ h1 h2)
      (by rw [eTm]; linarith only [rgt, ap1, rg57, ap2, rgτ, reT, rhb, ehb])
      (by rw [eTm]; linarith only [rg57, ap2]) hδ rghb lres lzn hsd
    refine le_trans this (le_of_eq ?_)
    unfold LCert.epsL Par.alpha
    push_cast
    ring
  -- the sign window
  have rwb : (c.bmax : ℝ) ≤ 3 * ((c.sa : ℝ) / c.sb) := by rcast wb
  have rwqα : (c.qm : ℝ) * (437 / 100) ≤ 1 / 2 := by rcast wqα
  have rwqb : (c.qm : ℝ) ≤ (c.bmax : ℝ) := by exact_mod_cast wqb
  have rwν2 : (1 : ℝ) ≤ (c.ν2 : ℝ) := by exact_mod_cast wν2
  have rwμ1 : (c.μ : ℝ) ≤ 1 := by exact_mod_cast wμ1
  have rwbm1 : (c.bmax : ℝ) * (437 / 100) / 2 ^ 6 ≤ 1 := by rcast wbm1
  have rwfl : flR (c.bmax : ℝ) ≤ (c.ν2 : ℝ) := by rw [← fl_cast]; exact_mod_cast wfl
  have rtθ0 : (0 : ℝ) ≤ (c.θ : ℝ) := by exact_mod_cast tθ0
  have rtθ : (c.θ : ℝ) ≤ (c.Lm.τ1 : ℝ) - 3 * |(c.Lm.κq : ℝ)| := by exact_mod_cast tθ
  have rtθ1 : (c.θ : ℝ) * (437 / 100) / 2 ^ 6 ≤ 1 := by rcast tθ1
  have rtθ2 : ((c.Lm.τ1 : ℝ) + 3 * |(c.Lm.κq : ℝ)| - c.θ) * (437 / 100) / 2 ^ 6 ≤ 1 := by
    rcast tθ2
  have rtb1 : flR (c.θ : ℝ) ≤ (c.ν1 : ℝ) := by rw [← fl_cast]; exact_mod_cast tb1
  have rμ : (c.ν2 : ℝ) * ((1 + 2 * ((c.qm : ℝ) * (437 / 100)))
        * (5 * ((c.qm : ℝ) * (437 / 100)) ^ 2 * ((c.ν1 : ℝ) * ((c.Lm.bx : ℝ) + (c.d : ℝ)))
          + (c.qm : ℝ) * (3 / 4) * (((c.Lm.bs : ℝ) + |(c.Lm.m : ℝ) - 1|)
            + 8 / 3 * ((c.ν1 : ℝ) * (c.d : ℝ))
            + 16 / 3 * ((c.qm : ℝ) * (437 / 100)) * ((c.ν1 : ℝ) * ((c.Lm.bx : ℝ) + (c.d : ℝ))))
          + (c.ν1 : ℝ) * (c.d : ℝ))) ≤ (c.μ : ℝ) := by rcast hμ
  have eqm : (c.qm : ℝ) = |(c.Lm.κq : ℝ)| + c.hb := by unfold BCert.qm; push_cast; ring
  have ebm : (c.bmax : ℝ) = (c.Lm.t21 : ℝ) + 3 * |(c.Lm.κp : ℝ)| + |(c.Lm.κq : ℝ)| := by
    unfold BCert.bmax; push_cast; ring
  have ed : (c.d : ℝ) = (c.Lm.epsL c.hb : ℝ) + (c.Lm.X.lip : ℝ) := by
    unfold BCert.d; push_cast; ring
  have node : ∀ (n : RPCert) (ui : ℝ), LCert.nodeOK n c.Lm.m c.Lm.bx c.Lm.br c.Lm.be c.Lm.bs = true
      → (signCert n c.sa c.sb).okG (tighten c.μ rchecks) 249 = true
      → (n.P.τn : ℝ) = (c.Lm.τ1 : ℝ) + c.Lm.κq * ui → c.Lm.xl ui = xt n → |ui| ≤ 3 → |u - ui| ≤ 1
      → flR ((n.P.τn : ℝ) - c.θ) * (c.Lm.be : ℝ) ≤ (c.ν1 : ℝ)
      → ∀ τ, τm ≤ τ → τ ≤ τp → Window T τ := by
    intro n ui hn hs eτn exn hui hdu hfl τ h1 h2
    have aqi : |(c.Lm.κq : ℝ) * ui| ≤ 3 * |(c.Lm.κq : ℝ)| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hui (abs_nonneg _)
    have aqd : |(c.Lm.κq : ℝ) * (u - ui)| ≤ |(c.Lm.κq : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hdu
    obtain ⟨aqi1, aqi2⟩ := abs_le.mp aqi
    obtain ⟨aqd1, aqd2⟩ := abs_le.mp aqd
    have eqd : (c.Lm.κq : ℝ) * (u - ui) = c.Lm.κq * u - c.Lm.κq * ui := by ring
    rw [hτm] at h1; rw [hτp] at h2
    have hd : ‖xstar T τ - xt n‖ ≤ (c.d : ℝ) := by
      have e : xstar T τ - xt n = (xstar T τ - c.Lm.xl u) + (c.Lm.xl u - c.Lm.xl ui) := by
        rw [exn]; abel
      rw [e, ed]
      refine le_trans (norm_add_le _ _) (add_le_add (hx τ (by rw [hτm]; exact h1)
        (by rw [hτp]; exact h2)) ?_)
      refine le_trans (llip ui hui) ?_
      have l0 : (0 : ℝ) ≤ (c.Lm.X.lip : ℝ) := by
        have := le_trans (norm_nonneg _) (llip ui hui)
        by_contra hneg
        push_neg at hneg
        have h3 := le_trans (norm_nonneg _) (llip (-3) (by norm_num))
        have h4 := le_trans (norm_nonneg _) (llip 3 (by norm_num))
        have a1 : 0 < |u - (-3)| ∨ 0 < |u - 3| := by
          by_cases hc : u = 3
          · left; rw [hc]; norm_num
          · right; exact abs_pos.mpr (sub_ne_zero.mpr hc)
        rcases a1 with a | a
        · nlinarith only [h3, a, hneg]
        · nlinarith only [h4, a, hneg]
      exact mul_le_of_le_one_left l0 hdu
    refine box_window n c.Lm.m c.Lm.bx c.Lm.br c.Lm.be c.Lm.bs hn c.sa c.sb c.μ hs T τ
      (c.qm : ℝ) (c.d : ℝ) (c.bmax : ℝ) (c.θ : ℝ) (c.ν1 : ℝ) (c.ν2 : ℝ) (hC τ (by rw [hτm]; exact h1)
        (by rw [hτp]; exact h2)) hd ?_ ?_ ?_ rwqα ?_ rwqb rwb ?_ rtθ0 ?_ rtθ1 ?_ rtb1 hfl rwbm1
      rwfl rwν2 rμ rwμ1
    · linarith only [h1, rgτ, aq1]
    · rw [eτn]; linarith only [rgτ, aqi1]
    · rw [eτn, eqm, abs_le]
      constructor <;> linarith only [h1, h2, aqd1, aqd2, eqd, ehb, rhb]
    · rw [eTm, hτm, eτn, ebm]; linarith only [ap2, aqd2, eqd]
    · rw [eTm, hτm, ebm]; linarith only [h1, ap2, abs_nonneg (c.Lm.κq : ℝ)]
    · rw [eτn]; linarith only [rtθ, aqi1]
    · have : ((n.P.τn : ℝ) - c.θ) ≤ (c.Lm.τ1 : ℝ) + 3 * |(c.Lm.κq : ℝ)| - c.θ := by
        rw [eτn]; linarith only [aqi2]
      linarith only [this, rtθ2]
  have rτ0 : (c.Lm.n0.P.τn : ℝ) = (c.Lm.τ1 : ℝ) + c.Lm.κq * (-3) := by exact_mod_cast hτ0
  have rτ1 : (c.Lm.n1.P.τn : ℝ) = (c.Lm.τ1 : ℝ) + c.Lm.κq * (-1) := by exact_mod_cast hτ1
  have rτ2 : (c.Lm.n2.P.τn : ℝ) = (c.Lm.τ1 : ℝ) + c.Lm.κq * 1 := by exact_mod_cast hτ2
  have rτ3 : (c.Lm.n3.P.τn : ℝ) = (c.Lm.τ1 : ℝ) + c.Lm.κq * 3 := by exact_mod_cast hτ3
  have f0 : flR ((c.Lm.n0.P.τn : ℝ) - c.θ) * (c.Lm.be : ℝ) ≤ (c.ν1 : ℝ) := by
    rw [rτ0]
    have : ((fl (c.Lm.τ1 + c.Lm.κq * (-3) - c.θ) * c.Lm.be : ℚ) : ℝ) ≤ (c.ν1 : ℝ) := by
      exact_mod_cast tn0
    rw [Rat.cast_mul, fl_cast] at this
    push_cast at this
    exact this
  have f1 : flR ((c.Lm.n1.P.τn : ℝ) - c.θ) * (c.Lm.be : ℝ) ≤ (c.ν1 : ℝ) := by
    rw [rτ1]
    have : ((fl (c.Lm.τ1 + c.Lm.κq * (-1) - c.θ) * c.Lm.be : ℚ) : ℝ) ≤ (c.ν1 : ℝ) := by
      exact_mod_cast tn1
    rw [Rat.cast_mul, fl_cast] at this
    push_cast at this
    exact this
  have f2 : flR ((c.Lm.n2.P.τn : ℝ) - c.θ) * (c.Lm.be : ℝ) ≤ (c.ν1 : ℝ) := by
    rw [rτ2]
    have : ((fl (c.Lm.τ1 + c.Lm.κq * 1 - c.θ) * c.Lm.be : ℚ) : ℝ) ≤ (c.ν1 : ℝ) := by
      exact_mod_cast tn2
    rw [Rat.cast_mul, fl_cast] at this
    push_cast at this
    exact this
  have f3 : flR ((c.Lm.n3.P.τn : ℝ) - c.θ) * (c.Lm.be : ℝ) ≤ (c.ν1 : ℝ) := by
    rw [rτ3]
    have : ((fl (c.Lm.τ1 + c.Lm.κq * 3 - c.θ) * c.Lm.be : ℚ) : ℝ) ≤ (c.ν1 : ℝ) := by
      exact_mod_cast tn3
    rw [Rat.cast_mul, fl_cast] at this
    push_cast at this
    exact this
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have hW : ∀ τ, τm ≤ τ → τ ≤ τp → Window T τ := by
    by_cases c0 : u ≤ -2
    · exact node c.Lm.n0 (-3) m0 hs0 rτ0 c.Lm.xl_n0 (by norm_num)
        (by rw [abs_le]; constructor <;> linarith only [u1, c0]) f0
    by_cases c1 : u ≤ 0
    · exact node c.Lm.n1 (-1) m1 hs1 rτ1 c.Lm.xl_n1 (by norm_num)
        (by rw [abs_le]; constructor <;> linarith only [c0, c1]) f1
    by_cases c2 : u ≤ 2
    · exact node c.Lm.n2 1 m2 hs2 rτ2 c.Lm.xl_n2 (by norm_num)
        (by rw [abs_le]; constructor <;> linarith only [c1, c2]) f2
    · exact node c.Lm.n3 3 m3 hs3 rτ3 c.Lm.xl_n3 (by norm_num)
        (by rw [abs_le]; constructor <;> linarith only [u2, c2]) f3
  obtain ⟨τ, t1, t2, cr, s1, s2, dec, tip⟩ := crack_of_bracket T τm τp hle h0 hTp hTu hC hm hp hW
  refine ⟨τ, t1, t2, cr, s1, s2, dec, ?_⟩
  rw [tip]
  have := Period.E.abs_apply_le_norm (xstar T τ - c.Lm.xl u) 1
  rw [Period.E.sub_apply] at this
  exact le_trans this (hx τ t1 t2)

end LatticeFracture.Range

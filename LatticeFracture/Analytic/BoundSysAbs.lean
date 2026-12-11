/-
# The bound system: window steps with a crude (signless) bound of the first bond

Versions of `BoundSys.win_hi`, `BoundSys.win_lo` in which the strain `e1` of the harmonic crack
on the bond right of the window is only known in absolute value.  They serve the a-priori
bounds that hold for every crossing position, where the phase of the wave is not fixed.
-/
import LatticeFracture.Analytic.BoundSys

namespace LatticeFracture

variable {k k₁ kp b d : ℝ} {WkL WkU WnL WnU : ℝ → Prop} {Rest : ℝ → ℝ → Prop}
  {rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1
    cC2 : ℝ}

theorem abs_mul_box {r x ra E : ℝ} (hr : |r| ≤ ra) (hx : |x| ≤ E) : |r * x| ≤ ra * E := by
  rw [abs_mul]
  exact mul_le_mul hr hx (abs_nonneg _) ((abs_nonneg _).trans hr)

/-- Step: upper bound of the strain on the window, `|e1| ≤ E1`. -/
theorem BoundSys.win_hi_abs
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {gL F dc f1 qL ρ e1U M rL rU ra pU E1 rqU w1U ccL ccU a : ℝ}
    (hgL : WkL gL) (hR : Rest F dc) (hF : 0 ≤ F)
    (hr1 : rL ≤ rh) (hr2 : rh ≤ rU) (hra : |rh| ≤ ra) (hφ : φ ≤ pU)
    (E : |e1| ≤ E1) (Q0 : 0 ≤ rq) (Q2 : rq ≤ rqU)
    (W2 : w1 ≤ w1U) (C0 : 0 ≤ ccL) (C1 : ccL ≤ cc) (C2 : cc ≤ ccU)
    (c1 : w1U * F + 2 * dc ≤ f1)
    (c2 : qL ≤ emn * rL - ra * rqU) (c3 : qL ≤ emn * rU - ra * rqU)
    (c4 : qL ≤ emx * rL - ra * rqU) (c5 : qL ≤ emx * rU - ra * rqU)
    (c6 : 2 * k * ρ ≤ k * (qL - d - f1) + k₁ * gL)
    (c7 : ra * E1 ≤ a) (c9 : a + ra * rqU - d + f1 ≤ e1U)
    (c10 : pU ≤ M) (c11 : e1U ≤ M)
    (c12 : (pU - ρ) + (e1U - ρ) * ccL ≤ M - ρ) (c13 : (pU - ρ) + (e1U - ρ) * ccU ≤ M - ρ)
    (c14 : (pU - ρ) * ccL + (e1U - ρ) ≤ M - ρ) (c15 : (pU - ρ) * ccU + (e1U - ρ) ≤ M - ρ) :
    WnU M := by
  have t0 : |rh| * rq ≤ ra * rqU := mul_le_mul hra Q2 Q0 ((abs_nonneg _).trans hra)
  have t1 : qL + ra * rqU ≤ emn * rh := lin_between_lo hr1 hr2 (by linarith) (by linarith)
  have t2 : qL + ra * rqU ≤ emx * rh := lin_between_lo hr1 hr2 (by linarith) (by linarith)
  have t3 : rh * e1 ≤ a := (le_abs_self _).trans ((abs_mul_box hra E).trans c7)
  have t4 : w1 * F ≤ w1U * F := mul_le_mul_of_nonneg_right W2 hF
  have t5 : (e1U - ρ) * cc ≤ M - ρ - (pU - ρ) :=
    lin_between_hi C1 C2 (by linarith) (by linarith)
  have t6 : (pU - ρ) * cc ≤ M - ρ - (e1U - ρ) :=
    lin_between_hi C1 C2 (by linarith) (by linarith)
  have hcc : 0 ≤ cc := C0.trans C1
  have t7 : cc * (φ - ρ) ≤ cc * (pU - ρ) := mul_le_mul_of_nonneg_left (by linarith) hcc
  refine S.winU gL F dc f1 qL ρ e1U M hgL hR (by linarith) (by linarith) (by linarith) c6
    (by linarith) (by linarith) c11 (by linarith) (by linarith)

/-- Step: lower bound of the strain on the window, `|e1| ≤ E1`. -/
theorem BoundSys.win_lo_abs
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {gU F dc f1 qU ρ e1L m rL rU ra pL E1 rqU w1U ccL ccU a : ℝ}
    (hgU : WkU gU) (hR : Rest F dc) (hF : 0 ≤ F)
    (hr1 : rL ≤ rh) (hr2 : rh ≤ rU) (hra : |rh| ≤ ra) (hφ : pL ≤ φ)
    (E : |e1| ≤ E1) (Q0 : 0 ≤ rq) (Q2 : rq ≤ rqU)
    (W2 : w1 ≤ w1U) (C0 : 0 ≤ ccL) (C1 : ccL ≤ cc) (C2 : cc ≤ ccU)
    (c1 : w1U * F + 2 * dc ≤ f1)
    (c2 : emn * rL + ra * rqU ≤ qU) (c3 : emn * rU + ra * rqU ≤ qU)
    (c4 : emx * rL + ra * rqU ≤ qU) (c5 : emx * rU + ra * rqU ≤ qU)
    (c6 : k * (qU - d + f1) + k₁ * gU ≤ 2 * k * ρ)
    (c7 : a ≤ -(ra * E1)) (c9 : e1L ≤ a - ra * rqU - d - f1)
    (c10 : m ≤ pL) (c11 : m ≤ e1L)
    (c12 : m - ρ ≤ (pL - ρ) + (e1L - ρ) * ccL) (c13 : m - ρ ≤ (pL - ρ) + (e1L - ρ) * ccU)
    (c14 : m - ρ ≤ (pL - ρ) * ccL + (e1L - ρ)) (c15 : m - ρ ≤ (pL - ρ) * ccU + (e1L - ρ)) :
    WnL m := by
  have t0 : |rh| * rq ≤ ra * rqU := mul_le_mul hra Q2 Q0 ((abs_nonneg _).trans hra)
  have t1 : emn * rh ≤ qU - ra * rqU := lin_between_hi hr1 hr2 (by linarith) (by linarith)
  have t2 : emx * rh ≤ qU - ra * rqU := lin_between_hi hr1 hr2 (by linarith) (by linarith)
  have t3 : a ≤ rh * e1 := by
    have := (neg_abs_le (rh * e1))
    linarith [abs_mul_box hra E]
  have t4 : w1 * F ≤ w1U * F := mul_le_mul_of_nonneg_right W2 hF
  have t5 : m - ρ - (pL - ρ) ≤ (e1L - ρ) * cc :=
    lin_between_lo C1 C2 (by linarith) (by linarith)
  have t6 : m - ρ - (e1L - ρ) ≤ (pL - ρ) * cc :=
    lin_between_lo C1 C2 (by linarith) (by linarith)
  have hcc : 0 ≤ cc := C0.trans C1
  have t7 : cc * (pL - ρ) ≤ cc * (φ - ρ) := mul_le_mul_of_nonneg_left (by linarith) hcc
  refine S.winL gU F dc f1 qU ρ e1L m hgU hR (by linarith) (by linarith) (by linarith) c6
    (by linarith) (by linarith) c11 (by linarith) (by linarith)

end LatticeFracture

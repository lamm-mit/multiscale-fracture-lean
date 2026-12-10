/-
# The bound system, abstractly

The relations between the unknowns of a trial position (multiple `rh`, crossing strain `φ`,
far-wake strain `ε`, tip value `u0`, and the ranges of the wake strain, of the window strain
and of the rest right of the window) as a structure, and the steps of one pass through them
with explicit numbers: each step turns bounds of the unknowns and enclosures of the
coefficients into new bounds, under hypotheses that are inequalities between numbers.
`WkL g`, `WkU g`: `g` bounds the wake strain minus `d` from below/above; `WnL`, `WnU`: the
same for the window; `Rest F dc`: the rest right of the window is at most
`F e^{-7/2 (η - ηs - 1)} + dc`.
-/
import LatticeFracture.Fracture.Closure
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.AbsoluteValue.Basic

namespace LatticeFracture

open Filter Topology

/-- A linear function of `x` on `[xL, xU]` is at least its smaller end value. -/
theorem lin_between_lo {c x xL xU lo : ℝ} (h1 : xL ≤ x) (h2 : x ≤ xU) (a1 : lo ≤ c * xL)
    (a2 : lo ≤ c * xU) : lo ≤ c * x := by
  rcases le_total 0 c with hc | hc
  · exact a1.trans (mul_le_mul_of_nonneg_left h1 hc)
  · exact a2.trans (mul_le_mul_of_nonpos_left h2 hc)

theorem lin_between_hi {c x xL xU hi : ℝ} (h1 : xL ≤ x) (h2 : x ≤ xU) (a1 : c * xL ≤ hi)
    (a2 : c * xU ≤ hi) : c * x ≤ hi := by
  rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_left h2 hc).trans a2
  · exact (mul_le_mul_of_nonpos_left h1 hc).trans a1

/-- Lower bound of a product `r x`, `r ≥ rL`, `0 ≤ xL ≤ x ≤ xU`. -/
theorem mul_box_lo {r x rL xL xU lo : ℝ} (hr : rL ≤ r) (h0 : 0 ≤ xL) (h1 : xL ≤ x)
    (h2 : x ≤ xU) (a1 : lo ≤ rL * xL) (a2 : lo ≤ rL * xU) : lo ≤ r * x :=
  (lin_between_lo h1 h2 a1 a2).trans (mul_le_mul_of_nonneg_right hr (h0.trans h1))

theorem mul_box_hi {r x rU xL xU hi : ℝ} (hr : r ≤ rU) (h0 : 0 ≤ xL) (h1 : xL ≤ x)
    (h2 : x ≤ xU) (a1 : rU * xL ≤ hi) (a2 : rU * xU ≤ hi) : r * x ≤ hi :=
  (mul_le_mul_of_nonneg_right hr (h0.trans h1)).trans (lin_between_hi h1 h2 a1 a2)

/-- The relations of the bound system at one trial position. -/
structure BoundSys (k k₁ kp b d : ℝ) (WkL WkU WnL WnU : ℝ → Prop) (Rest : ℝ → ℝ → Prop)
    (rh φ ε u0 : ℝ)
    (Ah Ch Gm rx sm smu Ev Mv rv am amu emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2 : ℝ) :
    Prop where
  cross : ∀ gL gU F dc, WkL gL → WkU gU → Rest F dc →
    rh * Ah - d * Ch + gL * Gm - (|rh| * rx + sm * F + smu * dc) ≤ φ
    ∧ φ ≤ rh * Ah - d * Ch + gU * Gm + (|rh| * rx + sm * F + smu * dc)
  mult : ∀ gL gU F dc, WkL gL → WkU gU → Rest F dc →
    rh * Ev ≤ (d + k₁ / k * gU) * Mv + (|rh| * rv + am * F + amu * dc)
    ∧ (d + k₁ / k * gL) * Mv - (|rh| * rv + am * F + amu * dc) ≤ rh * Ev
  winU : ∀ gL F dc f1 qL ρ e1U M, WkL gL → Rest F dc → w1 * F + 2 * dc ≤ f1 →
    qL ≤ rh * emn - |rh| * rq → qL ≤ rh * emx - |rh| * rq →
    2 * k * ρ ≤ k * (qL - d - f1) + k₁ * gL → rh * e1 + |rh| * rq - d + f1 ≤ e1U →
    φ ≤ M → e1U ≤ M → (φ - ρ) + cc * (e1U - ρ) ≤ M - ρ → cc * (φ - ρ) + (e1U - ρ) ≤ M - ρ →
    WnU M
  winL : ∀ gU F dc f1 qU ρ e1L m, WkU gU → Rest F dc → w1 * F + 2 * dc ≤ f1 →
    rh * emn + |rh| * rq ≤ qU → rh * emx + |rh| * rq ≤ qU →
    k * (qU - d + f1) + k₁ * gU ≤ 2 * k * ρ → e1L ≤ rh * e1 - |rh| * rq - d - f1 →
    m ≤ φ → m ≤ e1L → m - ρ ≤ (φ - ρ) + cc * (e1L - ρ) → m - ρ ≤ cc * (φ - ρ) + (e1L - ρ) →
    WnL m
  wakeU : ∀ hU g, WnU hU → ε ≤ g + d →
    ((b - k₁) * ε - (k - k₁) * d / 2 + k * (hU + d) / 2) / (b - k₁ / 2) ≤ g + d → WkU g
  wakeL : ∀ hL g, WnL hL → g + d ≤ ε →
    g + d ≤ ((b - k₁) * ε - (k - k₁) * d / 2 + k * (hL + d) / 2) / (b - k₁ / 2) → WkL g
  mom : ∀ F dc, Rest F dc →
    |(b - k₁) * ε - (k - k₁) * d + (k - b) * rh| ≤ (mF * F + dc) * mC
  ell : (b - k₁) * ε ^ 2 = (k - k₁) * (d ^ 2 - φ ^ 2) - kp * u0 ^ 2
  tip : ∀ F dc, Rest F dc → |u0 + rh * H0p| ≤ tF * F + dc
  rest : ∀ gL gU hL hU Δ G, WkL gL → WkU gU → WnL hL → WnU hU → k₁ * (gU - gL) ≤ Δ →
    k₁ * gU - k * hL ≤ Δ → k * hU - k₁ * gL ≤ Δ → gU ≤ G → -G ≤ gL →
    Rest (cF1 * G + cF2 * (gU - gL)) (cC1 * |φ| + cC2 * Δ)
  restMono : ∀ F dc F' dc', Rest F dc → F ≤ F' → dc ≤ dc' → Rest F' dc'
  apriori : ∃ G h, WkL (-G) ∧ WkU G ∧ WnL (-h) ∧ WnU h
  wkLmono : ∀ g g', WkL g → g' ≤ g → WkL g'
  wkUmono : ∀ g g', WkU g → g ≤ g' → WkU g'
  wnLmono : ∀ g g', WnL g → g' ≤ g → WnL g'
  wnUmono : ∀ g g', WnU g → g ≤ g' → WnU g'
  wkLclosed : ∀ (u : ℕ → ℝ) (L : ℝ), Tendsto u atTop (𝓝 L) → (∀ n, WkL (u n)) → WkL L
  wkUclosed : ∀ (u : ℕ → ℝ) (L : ℝ), Tendsto u atTop (𝓝 L) → (∀ n, WkU (u n)) → WkU L
  wnLclosed : ∀ (u : ℕ → ℝ) (L : ℝ), Tendsto u atTop (𝓝 L) → (∀ n, WnL (u n)) → WnL L
  wnUclosed : ∀ (u : ℕ → ℝ) (L : ℝ), Tendsto u atTop (𝓝 L) → (∀ n, WnU (u n)) → WnU L

variable {k k₁ kp b d : ℝ} {WkL WkU WnL WnU : ℝ → Prop} {Rest : ℝ → ℝ → Prop}
  {rh φ ε u0 : ℝ}
  {Ah Ch Gm rx sm smu Ev Mv rv am amu emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2 : ℝ}

/-- Step: the rest from the ranges. -/
theorem BoundSys.rest_box
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {gL gU hL hU Δ G ph F dc cF1U cF2U cC1U cC2U : ℝ}
    (hgL : WkL gL) (hgU : WkU gU) (hhL : WnL hL) (hhU : WnU hU)
    (h1 : k₁ * (gU - gL) ≤ Δ) (h2 : k₁ * gU - k * hL ≤ Δ) (h3 : k * hU - k₁ * gL ≤ Δ)
    (hG1 : gU ≤ G) (hG2 : -G ≤ gL) (hph : |φ| ≤ ph)
    (b1 : cF1 ≤ cF1U) (b2 : cF2 ≤ cF2U) (b3 : cC1 ≤ cC1U) (b4 : cC2 ≤ cC2U) (b3' : 0 ≤ cC1)
    (hG0 : 0 ≤ G) (hgg : 0 ≤ gU - gL) (hΔ : 0 ≤ Δ)
    (cF : cF1U * G + cF2U * (gU - gL) ≤ F) (cD : cC1U * ph + cC2U * Δ ≤ dc) : Rest F dc := by
  refine S.restMono _ _ _ _ (S.rest gL gU hL hU Δ G hgL hgU hhL hhU h1 h2 h3 hG1 hG2) ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_right b1 hG0, mul_le_mul_of_nonneg_right b2 hgg]
  · have a1 : cC1 * |φ| ≤ cC1U * ph :=
      mul_le_mul b3 hph (abs_nonneg _) (b3'.trans b3)
    nlinarith [mul_le_mul_of_nonneg_right b4 hΔ]

/-- Step: lower bound of the crossing strain. -/
theorem BoundSys.cross_lo
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {gL gU F dc rL ra AhL AhU ChU GmL GmU rxU smU smuU a g pL : ℝ}
    (hgL : WkL gL) (hgU : WkU gU) (hR : Rest F dc) (hF : 0 ≤ F) (hdc : 0 ≤ dc) (hd : 0 ≤ d)
    (hr : rL ≤ rh) (hra : |rh| ≤ ra)
    (A0 : 0 ≤ AhL) (A1 : AhL ≤ Ah) (A2 : Ah ≤ AhU) (C2 : Ch ≤ ChU)
    (G1 : GmL ≤ Gm) (G2 : Gm ≤ GmU) (X0 : 0 ≤ rx) (X2 : rx ≤ rxU) (S2 : sm ≤ smU)
    (U2 : smu ≤ smuU)
    (c1 : a ≤ rL * AhL) (c2 : a ≤ rL * AhU) (c3 : g ≤ gL * GmL) (c4 : g ≤ gL * GmU)
    (c5 : pL ≤ a - d * ChU + g - (ra * rxU + smU * F + smuU * dc)) : pL ≤ φ := by
  have key := (S.cross gL gU F dc hgL hgU hR).1
  have t1 : a ≤ rh * Ah := mul_box_lo hr A0 A1 A2 c1 c2
  have t2 : g ≤ gL * Gm := lin_between_lo G1 G2 c3 c4
  have t3 : d * Ch ≤ d * ChU := mul_le_mul_of_nonneg_left C2 hd
  have t4 : |rh| * rx ≤ ra * rxU := mul_le_mul hra X2 X0 ((abs_nonneg _).trans hra)
  have t5 : sm * F ≤ smU * F := mul_le_mul_of_nonneg_right S2 hF
  have t6 : smu * dc ≤ smuU * dc := mul_le_mul_of_nonneg_right U2 hdc
  linarith

/-- Step: upper bound of the crossing strain. -/
theorem BoundSys.cross_hi
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {gL gU F dc rU ra AhL AhU ChL GmL GmU rxU smU smuU a g pU : ℝ}
    (hgL : WkL gL) (hgU : WkU gU) (hR : Rest F dc) (hF : 0 ≤ F) (hdc : 0 ≤ dc) (hd : 0 ≤ d)
    (hr : rh ≤ rU) (hra : |rh| ≤ ra)
    (A0 : 0 ≤ AhL) (A1 : AhL ≤ Ah) (A2 : Ah ≤ AhU) (C1 : ChL ≤ Ch)
    (G1 : GmL ≤ Gm) (G2 : Gm ≤ GmU) (X0 : 0 ≤ rx) (X2 : rx ≤ rxU) (S2 : sm ≤ smU)
    (U2 : smu ≤ smuU)
    (c1 : rU * AhL ≤ a) (c2 : rU * AhU ≤ a) (c3 : gU * GmL ≤ g) (c4 : gU * GmU ≤ g)
    (c5 : a - d * ChL + g + (ra * rxU + smU * F + smuU * dc) ≤ pU) : φ ≤ pU := by
  have key := (S.cross gL gU F dc hgL hgU hR).2
  have t1 : rh * Ah ≤ a := mul_box_hi hr A0 A1 A2 c1 c2
  have t2 : gU * Gm ≤ g := lin_between_hi G1 G2 c3 c4
  have t3 : d * ChL ≤ d * Ch := mul_le_mul_of_nonneg_left C1 hd
  have t4 : |rh| * rx ≤ ra * rxU := mul_le_mul hra X2 X0 ((abs_nonneg _).trans hra)
  have t5 : sm * F ≤ smU * F := mul_le_mul_of_nonneg_right S2 hF
  have t6 : smu * dc ≤ smuU * dc := mul_le_mul_of_nonneg_right U2 hdc
  linarith

/-- Step: upper bound of the multiple. -/
theorem BoundSys.mult_hi
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {gL gU F dc ra EvL EvU MvL MvU rvU amU amuU q T rU' κ1 : ℝ}
    (hgL : WkL gL) (hgU : WkU gU) (hR : Rest F dc) (hF : 0 ≤ F) (hdc : 0 ≤ dc)
    (hra : |rh| ≤ ra) (hκ : κ1 = k₁ / k)
    (E0 : 0 < EvL) (E1 : EvL ≤ Ev) (E2 : Ev ≤ EvU) (M1 : MvL ≤ Mv) (M2 : Mv ≤ MvU)
    (X0 : 0 ≤ rv) (X2 : rv ≤ rvU) (S2 : am ≤ amU) (U2 : amu ≤ amuU)
    (c1 : (d + κ1 * gU) * MvL ≤ q) (c2 : (d + κ1 * gU) * MvU ≤ q)
    (c3 : q + (ra * rvU + amU * F + amuU * dc) ≤ T)
    (c4 : T ≤ rU' * EvL) (c5 : T ≤ rU' * EvU) : rh ≤ rU' := by
  have key := (S.mult gL gU F dc hgL hgU hR).1
  rw [← hκ] at key
  have t2 : (d + κ1 * gU) * Mv ≤ q := lin_between_hi M1 M2 c1 c2
  have t4 : |rh| * rv ≤ ra * rvU := mul_le_mul hra X2 X0 ((abs_nonneg _).trans hra)
  have t5 : am * F ≤ amU * F := mul_le_mul_of_nonneg_right S2 hF
  have t6 : amu * dc ≤ amuU * dc := mul_le_mul_of_nonneg_right U2 hdc
  have t7 : T ≤ rU' * Ev := lin_between_lo E1 E2 c4 c5
  have hE : 0 < Ev := E0.trans_le E1
  exact le_of_mul_le_mul_right (by linarith) hE

/-- Step: lower bound of the multiple. -/
theorem BoundSys.mult_lo
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {gL gU F dc ra EvL EvU MvL MvU rvU amU amuU q T rL' κ1 : ℝ}
    (hgL : WkL gL) (hgU : WkU gU) (hR : Rest F dc) (hF : 0 ≤ F) (hdc : 0 ≤ dc)
    (hra : |rh| ≤ ra) (hκ : κ1 = k₁ / k)
    (E0 : 0 < EvL) (E1 : EvL ≤ Ev) (E2 : Ev ≤ EvU) (M1 : MvL ≤ Mv) (M2 : Mv ≤ MvU)
    (X0 : 0 ≤ rv) (X2 : rv ≤ rvU) (S2 : am ≤ amU) (U2 : amu ≤ amuU)
    (c1 : q ≤ (d + κ1 * gL) * MvL) (c2 : q ≤ (d + κ1 * gL) * MvU)
    (c3 : T ≤ q - (ra * rvU + amU * F + amuU * dc))
    (c4 : rL' * EvL ≤ T) (c5 : rL' * EvU ≤ T) : rL' ≤ rh := by
  have key := (S.mult gL gU F dc hgL hgU hR).2
  rw [← hκ] at key
  have t2 : q ≤ (d + κ1 * gL) * Mv := lin_between_lo M1 M2 c1 c2
  have t4 : |rh| * rv ≤ ra * rvU := mul_le_mul hra X2 X0 ((abs_nonneg _).trans hra)
  have t5 : am * F ≤ amU * F := mul_le_mul_of_nonneg_right S2 hF
  have t6 : amu * dc ≤ amuU * dc := mul_le_mul_of_nonneg_right U2 hdc
  have t7 : rL' * Ev ≤ T := lin_between_hi E1 E2 c4 c5
  have hE : 0 < Ev := E0.trans_le E1
  exact le_of_mul_le_mul_right (by linarith) hE

/-- A priori: the crossing strain is at most `d` in absolute value. -/
theorem BoundSys.phi_abs_le
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    (hκ : 0 < k - k₁) (hkp : 0 ≤ kp) (hb : 0 ≤ b - k₁) (hd : 0 ≤ d) : |φ| ≤ d := by
  have h := S.ell
  have h1 : 0 ≤ (b - k₁) * ε ^ 2 := mul_nonneg hb (sq_nonneg _)
  have h2 : 0 ≤ kp * u0 ^ 2 := mul_nonneg hkp (sq_nonneg _)
  have h3 : φ ^ 2 ≤ d ^ 2 := by nlinarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' h3 hd)

/-- A priori: the tip value from the energy. -/
theorem BoundSys.u0_abs_le
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    (hκ : 0 ≤ k - k₁) (hkp : 0 < kp) (hb : 0 ≤ b - k₁) {uh : ℝ} (huh : 0 ≤ uh)
    (c : (k - k₁) * d ^ 2 ≤ kp * uh ^ 2) : |u0| ≤ uh := by
  have h := S.ell
  have h1 : 0 ≤ (b - k₁) * ε ^ 2 := mul_nonneg hb (sq_nonneg _)
  have h2 : 0 ≤ (k - k₁) * φ ^ 2 := mul_nonneg hκ (sq_nonneg _)
  have h3 : u0 ^ 2 ≤ uh ^ 2 := by
    have : kp * u0 ^ 2 ≤ kp * uh ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this hkp
  exact abs_le.mpr (abs_le_of_sq_le_sq' h3 huh)

/-- Step: the multiple from the tip value. -/
theorem BoundSys.r_abs_le
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {F dc uh ra H0pL tFU : ℝ} (hR : Rest F dc) (hF : 0 ≤ F) (hu : |u0| ≤ uh)
    (H0 : 0 < H0pL) (H1 : H0pL ≤ H0p) (T2 : tF ≤ tFU)
    (c : uh + tFU * F + dc ≤ ra * H0pL) : |rh| ≤ ra := by
  have h := S.tip F dc hR
  have t1 : tF * F ≤ tFU * F := mul_le_mul_of_nonneg_right T2 hF
  have h2 : |rh * H0p| ≤ |u0 + rh * H0p| + |u0| := by
    have := abs_sub (u0 + rh * H0p) u0
    simpa using this
  rw [abs_mul, abs_of_pos (H0.trans_le H1)] at h2
  have h3 : |rh| * H0pL ≤ |rh| * H0p := mul_le_mul_of_nonneg_left H1 (abs_nonneg _)
  have h4 : |rh| * H0pL ≤ ra * H0pL := by linarith
  exact le_of_mul_le_mul_right h4 H0

/-- Step: upper bound of the tip value. -/
theorem BoundSys.u0_hi
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {F dc uh ra H0pU tFU : ℝ} (hR : Rest F dc) (hF : 0 ≤ F) (hra : |rh| ≤ ra)
    (H0 : 0 ≤ H0p) (H2 : H0p ≤ H0pU) (T2 : tF ≤ tFU)
    (c : ra * H0pU + tFU * F + dc ≤ uh) : |u0| ≤ uh := by
  have h := S.tip F dc hR
  have t1 : tF * F ≤ tFU * F := mul_le_mul_of_nonneg_right T2 hF
  have h2 : |u0| ≤ |u0 + rh * H0p| + |rh * H0p| := by
    have := abs_sub (u0 + rh * H0p) (rh * H0p)
    simpa using this
  rw [abs_mul, abs_of_nonneg H0] at h2
  have h3 : |rh| * H0p ≤ ra * H0pU := mul_le_mul hra H2 H0 ((abs_nonneg _).trans hra)
  linarith

/-- Step: lower bound of the tip value (for a positive multiple). -/
theorem BoundSys.u0_lo
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {F dc um rL H0pL tFU : ℝ} (hR : Rest F dc) (hF : 0 ≤ F) (hr : rL ≤ rh) (hrL : 0 ≤ rL)
    (H0 : 0 ≤ H0pL) (H1 : H0pL ≤ H0p) (T2 : tF ≤ tFU)
    (c : um ≤ rL * H0pL - (tFU * F + dc)) : um ≤ |u0| := by
  have h := S.tip F dc hR
  have t1 : tF * F ≤ tFU * F := mul_le_mul_of_nonneg_right T2 hF
  have h2 : |rh * H0p| ≤ |u0 + rh * H0p| + |u0| := by
    have := abs_sub (u0 + rh * H0p) u0
    simpa using this
  have h3 : rL * H0pL ≤ rh * H0p := mul_le_mul hr H1 H0 (hrL.trans hr)
  have h4 := le_abs_self (rh * H0p)
  linarith

/-- Step: lower bound of the far-wake strain from the momentum balance. -/
theorem BoundSys.eps_mom_lo
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {F dc rU bkL bkU kbL kbU mFU mCU t X eL : ℝ} (hR : Rest F dc) (hF : 0 ≤ F)
    (hdc : 0 ≤ dc) (hr : rh ≤ rU)
    (B0 : 0 < bkL) (B1 : bkL ≤ b - k₁) (B2 : b - k₁ ≤ bkU)
    (K0 : 0 ≤ kbL) (K1 : kbL ≤ k - b) (K2 : k - b ≤ kbU)
    (F0 : 0 ≤ mF) (F2 : mF ≤ mFU) (C0 : 0 ≤ mC) (C2 : mC ≤ mCU)
    (c1 : rU * kbL ≤ t) (c2 : rU * kbU ≤ t)
    (c3 : X ≤ (k - k₁) * d - t - (mFU * F + dc) * mCU)
    (c4 : eL * bkL ≤ X) (c5 : eL * bkU ≤ X) : eL ≤ ε := by
  have h := (abs_le.mp (S.mom F dc hR)).1
  have t1 : rh * (k - b) ≤ t := mul_box_hi hr K0 K1 K2 c1 c2
  have t2 : mF * F ≤ mFU * F := mul_le_mul_of_nonneg_right F2 hF
  have t3 : (mF * F + dc) * mC ≤ (mFU * F + dc) * mCU :=
    mul_le_mul (by linarith) C2 C0 (by nlinarith [mul_nonneg (F0.trans F2) hF])
  have t4 : eL * (b - k₁) ≤ X := lin_between_hi B1 B2 c4 c5
  have hb : 0 < b - k₁ := B0.trans_le B1
  have : eL * (b - k₁) ≤ ε * (b - k₁) := by linarith
  exact le_of_mul_le_mul_right this hb

/-- Step: upper bound of the far-wake strain from the energy. -/
theorem BoundSys.eps_ell_hi
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {pm um bkL sU : ℝ} (hκ : 0 ≤ k - k₁) (hkp : 0 ≤ kp) (hp0 : 0 ≤ pm) (hp : pm ≤ |φ|)
    (hu0 : 0 ≤ um) (hu : um ≤ |u0|) (B0 : 0 < bkL) (B1 : bkL ≤ b - k₁) (hs : 0 ≤ sU)
    (c : (k - k₁) * (d ^ 2 - pm ^ 2) - kp * um ^ 2 ≤ bkL * sU ^ 2) : ε ≤ sU := by
  have h := S.ell
  have h1 : pm ^ 2 ≤ φ ^ 2 := by rw [← sq_abs φ]; nlinarith
  have h2 : um ^ 2 ≤ u0 ^ 2 := by rw [← sq_abs u0]; nlinarith
  have h3 : (b - k₁) * ε ^ 2 ≤ (b - k₁) * sU ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hκ, mul_le_mul_of_nonneg_left h2 hkp,
      mul_le_mul_of_nonneg_right B1 (sq_nonneg sU)]
  have h4 : ε ^ 2 ≤ sU ^ 2 := le_of_mul_le_mul_left h3 (B0.trans_le B1)
  exact (abs_le_of_sq_le_sq' h4 hs).2

/-- Step: lower bound of the far-wake strain from the energy, once it is nonnegative. -/
theorem BoundSys.eps_ell_lo
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {ph uh bkU sL : ℝ} (hκ : 0 ≤ k - k₁) (hkp : 0 ≤ kp) (hp : |φ| ≤ ph) (hu : |u0| ≤ uh)
    (B0 : 0 < b - k₁) (B2 : b - k₁ ≤ bkU) (hε : 0 ≤ ε)
    (c : bkU * sL ^ 2 ≤ (k - k₁) * (d ^ 2 - ph ^ 2) - kp * uh ^ 2) : sL ≤ ε := by
  have h := S.ell
  have h1 : φ ^ 2 ≤ ph ^ 2 := by rw [← sq_abs φ]; nlinarith [abs_nonneg φ]
  have h2 : u0 ^ 2 ≤ uh ^ 2 := by rw [← sq_abs u0]; nlinarith [abs_nonneg u0]
  have h3 : (b - k₁) * sL ^ 2 ≤ (b - k₁) * ε ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hκ, mul_le_mul_of_nonneg_left h2 hkp,
      mul_le_mul_of_nonneg_right B2 (sq_nonneg sL)]
  have h4 : sL ^ 2 ≤ ε ^ 2 := le_of_mul_le_mul_left h3 B0
  exact (abs_le_of_sq_le_sq' h4 hε).2

/-- Step: upper bound of the strain on the window. -/
theorem BoundSys.win_hi
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {gL F dc f1 qL ρ e1U M rL rU ra pU e1L' e1U' rqU w1U ccL ccU a : ℝ}
    (hgL : WkL gL) (hR : Rest F dc) (hF : 0 ≤ F)
    (hr1 : rL ≤ rh) (hr2 : rh ≤ rU) (hra : |rh| ≤ ra) (hφ : φ ≤ pU)
    (E0 : 0 ≤ e1L') (E1 : e1L' ≤ e1) (E2 : e1 ≤ e1U') (Q0 : 0 ≤ rq) (Q2 : rq ≤ rqU)
    (W2 : w1 ≤ w1U) (C0 : 0 ≤ ccL) (C1 : ccL ≤ cc) (C2 : cc ≤ ccU)
    (c1 : w1U * F + 2 * dc ≤ f1)
    (c2 : qL ≤ emn * rL - ra * rqU) (c3 : qL ≤ emn * rU - ra * rqU)
    (c4 : qL ≤ emx * rL - ra * rqU) (c5 : qL ≤ emx * rU - ra * rqU)
    (c6 : 2 * k * ρ ≤ k * (qL - d - f1) + k₁ * gL)
    (c7 : rU * e1L' ≤ a) (c8 : rU * e1U' ≤ a) (c9 : a + ra * rqU - d + f1 ≤ e1U)
    (c10 : pU ≤ M) (c11 : e1U ≤ M)
    (c12 : (pU - ρ) + (e1U - ρ) * ccL ≤ M - ρ) (c13 : (pU - ρ) + (e1U - ρ) * ccU ≤ M - ρ)
    (c14 : (pU - ρ) * ccL + (e1U - ρ) ≤ M - ρ) (c15 : (pU - ρ) * ccU + (e1U - ρ) ≤ M - ρ) :
    WnU M := by
  have t0 : |rh| * rq ≤ ra * rqU := mul_le_mul hra Q2 Q0 ((abs_nonneg _).trans hra)
  have t1 : qL + ra * rqU ≤ emn * rh := lin_between_lo hr1 hr2 (by linarith) (by linarith)
  have t2 : qL + ra * rqU ≤ emx * rh := lin_between_lo hr1 hr2 (by linarith) (by linarith)
  have t3 : rh * e1 ≤ a := mul_box_hi hr2 E0 E1 E2 c7 c8
  have t4 : w1 * F ≤ w1U * F := mul_le_mul_of_nonneg_right W2 hF
  have t5 : (e1U - ρ) * cc ≤ M - ρ - (pU - ρ) :=
    lin_between_hi C1 C2 (by linarith) (by linarith)
  have t6 : (pU - ρ) * cc ≤ M - ρ - (e1U - ρ) :=
    lin_between_hi C1 C2 (by linarith) (by linarith)
  have hcc : 0 ≤ cc := C0.trans C1
  have t7 : cc * (φ - ρ) ≤ cc * (pU - ρ) := mul_le_mul_of_nonneg_left (by linarith) hcc
  refine S.winU gL F dc f1 qL ρ e1U M hgL hR (by linarith) (by linarith) (by linarith) c6
    (by linarith) (by linarith) c11 (by linarith) (by linarith)

/-- Step: lower bound of the strain on the window. -/
theorem BoundSys.win_lo
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {gU F dc f1 qU ρ e1L m rL rU ra pL e1L' e1U' rqU w1U ccL ccU a : ℝ}
    (hgU : WkU gU) (hR : Rest F dc) (hF : 0 ≤ F)
    (hr1 : rL ≤ rh) (hr2 : rh ≤ rU) (hra : |rh| ≤ ra) (hφ : pL ≤ φ)
    (E0 : 0 ≤ e1L') (E1 : e1L' ≤ e1) (E2 : e1 ≤ e1U') (Q0 : 0 ≤ rq) (Q2 : rq ≤ rqU)
    (W2 : w1 ≤ w1U) (C0 : 0 ≤ ccL) (C1 : ccL ≤ cc) (C2 : cc ≤ ccU)
    (c1 : w1U * F + 2 * dc ≤ f1)
    (c2 : emn * rL + ra * rqU ≤ qU) (c3 : emn * rU + ra * rqU ≤ qU)
    (c4 : emx * rL + ra * rqU ≤ qU) (c5 : emx * rU + ra * rqU ≤ qU)
    (c6 : k * (qU - d + f1) + k₁ * gU ≤ 2 * k * ρ)
    (c7 : a ≤ rL * e1L') (c8 : a ≤ rL * e1U') (c9 : e1L ≤ a - ra * rqU - d - f1)
    (c10 : m ≤ pL) (c11 : m ≤ e1L)
    (c12 : m - ρ ≤ (pL - ρ) + (e1L - ρ) * ccL) (c13 : m - ρ ≤ (pL - ρ) + (e1L - ρ) * ccU)
    (c14 : m - ρ ≤ (pL - ρ) * ccL + (e1L - ρ)) (c15 : m - ρ ≤ (pL - ρ) * ccU + (e1L - ρ)) :
    WnL m := by
  have t0 : |rh| * rq ≤ ra * rqU := mul_le_mul hra Q2 Q0 ((abs_nonneg _).trans hra)
  have t1 : emn * rh ≤ qU - ra * rqU := lin_between_hi hr1 hr2 (by linarith) (by linarith)
  have t2 : emx * rh ≤ qU - ra * rqU := lin_between_hi hr1 hr2 (by linarith) (by linarith)
  have t3 : a ≤ rh * e1 := mul_box_lo hr1 E0 E1 E2 c7 c8
  have t4 : w1 * F ≤ w1U * F := mul_le_mul_of_nonneg_right W2 hF
  have t5 : m - ρ - (pL - ρ) ≤ (e1L - ρ) * cc :=
    lin_between_lo C1 C2 (by linarith) (by linarith)
  have t6 : m - ρ - (e1L - ρ) ≤ (pL - ρ) * cc :=
    lin_between_lo C1 C2 (by linarith) (by linarith)
  have hcc : 0 ≤ cc := C0.trans C1
  have t7 : cc * (pL - ρ) ≤ cc * (φ - ρ) := mul_le_mul_of_nonneg_left (by linarith) hcc
  refine S.winL gU F dc f1 qU ρ e1L m hgU hR (by linarith) (by linarith) (by linarith) c6
    (by linarith) (by linarith) c11 (by linarith) (by linarith)

/-- Step: upper bound of the wake strain. -/
theorem BoundSys.wake_hi
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {hU g eU bkL bkU : ℝ} (hhU : WnU hU) (hε : ε ≤ eU)
    (B0 : 0 < bkL) (B1 : bkL ≤ b - k₁) (B2 : b - k₁ ≤ bkU) (hk₁ : 0 ≤ k₁)
    (c1 : eU ≤ g + d)
    (c2 : (eU - g - d) * bkL ≤ (g + d) * k₁ / 2 + (k - k₁) * d / 2 - k * (hU + d) / 2)
    (c3 : (eU - g - d) * bkU ≤ (g + d) * k₁ / 2 + (k - k₁) * d / 2 - k * (hU + d) / 2) :
    WkU g := by
  have hb : 0 < b - k₁ := B0.trans_le B1
  have hb2 : 0 < b - k₁ / 2 := by linarith
  have t1 : (eU - g - d) * (b - k₁)
      ≤ (g + d) * k₁ / 2 + (k - k₁) * d / 2 - k * (hU + d) / 2 := lin_between_hi B1 B2 c2 c3
  have t2 : (b - k₁) * ε ≤ (b - k₁) * eU := mul_le_mul_of_nonneg_left hε hb.le
  refine S.wakeU hU g hhU (by linarith) ?_
  rw [div_le_iff₀ hb2]
  nlinarith

/-- Step: lower bound of the wake strain. -/
theorem BoundSys.wake_lo
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {hL g eL bkL bkU : ℝ} (hhL : WnL hL) (hε : eL ≤ ε)
    (B0 : 0 < bkL) (B1 : bkL ≤ b - k₁) (B2 : b - k₁ ≤ bkU) (hk₁ : 0 ≤ k₁)
    (c1 : g + d ≤ eL)
    (c2 : (g + d) * k₁ / 2 + (k - k₁) * d / 2 - k * (hL + d) / 2 ≤ (eL - g - d) * bkL)
    (c3 : (g + d) * k₁ / 2 + (k - k₁) * d / 2 - k * (hL + d) / 2 ≤ (eL - g - d) * bkU) :
    WkL g := by
  have hb : 0 < b - k₁ := B0.trans_le B1
  have hb2 : 0 < b - k₁ / 2 := by linarith
  have t1 : (g + d) * k₁ / 2 + (k - k₁) * d / 2 - k * (hL + d) / 2
      ≤ (eL - g - d) * (b - k₁) := lin_between_lo B1 B2 c2 c3
  have t2 : (b - k₁) * eL ≤ (b - k₁) * ε := mul_le_mul_of_nonneg_left hε hb.le
  refine S.wakeL hL g hhL (by linarith) ?_
  rw [le_div_iff₀ hb2]
  nlinarith

/-- **Closing the a-priori bound**: if a symmetric bound `B` of the wake strain together with
the bound `lam B + c` of the window strain reproduces itself as `α B + β`, `α < 1`, then the
bound holds with the fixed point `β / (1 - α)`. -/
theorem BoundSys.closure
    (S : BoundSys k k₁ kp b d WkL WkU WnL WnU Rest rh φ ε u0 Ah Ch Gm rx sm smu Ev Mv rv am amu
      emn emx e1 rq w1 cc mF mC H0p tF cF1 cF2 cC1 cC2)
    {α β lam c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hstep : ∀ B, 0 ≤ B → WkL (-B) → WkU B → WnL (-(lam * B + c)) → WnU (lam * B + c) →
      WkL (-(α * B + β)) ∧ WkU (α * B + β) ∧ WnL (-(lam * (α * B + β) + c))
        ∧ WnU (lam * (α * B + β) + c)) :
    WkL (-(β / (1 - α))) ∧ WkU (β / (1 - α)) ∧ WnL (-(lam * (β / (1 - α)) + c))
      ∧ WnU (lam * (β / (1 - α)) + c) := by
  obtain ⟨G, h, a1, a2, a3, a4⟩ := S.apriori
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = max (max G 0) ((h - c) / lam) := ⟨_, rfl⟩
  have b1 : G ≤ B₀ := by rw [hB₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have b2 : 0 ≤ B₀ := by rw [hB₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have b3 : h ≤ lam * B₀ + c := by
    have : (h - c) / lam ≤ B₀ := by rw [hB₀]; exact le_max_right _ _
    rw [div_le_iff₀ hlam] at this
    linarith
  have key := affine_closure
    (P := fun B => 0 ≤ B ∧ WkL (-B) ∧ WkU B ∧ WnL (-(lam * B + c)) ∧ WnU (lam * B + c))
    (α := α) (β := β) (B₀ := B₀) hα0 hα1
    (fun u L hu hall => ⟨ge_of_tendsto' hu fun n => (hall n).1,
      S.wkLclosed _ _ hu.neg fun n => (hall n).2.1,
      S.wkUclosed _ _ hu fun n => (hall n).2.2.1,
      S.wnLclosed _ _ ((hu.const_mul lam).add_const c).neg fun n => (hall n).2.2.2.1,
      S.wnUclosed _ _ ((hu.const_mul lam).add_const c) fun n => (hall n).2.2.2.2⟩)
    (fun B hB => ⟨by nlinarith [mul_nonneg hα0 hB.1],
      hstep B hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2⟩)
    ⟨b2, S.wkLmono _ _ a1 (by linarith), S.wkUmono _ _ a2 b1,
      S.wnLmono _ _ a3 (by linarith), S.wnUmono _ _ a4 b3⟩
  exact key.2

end LatticeFracture

/-
# The bound system of a trial position: range predicates and the simple relations

The predicates of `BoundSys` for a solution of the affine problem (`wkL`, `wkU`: bounds of
the wake strain minus `d`; `wnL`, `wnU`: the same on the window; `restP`: the rest right of
the window is at most `F e^{-7/2 (η - ηs - 1)} + dc`), and the relations of the bound system
that need no coefficient integrals: window, wake, momentum, tip value, rest, a-priori bound,
monotonicity and closedness.
-/
import LatticeFracture.Fracture.WindowBounds
import LatticeFracture.Fracture.WakeEnergy
import LatticeFracture.Fracture.MomentumLocal
import LatticeFracture.Fracture.RestBound
import LatticeFracture.Analytic.BoundSys

namespace LatticeFracture

open Set Filter Topology MeasureTheory Real

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- `g` is a lower bound of the wake strain minus `d`. -/
def wkL (U : ℝ → ℝ) (ηs d g : ℝ) : Prop := ∀ s, s ≤ ηs → g ≤ U (s + 1) - U s - d

/-- `g` is an upper bound of the wake strain minus `d`. -/
def wkU (U : ℝ → ℝ) (ηs d g : ℝ) : Prop := ∀ s, s ≤ ηs → U (s + 1) - U s - d ≤ g

/-- `m` is a lower bound of the window strain minus `d`. -/
def wnL (U : ℝ → ℝ) (ηs d m : ℝ) : Prop :=
  ∀ s, ηs ≤ s → s ≤ ηs + 1 → m ≤ U (s + 1) - U s - d

/-- `M` is an upper bound of the window strain minus `d`. -/
def wnU (U : ℝ → ℝ) (ηs d M : ℝ) : Prop :=
  ∀ s, ηs ≤ s → s ≤ ηs + 1 → U (s + 1) - U s - d ≤ M

/-- The weight of the rest right of the window. -/
noncomputable def restW (ηs F dc s : ℝ) : ℝ := F * exp (-(7 / 2) * (s - ηs - 1)) + dc

/-- The rest right of the window is at most `restW`. -/
def restP (U H : ℝ → ℝ) (cT ηs F dc : ℝ) : Prop :=
  0 ≤ F ∧ ∀ s, ηs + 1 ≤ s → |U s - cT * H s| ≤ restW ηs F dc s

theorem restW_continuous {F dc : ℝ} : Continuous (restW ηs F dc) := by
  unfold restW; fun_prop

theorem restW_le {F dc s y : ℝ} (hF : 0 ≤ F) (hs : ηs + 1 + y ≤ s) :
    restW ηs F dc s ≤ F * exp (-(7 / 2) * y) + dc := by
  unfold restW
  have : exp (-(7 / 2) * (s - ηs - 1)) ≤ exp (-(7 / 2) * y) :=
    exp_le_exp.mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left this hF]

theorem restP_mono {H : ℝ → ℝ} {cT F dc F' dc' : ℝ} (h : restP U H cT ηs F dc) (h1 : F ≤ F')
    (h2 : dc ≤ dc') : restP U H cT ηs F' dc' := by
  refine ⟨h.1.trans h1, fun s hs => (h.2 s hs).trans ?_⟩
  unfold restW
  nlinarith [mul_le_mul_of_nonneg_right h1 (exp_pos (-(7 / 2) * (s - ηs - 1))).le]

theorem wkL_closed {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (h : ∀ n, wkL U ηs d (u n)) : wkL U ηs d L :=
  fun s hs => le_of_tendsto' hu fun n => h n s hs

theorem wkU_closed {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (h : ∀ n, wkU U ηs d (u n)) : wkU U ηs d L :=
  fun s hs => ge_of_tendsto' hu fun n => h n s hs

theorem wnL_closed {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (h : ∀ n, wnL U ηs d (u n)) : wnL U ηs d L :=
  fun s hs hs' => le_of_tendsto' hu fun n => h n s hs hs'

theorem wnU_closed {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (h : ∀ n, wnU U ηs d (u n)) : wnU U ηs d L :=
  fun s hs hs' => ge_of_tendsto' hu fun n => h n s hs hs'

/-- A-priori bounds of the wake and window strains. -/
theorem AffSol.sys_apriori (h : AffSol k k₁ kp b ηs d ε E U U1) :
    ∃ G m, wkL U ηs d (-G) ∧ wkU U ηs d G ∧ wnL U ηs d (-m) ∧ wnU U ηs d m := by
  obtain ⟨B, hB⟩ := h.strain_bounded (ηs + 1)
  have key : ∀ s, s ≤ ηs + 1 →
      -(B + |d|) ≤ U (s + 1) - U s - d ∧ U (s + 1) - U s - d ≤ B + |d| := fun s hs => by
    have h1 := abs_le.mp (hB s hs)
    have h2 := abs_le.mp (le_refl |d|)
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  exact ⟨B + |d|, B + |d|, fun s hs => (key s (by linarith)).1,
    fun s hs => (key s (by linarith)).2, fun s _ hs => (key s hs).1,
    fun s _ hs => (key s hs).2⟩

/-- Wake relation, upper bound. -/
theorem AffSol.sys_wakeU (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k) (hk₁ : 0 ≤ k₁)
    (hb : k₁ < b) (hηs : ηs ≤ -1) {hU g : ℝ} (hw : wnU U ηs d hU) (c1 : ε ≤ g + d)
    (c2 : ((b - k₁) * ε - (k - k₁) * d / 2 + k * (hU + d) / 2) / (b - k₁ / 2) ≤ g + d) :
    wkU U ηs d g := by
  intro s hs
  have key := h.wake_strain_le_eps hk₁ hb hηs (P := k * (hU + d))
    (fun t ht1 ht2 => mul_le_mul_of_nonneg_left
      (by linarith [hw t ht1.le ht2.le]) hk) hs
  linarith [max_le c1 c2]

/-- Wake relation, lower bound. -/
theorem AffSol.sys_wakeL (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k) (hk₁ : 0 ≤ k₁)
    (hb : k₁ < b) (hηs : ηs ≤ -1) {hL g : ℝ} (hw : wnL U ηs d hL) (c1 : g + d ≤ ε)
    (c2 : g + d ≤ ((b - k₁) * ε - (k - k₁) * d / 2 + k * (hL + d) / 2) / (b - k₁ / 2)) :
    wkL U ηs d g := by
  intro s hs
  have key := h.wake_strain_ge_eps hk₁ hb hηs (P := k * (hL + d))
    (fun t ht1 ht2 => mul_le_mul_of_nonneg_left
      (by linarith [hw t ht1.le ht2.le]) hk) hs
  linarith [le_min c1 c2]

/-- Window relation, upper bound. The harmonic strain of the bonds right of the window is
`-p` times a number between `emn` and `emx`, and `-p e1` for the first of them. -/
theorem AffSol.sys_winU (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2)
    (hb : 0 < b) (hk : 0 < k) (hk₁ : 0 ≤ k₁) {ν cc : ℝ} (hν : 0 < ν) (hπ : ν ≤ π / 2)
    (hνb : ν ^ 2 * b = 2 * k) (hc : 2 * sin (ν / 2) ≤ (1 + cc) * sin ν) (hcc : 0 ≤ cc)
    {H : ℝ → ℝ} {cT p emn emx e1 : ℝ}
    (hE : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 →
      emn * p ≤ -(H (s + 1) - H s) ∧ -(H (s + 1) - H s) ≤ emx * p)
    (he1 : e1 * p = -(H (ηs + 2) - H (ηs + 1)))
    {gL F dc f1 qL ρ e1U M : ℝ} (hg : wkL U ηs d gL) (hR : restP U H cT ηs F dc)
    (c1 : (1 + exp (-(7 / 2))) * F + 2 * dc ≤ f1)
    (c2 : qL ≤ -cT * p * emn - |(-cT * p)| * 0) (c3 : qL ≤ -cT * p * emx - |(-cT * p)| * 0)
    (c4 : 2 * k * ρ ≤ k * (qL - d - f1) + k₁ * gL)
    (c5 : -cT * p * e1 + |(-cT * p)| * 0 - d + f1 ≤ e1U)
    (c6 : U (ηs + 1) - U ηs - d ≤ M) (c7 : e1U ≤ M)
    (c8 : (U (ηs + 1) - U ηs - d - ρ) + cc * (e1U - ρ) ≤ M - ρ)
    (c9 : cc * (U (ηs + 1) - U ηs - d - ρ) + (e1U - ρ) ≤ M - ρ) : wnU U ηs d M := by
  intro x hx1 hx2
  refine h.window_le_wt hηs hb hk hk₁ hν hπ hνb hc hcc (H := H) (wt := restW ηs F dc)
    (c := cT) (f1 := f1) (glo := gL) (qL := qL) (e1U := e1U) hR.2 ?_ ?_ ?_ c4 ?_ c6 c7 c8 c9
    hx1 hx2
  · intro s hs1 hs2
    have a1 := restW_le (ηs := ηs) (F := F) (dc := dc) (s := s) (y := 0) hR.1 (by linarith)
    have a2 := restW_le (ηs := ηs) (F := F) (dc := dc) (s := s + 1) (y := 1) hR.1
      (by linarith)
    simp only [mul_zero, exp_zero, mul_one] at a1 a2
    linarith
  · intro t ht1 ht2
    have := hg (t - 1) (by linarith)
    rwa [sub_add_cancel] at this
  · intro s hs1 hs2
    obtain ⟨a1, a2⟩ := hE s hs1 hs2
    have := lin_between_lo (c := -cT) a1 a2 (lo := qL) (by linarith) (by linarith)
    linarith
  · have : cT * (H (ηs + 2) - H (ηs + 1)) = -cT * p * e1 := by
      linear_combination cT * he1
    linarith

/-- Window relation, lower bound. -/
theorem AffSol.sys_winL (h : AffSol k k₁ kp b ηs d ε E U U1) (hηs : ηs ≤ -2)
    (hb : 0 < b) (hk : 0 < k) (hk₁ : 0 ≤ k₁) {ν cc : ℝ} (hν : 0 < ν) (hπ : ν ≤ π / 2)
    (hνb : ν ^ 2 * b = 2 * k) (hc : 2 * sin (ν / 2) ≤ (1 + cc) * sin ν) (hcc : 0 ≤ cc)
    {H : ℝ → ℝ} {cT p emn emx e1 : ℝ}
    (hE : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 →
      emn * p ≤ -(H (s + 1) - H s) ∧ -(H (s + 1) - H s) ≤ emx * p)
    (he1 : e1 * p = -(H (ηs + 2) - H (ηs + 1)))
    {gU F dc f1 qU ρ e1L m : ℝ} (hg : wkU U ηs d gU) (hR : restP U H cT ηs F dc)
    (c1 : (1 + exp (-(7 / 2))) * F + 2 * dc ≤ f1)
    (c2 : -cT * p * emn + |(-cT * p)| * 0 ≤ qU) (c3 : -cT * p * emx + |(-cT * p)| * 0 ≤ qU)
    (c4 : k * (qU - d + f1) + k₁ * gU ≤ 2 * k * ρ)
    (c5 : e1L ≤ -cT * p * e1 - |(-cT * p)| * 0 - d - f1)
    (c6 : m ≤ U (ηs + 1) - U ηs - d) (c7 : m ≤ e1L)
    (c8 : m - ρ ≤ (U (ηs + 1) - U ηs - d - ρ) + cc * (e1L - ρ))
    (c9 : m - ρ ≤ cc * (U (ηs + 1) - U ηs - d - ρ) + (e1L - ρ)) : wnL U ηs d m := by
  intro x hx1 hx2
  refine h.window_ge_wt hηs hb hk hk₁ hν hπ hνb hc hcc (H := H) (wt := restW ηs F dc)
    (c := cT) (f1 := f1) (ghi := gU) (qU := qU) (e1L := e1L) hR.2 ?_ ?_ ?_ c4 ?_ c6 c7 c8 c9
    hx1 hx2
  · intro s hs1 hs2
    have a1 := restW_le (ηs := ηs) (F := F) (dc := dc) (s := s) (y := 0) hR.1 (by linarith)
    have a2 := restW_le (ηs := ηs) (F := F) (dc := dc) (s := s + 1) (y := 1) hR.1
      (by linarith)
    simp only [mul_zero, exp_zero, mul_one] at a1 a2
    linarith
  · intro t ht1 ht2
    have := hg (t - 1) (by linarith)
    rwa [sub_add_cancel] at this
  · intro s hs1 hs2
    obtain ⟨a1, a2⟩ := hE s hs1 hs2
    have := lin_between_hi (c := -cT) a1 a2 (hi := qU) (by linarith) (by linarith)
    linarith
  · have : cT * (H (ηs + 2) - H (ηs + 1)) = -cT * p * e1 := by
      linear_combination cT * he1
    linarith

/-- Momentum relation. -/
theorem AffSol.sys_mom (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : 0 < b) (hk : 0 ≤ k)
    (hkp : 0 ≤ kp) (hηs : ηs ≤ -2) {H H1 : ℝ → ℝ} (hH : ∀ x, HasDerivAt H (H1 x) x)
    (hH1 : Continuous H1) (hμ : ∀ x, 0 ≤ x → x ≤ 1 → momFlux k kp b H H1 x = kp)
    {cT p F dc : ℝ} (hp : p * (k - b) = kp) (hR : restP U H cT ηs F dc) :
    |(b - k₁) * ε - (k - k₁) * d + (k - b) * (-cT * p)|
      ≤ (exp (7 / 2 * (ηs + 2)) * F + dc) * (2 * b + 2 * k + kp / 2) := by
  have key := h.momentum_rest_const hb hk hkp (by linarith) hH hH1 (c := cT)
    (δ := exp (7 / 2 * (ηs + 2)) * F + dc) hμ (fun t ht1 ht2 => by
      have a := restW_le (ηs := ηs) (F := F) (dc := dc) (s := t) (y := -1 - ηs - 1) hR.1
        (by linarith)
      have e : -(7 / 2 : ℝ) * (-1 - ηs - 1) = 7 / 2 * (ηs + 2) := by ring
      rw [e] at a
      linarith [hR.2 t (by linarith)])
  have e : (b - k₁) * ε - (k - k₁) * d + (k - b) * (-cT * p)
      = (b - k₁) * ε - (k - k₁) * d - cT * kp := by linear_combination -cT * hp
  rw [e]; exact key

/-- Tip relation. -/
theorem sys_tip {H : ℝ → ℝ} {cT p H0p F dc : ℝ} (hηs : ηs ≤ -1) (hH0 : H0p * p = H 0)
    (hR : restP U H cT ηs F dc) :
    |U 0 + -cT * p * H0p| ≤ exp (7 / 2 * (ηs + 1)) * F + dc := by
  have a := hR.2 0 (by linarith)
  have e : U 0 + -cT * p * H0p = U 0 - cT * H 0 := by linear_combination -cT * hH0
  rw [e]
  refine a.trans (le_of_eq ?_)
  unfold restW
  have : -(7 / 2 : ℝ) * (0 - ηs - 1) = 7 / 2 * (ηs + 1) := by ring
  rw [this]; ring

end LatticeFracture

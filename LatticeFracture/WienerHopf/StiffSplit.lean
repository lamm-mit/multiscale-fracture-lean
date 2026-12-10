/-
# The solution of the affine problem as a harmonic crack plus the response to the deficit force

The affine problem with crossing bond `ηs ≤ -1` is the harmonic chain with the deficit force
of the soft bonds (`AffForced`).  The force decays exponentially behind the tip, so its
transform is of the class the stiff solver accepts (`ForceTransform`), and the solver profile
`V` solves the harmonic chain with exactly this force.  The difference `U - V` is then a
steady crack of the harmonic chain without force, and by uniqueness it is a multiple of the
harmonic crack: `U = c H + V`.
-/
import LatticeFracture.WienerHopf.ForceTransform
import LatticeFracture.WienerHopf.UndWake
import LatticeFracture.WienerHopf.AffForced
import LatticeFracture.WienerHopf.Existence
import LatticeFracture.WienerHopf.Unique

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- The strip of the factorization data can be made narrower. -/
theorem WHData.mono {k b kp ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ} (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm)
    {σ' : ℝ} (h0 : 0 < σ') (h1 : σ' ≤ σ) : WHData k b kp ξ₁ ζ₁ σ' B Lp Lm where
  kd := W.kd
  hσ := h0
  hσh := h1.trans W.hσh
  Lp_diff ξ h := W.Lp_diff ξ (by linarith)
  Lm_diff ξ h := W.Lm_diff ξ (by linarith)
  Lp_bdd ξ h := W.Lp_bdd ξ (by linarith)
  Lm_bdd ξ h := W.Lm_bdd ξ (by linarith)
  fac ξ h := W.fac ξ (by linarith)

/-- A continuous function that has the continuous derivative `g` off a countable set has it
everywhere. -/
theorem hasDerivAt_of_off_countable {f g : ℝ → ℝ} {E : Set ℝ} {l u x : ℝ} (hE : E.Countable)
    (hf : Continuous f) (hg : Continuous g) (hl : l < x) (hu : x < u)
    (hd : ∀ t, l < t → t < u → t ∉ E → HasDerivAt f (g t) t) : HasDerivAt f (g x) x := by
  have hint : ∀ y ∈ Ioo l u, f y = f x + ∫ t in x..y, g t := by
    intro y hy
    have := integral_eq_of_hasDerivAt_off_countable f g (a := x) (b := y) hE hf.continuousOn
      (fun t ht => hd t ((lt_min hl hy.1).trans ht.1.1) (ht.1.2.trans (max_lt hu hy.2)) ht.2)
      (hg.intervalIntegrable _ _)
    linarith
  have := ((hg.integral_hasStrictDerivAt x x).hasDerivAt).const_add (f x)
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hl hu] with y hy
  exact hint y hy

section

variable {k m kp w : ℝ}

set_option maxHeartbeats 1000000 in
/-- The real part of the constructed profile is a steady lattice crack (with tip
displacement not yet normalised). -/
theorem WHData.solution_explicit {ξ₁ ζ₁ σ B : ℝ} {Lp Lm : ℂ → ℂ}
    (W : WHData k (m * w ^ 2) kp ξ₁ ζ₁ σ B Lp Lm) :
    ∃ (c₀ A φ C : ℝ) (U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w (-(UcF k (m * w ^ 2) kp σ Lp 0).re)
        (-(kp / (k - m * w ^ 2))) c₀ A ξ₁ φ C (σ / 4)
        (fun η => (UcF k (m * w ^ 2) kp σ Lp η).re)
        (fun η => (U1cF k (m * w ^ 2) kp σ Lp η).re) U2 := by
  obtain ⟨α₁, β₁, β₂, Cw, hw⟩ := W.wake
  obtain ⟨Cd, hd⟩ := W.decay
  obtain ⟨c₀, A, φ, hrw⟩ := real_wake (-(kp / (k - m * w ^ 2))) ξ₁ α₁ β₁ β₂
  have hb0 : m * w ^ 2 ≠ 0 := W.kd.hb.ne'
  have hcancel : ∀ X : ℝ, m * w ^ 2 * (X / (m * w ^ 2)) = X := fun X => by
    rw [mul_comm, div_mul_cancel₀ X hb0]
  refine ⟨c₀, A, φ, max Cd Cw,
    fun η => (((k : ℂ) * (UcF k (m * w ^ 2) kp σ Lp (η + 1) - 2 * UcF k (m * w ^ 2) kp σ Lp η
        + UcF k (m * w ^ 2) kp σ Lp (η + -1))
      - (kp : ℂ) * (if 0 < η then UcF k (m * w ^ 2) kp σ Lp η else 0))
        / ((m * w ^ 2 : ℝ) : ℂ)).re, ?_⟩
  exact
    { crack :=
        { deriv := fun η => hasDerivAt_re (W.UcF_hasDerivAt η)
          deriv2 := fun η hη => hasDerivAt_re (W.U1cF_hasDerivAt hη)
          cont1 := Complex.continuous_re.comp W.U1cF_continuous
          free := fun η hη => by
            beta_reduce
            rw [if_neg (not_lt.mpr hη.le), Complex.div_ofReal_re, hcancel, ← sub_eq_add_neg]
            simp
          bonded := fun η hη => by
            beta_reduce
            rw [if_pos hη, Complex.div_ofReal_re, hcancel, ← sub_eq_add_neg]
            simp }
      δ_pos := by linarith [W.hσ]
      ahead := fun η _ => by
        obtain ⟨h1, h2⟩ := hd η
        exact ⟨(Complex.abs_re_le_norm _).trans (h1.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))),
          (Complex.abs_re_le_norm _).trans (h2.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))⟩
      behind := fun η hη => by
        obtain ⟨h1, h2⟩ := hw η hη
        obtain ⟨r1, r2⟩ := hrw η
        rw [← r1, ← r2, ← Complex.sub_re, ← Complex.sub_re]
        exact ⟨(Complex.abs_re_le_norm _).trans (h1.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))),
          (Complex.abs_re_le_norm _).trans (h2.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))⟩
      disp := by have := W.kd.free_root; linarith
      ξ₁_ne := W.kd.hξ.ne'
      tip := by simp }

end

/-! ### The deficit force as a step force -/

/-- The deficit force behind the crossing bond. -/
noncomputable def affG1 (k k₁ : ℝ) (U : ℝ → ℝ) (η : ℝ) : ℝ :=
  -((k - k₁) * (U (η + 1) - 2 * U η + U (η - 1)))

/-- The deficit force on the window. -/
noncomputable def affG2 (k k₁ d : ℝ) (U : ℝ → ℝ) (η : ℝ) : ℝ := (k - k₁) * (U η - U (η - 1) - d)

/-- Derivative of the force on the window. -/
noncomputable def affG2' (k k₁ : ℝ) (U1 : ℝ → ℝ) (η : ℝ) : ℝ := (k - k₁) * (U1 η - U1 (η - 1))

theorem defS_eq_sfS (k k₁ d ηs : ℝ) (U : ℝ → ℝ) (η : ℝ) :
    defS k k₁ d ηs U η = sfS ηs (affG1 k k₁ U) (affG2 k k₁ d U) η := by
  unfold defS sfS affG1 affG2
  by_cases h1 : η < ηs
  · have h2 : η - 1 < ηs := by linarith
    simp only [h1, h2, if_true]; ring
  · by_cases h2 : η < ηs + 1
    · have h3 : η - 1 < ηs := by linarith
      simp only [h1, h2, h3, if_true, if_false]; ring
    · have h3 : ¬ (η - 1 < ηs) := by intro h; exact h2 (by linarith)
      simp only [h1, h2, h3, if_false]; ring

theorem rhsA_eq_defS (k k₁ kp ηs d : ℝ) (U : ℝ → ℝ) (η : ℝ) :
    rhsA k k₁ kp ηs d U η = k * (U (η + 1) - 2 * U η + U (η - 1))
      - kp * (if 0 < η then U η else 0) + defS k k₁ d ηs U η := by
  unfold rhsA rhsS kapS defS
  have e1 : (ηs ≤ η) = ¬ (η < ηs) := propext not_lt.symm
  have e2 : (ηs ≤ η - 1) = ¬ (η - 1 < ηs) := propext not_lt.symm
  simp only [e1, e2]
  by_cases h1 : η < ηs <;> by_cases h2 : η - 1 < ηs <;>
    simp only [h1, h2, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> ring

section

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- **The deficit force of a solution with an exponential wake is a step force.** -/
theorem AffSol.stepForce (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : k₁ ≤ k) (hηs : ηs ≤ -1)
    {γ C c0 : ℝ} (hγ : 0 < γ)
    (hw : ∀ η, η ≤ 0 → |U η - (ε * η + c0)| ≤ C * Real.exp (γ * η) ∧
      |U1 η - ε| ≤ C * Real.exp (γ * η)) :
    ∃ M : ℝ, StepForce ηs γ M (affG1 k k₁ U) (affG1 k k₁ U1) (affG2 k k₁ d U)
      (affG2' k k₁ U1) := by
  have hκ : 0 ≤ k - k₁ := by linarith
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hw 0 le_rfl).1
    simpa using this
  have hUc := h.cont
  have hU1c := h.cont1
  have hg2c : Continuous (affG2 k k₁ d U) := by unfold affG2; fun_prop
  have hg2c' : Continuous (affG2' k k₁ U1) := by unfold affG2'; fun_prop
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc ηs (ηs + 1))
    hg2c.continuousOn
  obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc ηs (ηs + 1))
    hg2c'.continuousOn
  have hd1 : ∀ (Y Y1 : ℝ → ℝ), (∀ η, HasDerivAt Y (Y1 η) η) →
      ∀ η, HasDerivAt (affG1 k k₁ Y) (affG1 k k₁ Y1 η) η := by
    intro Y Y1 hY η
    have tot := ((((HasDerivAt.comp_add_const η 1 (hY (η + 1))).sub ((hY η).const_mul 2)).add
      (HasDerivAt.comp_sub_const η 1 (hY (η - 1)))).const_mul (k - k₁)).neg
    exact tot.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
  -- the second difference of a function close to a line
  have hsd : ∀ (Y : ℝ → ℝ) (L : ℝ → ℝ), (∀ η, L (η + 1) - 2 * L η + L (η - 1) = 0) →
      (∀ η, η ≤ 0 → |Y η - L η| ≤ C * Real.exp (γ * η)) →
      ∀ η, η ≤ ηs → |affG1 k k₁ Y η| ≤ 4 * (k - k₁) * C * Real.exp (γ * (η - ηs)) := by
    intro Y L hL hY η hη
    have hX : ∀ t, t ≤ η + 1 → Real.exp (γ * t) ≤ Real.exp (γ * (η - ηs)) := by
      intro t ht
      refine Real.exp_le_exp.mpr ?_
      have : t ≤ η - ηs := by linarith
      exact mul_le_mul_of_nonneg_left this hγ.le
    have b1 := (hY (η + 1) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hX (η + 1) le_rfl) hC0)
    have b0 := (hY η (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hX η (by linarith)) hC0)
    have bm := (hY (η - 1) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hX (η - 1) (by linarith)) hC0)
    have e : Y (η + 1) - 2 * Y η + Y (η - 1)
        = (Y (η + 1) - L (η + 1)) - 2 * (Y η - L η) + (Y (η - 1) - L (η - 1)) := by
      linarith [hL η]
    have hs : |Y (η + 1) - 2 * Y η + Y (η - 1)| ≤ 4 * (C * Real.exp (γ * (η - ηs))) := by
      rw [e, abs_le]
      obtain ⟨p1, p2⟩ := abs_le.mp b1
      obtain ⟨p3, p4⟩ := abs_le.mp b0
      obtain ⟨p5, p6⟩ := abs_le.mp bm
      constructor <;> linarith
    unfold affG1
    rw [abs_neg, abs_mul, abs_of_nonneg hκ]
    calc (k - k₁) * |Y (η + 1) - 2 * Y η + Y (η - 1)|
        ≤ (k - k₁) * (4 * (C * Real.exp (γ * (η - ηs)))) := mul_le_mul_of_nonneg_left hs hκ
      _ = _ := by ring
  refine ⟨4 * (k - k₁) * C + |M2| + |M3|, hγ, hd1 U U1 h.deriv, ?_, ?_, hg2c', ?_, ?_⟩
  · unfold affG1; fun_prop
  · intro η
    have tot := ((h.deriv η).sub (HasDerivAt.comp_sub_const η 1 (h.deriv (η - 1)))).sub_const d
      |>.const_mul (k - k₁)
    exact tot.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
  · intro η hη
    have hM : 4 * (k - k₁) * C * Real.exp (γ * (η - ηs))
        ≤ (4 * (k - k₁) * C + |M2| + |M3|) * Real.exp (γ * (η - ηs)) :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M2, abs_nonneg M3]) (Real.exp_nonneg _)
    refine ⟨(hsd U (fun t => ε * t + c0) (fun t => by ring) (fun t ht => (hw t ht).1) η hη).trans
      hM, (hsd U1 (fun _ => ε) (fun t => by ring) (fun t ht => (hw t ht).2) η hη).trans hM⟩
  · intro η h1 h2
    have a1 := hM2 η ⟨h1, h2⟩
    have a2 := hM3 η ⟨h1, h2⟩
    rw [Real.norm_eq_abs] at a1 a2
    have hnn : 0 ≤ 4 * (k - k₁) * C := by positivity
    exact ⟨by linarith [le_abs_self M2, abs_nonneg M3], by linarith [le_abs_self M3, abs_nonneg M2]⟩

end

/-- The equation of the solver profile in real form. -/
theorem LowPair.re_deriv2 {k b kp σ ch Nf Cp Cn : ℝ} {F P Nw : ℂ → ℂ}
    (G : LowPair k b kp 0 σ ch F P Nw Nf Cp Cn) {η : ℝ} (hη : η ≠ 0) {S : ℝ}
    (hφ : HasDerivAt (LamG σ F) ((-S : ℝ) : ℂ) η) :
    HasDerivAt (fun x => (U1cG k b kp 0 σ F P x).re)
      ((k * ((UcG k b kp 0 σ F P (η + 1)).re - 2 * (UcG k b kp 0 σ F P η).re
          + (UcG k b kp 0 σ F P (η - 1)).re)
        - kp * (if 0 < η then (UcG k b kp 0 σ F P η).re else 0) + S) / b) η := by
  have := hasDerivAt_re (G.U1cG_hasDerivAt hη hφ)
  refine this.congr_deriv ?_
  rw [Complex.div_ofReal_re, ← sub_eq_add_neg]
  congr 1
  split_ifs <;> simp <;> ring

/-- Real part of a complex wake. -/
theorem real_wake' (ξ₁ : ℝ) (a α₁ β₁ β₂ : ℂ) : ∃ c₀ A φ : ℝ, ∀ η : ℝ,
    (a * η + α₁ * I + β₁ * (I * cexp (-(I * ξ₁ * η)))
        + β₂ * (I * cexp (-(I * (-ξ₁ : ℝ) * η)))).re = wakeU a.re c₀ A ξ₁ φ η ∧
    (a + β₁ * (ξ₁ * cexp (-(I * ξ₁ * η)))
        - β₂ * (ξ₁ * cexp (-(I * (-ξ₁ : ℝ) * η)))).re = wakeU1 a.re A ξ₁ φ η := by
  obtain ⟨c₀, A, φ, h⟩ := real_wake a.re ξ₁ α₁ β₁ β₂
  refine ⟨c₀, A, φ, fun η => ?_⟩
  obtain ⟨h1, h2⟩ := h η
  rw [← h1, ← h2]
  have e : (a * (η : ℂ)).re = ((a.re : ℂ) * η).re := by simp
  constructor
  · simp only [Complex.add_re, e]
  · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]

set_option maxHeartbeats 1600000 in
/-- **Splitting of the solution of the affine problem.**  A solution of the affine problem
with crossing bond `ηs ≤ -1`, exponential decay ahead of the tip and exponential approach to
a line behind it is a multiple of the harmonic crack plus the response of the harmonic chain
to the deficit force. -/
theorem AffSol.stiff_split {k k₁ kp m w ηs d ε ξ₁ ζ₁ σ B γ C c0 : ℝ} {E : Set ℝ}
    {U U1 : ℝ → ℝ} {Lp Lm : ℂ → ℂ}
    (h : AffSol k k₁ kp (m * w ^ 2) ηs d ε E U U1)
    (W : WHData k (m * w ^ 2) kp ξ₁ ζ₁ σ B Lp Lm) (hk : k₁ ≤ k) (hηs : ηs ≤ -1)
    (hγ : 0 < γ) (hσγ : σ ≤ γ)
    (ha : ∀ η, 0 ≤ η → |U η| ≤ C * Real.exp (-γ * η) ∧ |U1 η| ≤ C * Real.exp (-γ * η))
    (hw : ∀ η, η ≤ 0 → |U η - (ε * η + c0)| ≤ C * Real.exp (γ * η) ∧
      |U1 η - ε| ≤ C * Real.exp (γ * η)) :
    ∃ c : ℝ, ∀ η, U η = c * (UcF k (m * w ^ 2) kp σ Lp η).re
      + (UcG k (m * w ^ 2) kp 0 (σ / 2) (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))
          (gqP (qU k (m * w ^ 2) ξ₁) ζ₁ Lp Lm (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))) η).re := by
  obtain ⟨M, hS⟩ := h.stepForce hk hηs hγ hw
  obtain ⟨q0, Q⟩ := W.qwh
  have hσ := W.hσ
  have hσh := W.hσh
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hw 0 le_rfl).1
    simpa using this
  have hF := hS.fclass (s := σ / 2) (by linarith) (by linarith) (by linarith)
  have G := W.lowPair Q hF
  obtain ⟨a, α₁, β₁, β₂, K, hund⟩ := W.und_wake Q rfl hF
  have hLam := fun η => hS.LamG_eq (σ := σ / 2) (by linarith) G.lineBdd_F η
  have hb0 : m * w ^ 2 ≠ 0 := W.kd.hb.ne'
  have hcancel : ∀ X : ℝ, m * w ^ 2 * (X / (m * w ^ 2)) = X := fun X => by
    rw [mul_comm, div_mul_cancel₀ X hb0]
  obtain ⟨F, hFdef⟩ : ∃ F : ℂ → ℂ, F = sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U) := ⟨_, rfl⟩
  rw [← hFdef] at hF G hund hLam ⊢
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ → ℂ,
      V = UcG k (m * w ^ 2) kp 0 (σ / 2) F (gqP (qU k (m * w ^ 2) ξ₁) ζ₁ Lp Lm F) := ⟨_, rfl⟩
  obtain ⟨V1, hV1def⟩ : ∃ V1 : ℝ → ℂ,
      V1 = U1cG k (m * w ^ 2) kp 0 (σ / 2) F (gqP (qU k (m * w ^ 2) ξ₁) ζ₁ Lp Lm F) := ⟨_, rfl⟩
  have hVd : ∀ η, HasDerivAt V (V1 η) η := fun η => by
    rw [hVdef, hV1def]; exact G.UcG_hasDerivAt η
  have hVc : Continuous V := by rw [hVdef]; exact G.UcG_continuous
  have hV1c : Continuous V1 := by rw [hV1def]; exact G.U1cG_continuous
  have hVdec := fun η => G.decay (k := k) (b := m * w ^ 2) η
  have hVeq : ∀ η, η ≠ 0 → η ≠ ηs → η ≠ ηs + 1 → HasDerivAt (fun x => (V1 x).re)
      ((k * ((V (η + 1)).re - 2 * (V η).re + (V (η - 1)).re)
        - kp * (if 0 < η then (V η).re else 0) + defS k k₁ d ηs U η) / (m * w ^ 2)) η := by
    intro η h0 h1 h2
    have hφ : HasDerivAt (LamG (σ / 2) F) ((-(defS k k₁ d ηs U η) : ℝ) : ℂ) η := by
      have e : LamG (σ / 2) F
          = fun x => ((sfG ηs (affG1 k k₁ U) (affG2 k k₁ d U) x : ℝ) : ℂ) := funext hLam
      rw [e, defS_eq_sfS]
      exact (hS.sfG_hasDerivAt h1 h2).ofReal_comp
    have := G.re_deriv2 h0 hφ
    rw [hVdef, hV1def]
    exact this
  rw [← hVdef, ← hV1def] at hVdec hund
  rw [← hVdef]
  -- the difference
  obtain ⟨D, hDf⟩ : ∃ D : ℝ → ℝ, D = fun η => U η - (V η).re := ⟨_, rfl⟩
  obtain ⟨D1, hD1f⟩ : ∃ D1 : ℝ → ℝ, D1 = fun η => U1 η - (V1 η).re := ⟨_, rfl⟩
  have hD : ∀ η, D η = U η - (V η).re := fun η => by rw [hDf]
  have hD1 : ∀ η, D1 η = U1 η - (V1 η).re := fun η => by rw [hD1f]
  have hDc : Continuous D := by
    rw [hDf]; exact h.cont.sub (Complex.continuous_re.comp hVc)
  have hD1c : Continuous D1 := by
    rw [hD1f]; exact h.cont1.sub (Complex.continuous_re.comp hV1c)
  obtain ⟨D2, hD2⟩ : ∃ D2 : ℝ → ℝ, ∀ η, D2 η = (k * (D (η + 1) - 2 * D η + D (η - 1))
      - kp * (if 0 < η then D η else 0)) / (m * w ^ 2) := ⟨_, fun _ => rfl⟩
  have hDd : ∀ η, HasDerivAt D (D1 η) η := fun η => by
    rw [hDf, hD1]
    exact (h.deriv η).sub (hasDerivAt_re (hVd η))
  have hoff : ∀ t, t ∉ E → HasDerivAt D1 (D2 t) t := by
    intro t ht
    have m0 : t ≠ 0 := fun e => ht (h.sub (by simp [e]))
    have m1 : t ≠ ηs := fun e => ht (h.sub (by simp [e]))
    have m2 : t ≠ ηs + 1 := fun e => ht (h.sub (by simp [e]))
    have := (h.deriv2 t ht).sub (hVeq t m0 m1 m2)
    rw [hD1f]
    refine this.congr_deriv ?_
    rw [hD2, rhsA_eq_defS, ← sub_div, hD, hD, hD]
    congr 1
    split_ifs <;> ring
  have hgm : Continuous fun t => k * (D (t + 1) - 2 * D t + D (t - 1)) / (m * w ^ 2) := by
    fun_prop
  have hgp : Continuous fun t => (k * (D (t + 1) - 2 * D t + D (t - 1)) - kp * D t)
      / (m * w ^ 2) := by fun_prop
  have hDd2 : ∀ η, η ≠ 0 → HasDerivAt D1 (D2 η) η := by
    intro η hη
    rcases lt_or_gt_of_ne hη with hn | hp
    · have := hasDerivAt_of_off_countable (l := η - 1) (u := 0) (x := η) h.count hD1c hgm
        (by linarith) hn (fun t _ ht0 htE => (hoff t htE).congr_deriv (by
          rw [hD2, if_neg (not_lt.mpr ht0.le)]; ring))
      refine this.congr_deriv ?_
      rw [hD2, if_neg (not_lt.mpr hn.le)]; ring
    · have := hasDerivAt_of_off_countable (l := 0) (u := η + 1) (x := η) h.count hD1c hgp
        hp (by linarith) (fun t ht0 _ htE => (hoff t htE).congr_deriv (by
          rw [hD2, if_pos ht0]))
      refine this.congr_deriv ?_
      rw [hD2, if_pos hp]
  -- wake of the difference
  obtain ⟨c₀', A, φ, hrw⟩ := real_wake' ξ₁ a α₁ β₁ β₂
  obtain ⟨Kd, hKd⟩ : ∃ Kd : ℝ, Kd = phiC kp (σ / 2)
      (q0 * (σ / 2) ^ 2 / (16 * cR (σ / 2) ξ₁)) (sfNf ηs γ M (σ / 2))
      (supCp ζ₁ (σ / 2) B q0 (sfNf ηs γ M (σ / 2))) / 2 := ⟨_, rfl⟩
  rw [← hKd] at hVdec
  have hDsol : LatticeCrackSolution k m kp w (-D 0) (ε - a.re) (c0 - c₀') (-A) ξ₁ φ
      (C + |Kd| + |K / 2|) (σ / 2 / 4) D D1 D2 :=
    { crack :=
        { deriv := hDd
          deriv2 := hDd2
          cont1 := hD1c
          free := fun η hη => by
            rw [hD2, hcancel, if_neg (not_lt.mpr hη.le)]; ring
          bonded := fun η hη => by
            rw [hD2, hcancel, if_pos hη] }
      δ_pos := by linarith
      ahead := fun η hη => by
        obtain ⟨u1, u2⟩ := ha η hη
        obtain ⟨v1, v2⟩ := hVdec η
        have hX : Real.exp (-γ * η) ≤ Real.exp (-(σ / 2 / 4) * η) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ γ - σ / 2 / 4) hη]
        have hE0 := Real.exp_nonneg (-(σ / 2 / 4) * η)
        have w1 := (Complex.abs_re_le_norm (V η)).trans v1
        have w2 := (Complex.abs_re_le_norm (V1 η)).trans v2
        have t1 := mul_le_mul_of_nonneg_left hX hC0
        have t2 := mul_le_mul_of_nonneg_right (le_abs_self Kd) hE0
        have t3 := mul_nonneg (abs_nonneg (K / 2)) hE0
        rw [hD, hD1]
        constructor
        · refine (abs_sub _ _).trans ?_
          nlinarith
        · refine (abs_sub _ _).trans ?_
          nlinarith
      behind := fun η hη => by
        obtain ⟨u1, u2⟩ := hw η hη
        obtain ⟨v1, v2⟩ := hund η hη
        obtain ⟨r1, r2⟩ := hrw η
        have hX : Real.exp (γ * η) ≤ Real.exp (σ / 2 / 4 * η) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ γ - σ / 2 / 4) (neg_nonneg.mpr hη)]
        have hE0 := Real.exp_nonneg (σ / 2 / 4 * η)
        have w1 := (Complex.abs_re_le_norm _).trans v1
        have w2 := (Complex.abs_re_le_norm _).trans v2
        rw [Complex.sub_re, r1] at w1
        rw [Complex.sub_re, r2] at w2
        have t1 := mul_le_mul_of_nonneg_left hX hC0
        have t2 := mul_le_mul_of_nonneg_right (le_abs_self (K / 2)) hE0
        have t3 := mul_nonneg (abs_nonneg Kd) hE0
        have e1 : D η - wakeU (ε - a.re) (c0 - c₀') (-A) ξ₁ φ η
            = (U η - (ε * η + c0)) - ((V η).re - wakeU a.re c₀' A ξ₁ φ η) := by
          rw [hD]; unfold wakeU; ring
        have e2 : D1 η - wakeU1 (ε - a.re) (-A) ξ₁ φ η
            = (U1 η - ε) - ((V1 η).re - wakeU1 a.re A ξ₁ φ η) := by
          rw [hD1]; unfold wakeU1; ring
        rw [e1, e2]
        constructor
        · refine (abs_sub _ _).trans ?_
          nlinarith
        · refine (abs_sub _ _).trans ?_
          nlinarith
      disp := by have := W.kd.free_root; linarith
      ξ₁_ne := W.kd.hξ.ne'
      tip := by ring }
  obtain ⟨c₀H, AH, φH, CH, H2, hH⟩ := W.solution_explicit
  have hres := hH.resistance (ζ₁ := ζ₁) W.kd.hkp.ne' (by have := W.kd.bond_root; linarith)
  have hkb : 0 < k - m * w ^ 2 := by linarith [W.kd.hbk]
  have hH0 : (UcF k (m * w ^ 2) kp σ Lp 0).re ≠ 0 := by
    intro h0
    rw [h0] at hres
    have hq : 0 < kp / (k - m * w ^ 2) := div_pos W.kd.hkp hkb
    have hε : 0 < (-(kp / (k - m * w ^ 2))) ^ 2 := by rw [neg_sq]; exact pow_pos hq 2
    have hl : 0 < (k - m * w ^ 2) * (-(kp / (k - m * w ^ 2))) ^ 2 * ξ₁ ^ 2 :=
      mul_pos (mul_pos hkb hε) (pow_pos W.kd.hξ 2)
    have hz : kp * (-(0 : ℝ)) ^ 2 * ζ₁ ^ 2 = 0 := by simp
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = D 0 / (UcF k (m * w ^ 2) kp σ Lp 0).re := ⟨_, rfl⟩
  have hH' := hH.smul c
  have hr : c * -(UcF k (m * w ^ 2) kp σ Lp 0).re = -D 0 := by
    rw [hc]; field_simp
  rw [hr] at hH'
  have huniq := hDsol.unique hH' W.kd.hk.ne' W.kd.hkp.ne' (ζ₁ := ζ₁)
    (by have := W.kd.bond_root; linarith)
  refine ⟨c, fun η => ?_⟩
  have := congrFun huniq η
  rw [hD] at this
  linarith

/-- The splitting, with the inertia written as one number `b`. -/
theorem AffSol.stiff_split_b {k k₁ kp b ηs d ε ξ₁ ζ₁ σ B γ C c0 : ℝ} {E : Set ℝ}
    {U U1 : ℝ → ℝ} {Lp Lm : ℂ → ℂ}
    (h : AffSol k k₁ kp b ηs d ε E U U1)
    (W : WHData k b kp ξ₁ ζ₁ σ B Lp Lm) (hk : k₁ ≤ k) (hηs : ηs ≤ -1)
    (hγ : 0 < γ) (hσγ : σ ≤ γ)
    (ha : ∀ η, 0 ≤ η → |U η| ≤ C * Real.exp (-γ * η) ∧ |U1 η| ≤ C * Real.exp (-γ * η))
    (hw : ∀ η, η ≤ 0 → |U η - (ε * η + c0)| ≤ C * Real.exp (γ * η) ∧
      |U1 η - ε| ≤ C * Real.exp (γ * η)) :
    ∃ c : ℝ, ∀ η, U η = c * (UcF k b kp σ Lp η).re
      + (UcG k b kp 0 (σ / 2) (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))
          (gqP (qU k b ξ₁) ζ₁ Lp Lm (sfF ηs (affG1 k k₁ U) (affG2 k k₁ d U))) η).re := by
  have e : b * 1 ^ 2 = b := by ring
  have := AffSol.stiff_split (m := b) (w := 1) (by rw [e]; exact h) (by rw [e]; exact W)
    hk hηs hγ hσγ ha hw
  rw [e] at this
  exact this

end LatticeFracture

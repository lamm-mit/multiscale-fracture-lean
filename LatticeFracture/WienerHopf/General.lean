/-
# The steady lattice crack with any number of radiated waves

`GenCrack`: a steady crack profile that, up to exponentially small terms, is a finite sum of
waves `∑ B_j cos(ζ_j η - ψ_j)` ahead of the tip and `ε η + c₀ + ∑ A_j cos(ξ_j η + φ_j)`
behind it.  With `T` the (entire) tip data,

* `(k_p + h) · PaF = P_a · T` and `h · N = -ξ² P_b · T(-ξ)` on `Im ξ > -δ`
  (`GenCrack.fwd_identity`, `GenCrack.bwd_identity`),

where `PaF`, `N` continue `P_a · lap U₊` and `ξ² P_b · lap U₋`, `P_a = ∏ (ξ² - ζ_j²)`,
`P_b = ∏ (ξ² - ξ_j²)`.  Hence on the strip (`GenCrack.key_identity`)

  `h N P_a = -ξ² P_b (k_p + h) PaF(-ξ)`.
-/
import LatticeFracture.WienerHopf.Trig
import LatticeFracture.WienerHopf.LiouvilleGen
import LatticeFracture.WienerHopf.Resistance
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-! ### The tip data are entire -/

theorem window_differentiable {V g : ℝ → ℂ} (hV : Continuous V) (hg : Continuous g) (a b : ℝ) :
    Differentiable ℂ (fun ξ : ℂ => ∫ t in a..b, V t * cexp (I * ξ * g t)) := by
  intro ξ₀
  have hbc : Continuous (fun t : ℝ => ‖V t‖ * (‖g t‖ * Real.exp ((‖ξ₀‖ + 1) * ‖g t‖))) := by
    fun_prop
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b)
    (F := fun (ξ : ℂ) (t : ℝ) => V t * cexp (I * ξ * g t))
    (F' := fun (ξ : ℂ) (t : ℝ) => V t * (I * g t * cexp (I * ξ * g t)))
    (bound := fun t : ℝ => ‖V t‖ * (‖g t‖ * Real.exp ((‖ξ₀‖ + 1) * ‖g t‖)))
    (x₀ := ξ₀) (s := Metric.ball ξ₀ 1) (Metric.ball_mem_nhds ξ₀ one_pos)
    (Eventually.of_forall fun ξ => (hV.mul (by fun_prop)).aestronglyMeasurable)
    ((hV.mul (by fun_prop)).intervalIntegrable _ _)
    (hV.mul (by fun_prop)).aestronglyMeasurable
    ?_ ?_ ?_
  · exact key.2.differentiableAt
  · refine Eventually.of_forall fun t _ ξ hξ => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
    have h1 : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
      have h3 : ‖ξ - ξ₀‖ < 1 := by simpa [dist_eq_norm] using hξ
      have h4 : ‖ξ‖ ≤ ‖ξ₀‖ + ‖ξ - ξ₀‖ := by
        have := norm_add_le ξ₀ (ξ - ξ₀)
        simpa using this
      linarith
    have h2 : ‖cexp (I * ξ * g t)‖ ≤ Real.exp ((‖ξ₀‖ + 1) * ‖g t‖) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    gcongr
  · exact hbc.intervalIntegrable _ _
  · refine Eventually.of_forall fun t _ ξ _ => ?_
    have hc : HasDerivAt (fun z : ℂ => cexp (I * z * g t)) (I * g t * cexp (I * ξ * g t)) ξ := by
      have h := (((hasDerivAt_id ξ).const_mul I).mul_const (g t)).cexp
      refine h.congr_deriv ?_
      simp only [id]
      ring
    exact hc.const_mul (V t)

theorem tipData_differentiable (k m w : ℝ) {V : ℝ → ℂ} (V1 : ℝ → ℂ) (hV : Continuous V) :
    Differentiable ℂ (tipData k m w V V1) := by
  have h1 := window_differentiable hV (g := fun t : ℝ => (t : ℂ) - 1) (by fun_prop) 0 1
  have h2 := window_differentiable hV (g := fun t : ℝ => (t : ℂ) + 1) (by fun_prop) (-1) 0
  have h3 : Differentiable ℂ (fun ξ : ℂ => (m : ℂ) * w ^ 2 * (V1 0 - I * ξ * V 0)) := by fun_prop
  intro ξ
  exact (h3 ξ).sub (((h1 ξ).sub (h2 ξ)).const_mul (k : ℂ))

/-! ### Half-line solutions from a steady crack -/

section

variable {k m kp w : ℝ} {U U1 U2 : ℝ → ℝ}

theorem SteadyLatticeCrack.fwdSol (h : SteadyLatticeCrack k m kp w U U1 U2) :
    HalfLineSolution k m w kp (fwd U) (fwd U1) (fwd U2) where
  deriv s := (h.deriv s).ofReal_comp
  deriv2 s hs := (h.deriv2 s hs.ne').ofReal_comp
  cont1 := Complex.continuous_ofReal.comp h.cont1
  eq s hs := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (h.bonded s hs)
    simp only [fwd]
    push_cast at this
    linear_combination this

theorem SteadyLatticeCrack.bwdSol (h : SteadyLatticeCrack k m kp w U U1 U2) :
    HalfLineSolution k m w 0 (bwd U) (bwd1 U1) (bwd U2) where
  deriv s := by
    have h1 : HasDerivAt (fun s : ℝ => U (-s)) (-U1 (-s)) s := by
      have := HasDerivAt.comp s (h.deriv (-s)) (hasDerivAt_neg s)
      exact this.congr_deriv (by ring)
    have h2 := h1.ofReal_comp
    simp only [bwd1]
    push_cast at h2
    exact h2
  deriv2 s hs := by
    have h1 : HasDerivAt (fun s : ℝ => -U1 (-s)) (U2 (-s)) s := by
      have := (HasDerivAt.comp s (h.deriv2 (-s) (by linarith [neg_neg_of_pos hs] : -s ≠ 0)
        ) (hasDerivAt_neg s)).neg
      exact this.congr_deriv (by ring)
    have h2 := h1.ofReal_comp
    have e : (fun s : ℝ => ((-U1 (-s) : ℝ) : ℂ)) = bwd1 U1 := by
      funext s; simp [bwd1]
    rw [e] at h2
    exact h2
  cont1 := by
    unfold bwd1
    exact (Complex.continuous_ofReal.comp (h.cont1.comp continuous_neg)).neg
  eq s hs := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (h.free (-s) (by linarith))
    have e1 : -(s + 1) = -s - 1 := by ring
    have e2 : -(s - 1) = -s + 1 := by ring
    simp only [bwd, e1, e2]
    push_cast at this
    push_cast
    linear_combination this

end

/-! ### The general steady crack -/

section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The wake behind the tip, reflected to `s ≥ 0`: `-ε s + c₀ + ∑ A_j cos(ξ_j s - φ_j)`. -/
noncomputable def lw (ε c₀ : ℝ) (A ξs φ : ι → ℝ) (s : ℝ) : ℝ := -ε * s + c₀ + trig A ξs φ s

noncomputable def lw1 (ε : ℝ) (A ξs φ : ι → ℝ) (s : ℝ) : ℝ := -ε + trig1 A ξs φ s

/-- A steady lattice crack with waves `∑ B_j cos(ζ_j η - ψ_j)` ahead of the tip and the wake
`ε η + c₀ + ∑ A_j cos(ξ_j η + φ_j)` behind it, both approached exponentially, and the tip
bond at the snapping stretch `r`. -/
structure GenCrack (k m kp w r ε c₀ : ℝ) (A ξs φ : ι → ℝ) (B ζs ψ : κ → ℝ) (C δ : ℝ)
    (U U1 U2 : ℝ → ℝ) : Prop where
  crack : SteadyLatticeCrack k m kp w U U1 U2
  δ_pos : 0 < δ
  ahead : ∀ η, 0 ≤ η → |U η - trig B ζs ψ η| ≤ C * Real.exp (-δ * η) ∧
    |U1 η - trig1 B ζs ψ η| ≤ C * Real.exp (-δ * η)
  behind : ∀ η, η ≤ 0 → |U η - lw ε c₀ A ξs φ (-η)| ≤ C * Real.exp (δ * η) ∧
    |U1 η + lw1 ε A ξs φ (-η)| ≤ C * Real.exp (δ * η)
  tip : U 0 = -r

variable {k m kp w r ε c₀ C δ : ℝ} {A ξs φ : ι → ℝ} {B ζs ψ : κ → ℝ} {U U1 U2 : ℝ → ℝ}

/-- Profile ahead minus its waves. -/
noncomputable def ra (B ζs ψ : κ → ℝ) (U : ℝ → ℝ) (s : ℝ) : ℂ := fwd U s - (trig B ζs ψ s : ℂ)

noncomputable def ra1 (B ζs ψ : κ → ℝ) (U1 : ℝ → ℝ) (s : ℝ) : ℂ :=
  fwd U1 s - (trig1 B ζs ψ s : ℂ)

/-- Reflected profile behind minus the wake. -/
noncomputable def rbg (ε c₀ : ℝ) (A ξs φ : ι → ℝ) (U : ℝ → ℝ) (s : ℝ) : ℂ :=
  bwd U s - (lw ε c₀ A ξs φ s : ℂ)

noncomputable def rbg1 (ε : ℝ) (A ξs φ : ι → ℝ) (U1 : ℝ → ℝ) (s : ℝ) : ℂ :=
  bwd1 U1 s - (lw1 ε A ξs φ s : ℂ)

theorem lw_hasDerivAt (s : ℝ) : HasDerivAt (lw ε c₀ A ξs φ) (lw1 ε A ξs φ s) s := by
  have h := (((hasDerivAt_id s).const_mul (-ε)).add_const c₀).add
    (trig_hasDerivAt (A := A) (ξs := ξs) (φ := φ) s)
  refine h.congr_deriv ?_
  unfold lw1; ring

theorem lw_continuous : Continuous (lw ε c₀ A ξs φ) :=
  continuous_iff_continuousAt.mpr fun s => (lw_hasDerivAt s).continuousAt

theorem lw1_continuous : Continuous (lw1 ε A ξs φ) :=
  continuous_const.add trig1_continuous

theorem GenCrack.C_nonneg (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) : 0 ≤ C := by
  have := (abs_nonneg _).trans (h.ahead 0 le_rfl).1
  simpa using this

theorem GenCrack.ra_bdd (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) :
    ExpBdd (ra B ζs ψ U) C (-δ) ∧ ExpBdd (ra1 B ζs ψ U1) C (-δ) := by
  constructor
  · intro s hs
    have e : ra B ζs ψ U s = ((U s - trig B ζs ψ s : ℝ) : ℂ) := by
      simp only [ra, fwd]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact (h.ahead s hs).1
  · intro s hs
    have e : ra1 B ζs ψ U1 s = ((U1 s - trig1 B ζs ψ s : ℝ) : ℂ) := by
      simp only [ra1, fwd]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact (h.ahead s hs).2

theorem GenCrack.rbg_bdd (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) :
    ExpBdd (rbg ε c₀ A ξs φ U) C (-δ) ∧ ExpBdd (rbg1 ε A ξs φ U1) C (-δ) := by
  constructor
  · intro s hs
    have h1 := (h.behind (-s) (by linarith)).1
    rw [neg_neg] at h1
    have e : rbg ε c₀ A ξs φ U s = ((U (-s) - lw ε c₀ A ξs φ s : ℝ) : ℂ) := by
      simp only [rbg, bwd]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    have e2 : δ * -s = -δ * s := by ring
    rwa [e2] at h1
  · intro s hs
    have h1 := (h.behind (-s) (by linarith)).2
    rw [neg_neg] at h1
    have e : rbg1 ε A ξs φ U1 s = ((-(U1 (-s) + lw1 ε A ξs φ s) : ℝ) : ℂ) := by
      simp only [rbg1, bwd1]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have e2 : δ * -s = -δ * s := by ring
    rwa [e2] at h1

theorem GenCrack.ra_hasDerivAt (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2)
    (s : ℝ) : HasDerivAt (ra B ζs ψ U) (ra1 B ζs ψ U1 s) s :=
  (h.crack.fwdSol.deriv s).sub (trig_hasDerivAt s).ofReal_comp

theorem GenCrack.ra_continuous (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) :
    Continuous (ra B ζs ψ U) :=
  continuous_iff_continuousAt.mpr fun s => (h.ra_hasDerivAt s).continuousAt

theorem GenCrack.ra1_continuous (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) :
    Continuous (ra1 B ζs ψ U1) :=
  h.crack.fwdSol.cont1.sub (Complex.continuous_ofReal.comp trig1_continuous)

theorem GenCrack.rbg_hasDerivAt (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2)
    (s : ℝ) : HasDerivAt (rbg ε c₀ A ξs φ U) (rbg1 ε A ξs φ U1 s) s :=
  (h.crack.bwdSol.deriv s).sub (lw_hasDerivAt s).ofReal_comp

theorem GenCrack.rbg_continuous (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) :
    Continuous (rbg ε c₀ A ξs φ U) :=
  continuous_iff_continuousAt.mpr fun s => (h.rbg_hasDerivAt s).continuousAt

theorem GenCrack.rbg1_continuous (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) :
    Continuous (rbg1 ε A ξs φ U1) :=
  h.crack.bwdSol.cont1.sub (Complex.continuous_ofReal.comp lw1_continuous)

/-- The profile ahead and its derivative are bounded. -/
theorem GenCrack.fwd_expBdd (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) :
    ∃ K : ℝ, ExpBdd (fwd U) K 0 ∧ ExpBdd (fwd U1) K 0 := by
  have hC := h.C_nonneg
  have hδ := h.δ_pos
  have hS1 : 0 ≤ ∑ j, |B j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hS2 : 0 ≤ ∑ j, |B j * ζs j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨C + ∑ j, |B j| + ∑ j, |B j * ζs j|, ?_, ?_⟩
  · intro s hs
    simp only [fwd, Complex.norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]
    have h1 := (h.ahead s hs).1
    have h2 := abs_trig_le (A := B) (ξs := ζs) (φ := ψ) s
    have h3 : Real.exp (-δ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h4 : |U s| ≤ |U s - trig B ζs ψ s| + |trig B ζs ψ s| := by
      have := abs_add_le (U s - trig B ζs ψ s) (trig B ζs ψ s)
      simpa using this
    have h5 : C * Real.exp (-δ * s) ≤ C := by nlinarith
    linarith
  · intro s hs
    simp only [fwd, Complex.norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]
    have h1 := (h.ahead s hs).2
    have h2 := abs_trig1_le (A := B) (ξs := ζs) (φ := ψ) s
    have h3 : Real.exp (-δ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h4 : |U1 s| ≤ |U1 s - trig1 B ζs ψ s| + |trig1 B ζs ψ s| := by
      have := abs_add_le (U1 s - trig1 B ζs ψ s) (trig1 B ζs ψ s)
      simpa using this
    have h5 : C * Real.exp (-δ * s) ≤ C := by nlinarith
    linarith

theorem abs_lw_le (s : ℝ) (hs : 0 ≤ s) :
    |lw ε c₀ A ξs φ s| ≤ (|c₀| + ∑ j, |A j|) + |ε| * s := by
  unfold lw
  have h1 := abs_trig_le (A := A) (ξs := ξs) (φ := φ) s
  have h2 : |-ε * s| = |ε| * s := by rw [abs_mul, abs_neg, abs_of_nonneg hs]
  have h3 := abs_add_le (-ε * s + c₀) (trig A ξs φ s)
  have h4 := abs_add_le (-ε * s) c₀
  linarith

theorem abs_lw1_le (s : ℝ) : |lw1 ε A ξs φ s| ≤ |ε| + ∑ j, |A j * ξs j| := by
  unfold lw1
  have h1 := abs_trig1_le (A := A) (ξs := ξs) (φ := φ) s
  have h3 := abs_add_le (-ε) (trig1 A ξs φ s)
  rw [abs_neg] at h3
  linarith

/-- The profile behind grows at most linearly. -/
theorem GenCrack.bwd_expBdd (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) {a : ℝ}
    (ha : 0 < a) : ∃ K : ℝ, ExpBdd (bwd U) K a ∧ ExpBdd (bwd1 U1) K a := by
  have hC := h.C_nonneg
  have hδ := h.δ_pos
  have hS1 : 0 ≤ ∑ j, |A j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hS2 : 0 ≤ ∑ j, |A j * ξs j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hB0 : ∀ s : ℝ, 0 ≤ s → ‖bwd U s‖
      ≤ (C + |c₀| + ∑ j, |A j| + |ε| + ∑ j, |A j * ξs j|) + |ε| * s := by
    intro s hs
    simp only [bwd, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (h.behind (-s) (by linarith)).1
    rw [neg_neg] at h1
    have h2 := abs_lw_le (ε := ε) (c₀ := c₀) (A := A) (ξs := ξs) (φ := φ) s hs
    have h3 : Real.exp (δ * -s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h4 : |U (-s)| ≤ |U (-s) - lw ε c₀ A ξs φ s| + |lw ε c₀ A ξs φ s| := by
      have := abs_add_le (U (-s) - lw ε c₀ A ξs φ s) (lw ε c₀ A ξs φ s)
      simpa using this
    have h5 : C * Real.exp (δ * -s) ≤ C := by nlinarith
    linarith [abs_nonneg ε]
  have hB1 : ∀ s : ℝ, 0 ≤ s → ‖bwd1 U1 s‖
      ≤ (C + |c₀| + ∑ j, |A j| + |ε| + ∑ j, |A j * ξs j|) + |ε| * s := by
    intro s hs
    simp only [bwd1, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (h.behind (-s) (by linarith)).2
    rw [neg_neg] at h1
    have h2 := abs_lw1_le (ε := ε) (A := A) (ξs := ξs) (φ := φ) s
    have h3 : Real.exp (δ * -s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h4 : |U1 (-s)| ≤ |U1 (-s) + lw1 ε A ξs φ s| + |lw1 ε A ξs φ s| := by
      have := abs_sub (U1 (-s) + lw1 ε A ξs φ s) (lw1 ε A ξs φ s)
      simpa using this
    have h5 : C * Real.exp (δ * -s) ≤ C := by nlinarith
    have h6 : 0 ≤ |ε| * s := by positivity
    linarith [abs_nonneg c₀]
  exact ⟨_, expBdd_of_linear ha (abs_nonneg ε) hB0, expBdd_of_linear ha (abs_nonneg ε) hB1⟩

/-- Transformed equation ahead of the tip, `Im ξ > 0`. -/
theorem GenCrack.fwd_eq (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) {ξ : ℂ}
    (hξ : 0 < ξ.im) :
    (kp + hsym k m w ξ) * lap (fwd U) ξ = tipData k m w (fwd U) (fwd U1) ξ := by
  obtain ⟨K, hK, hK1⟩ := h.fwd_expBdd
  exact lap_symbol h.crack.fwdSol hK hK1 hξ

/-- Transformed equation behind the tip, `Im ξ > 0`. -/
theorem GenCrack.bwd_eq (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) {ξ : ℂ}
    (hξ : 0 < ξ.im) :
    hsym k m w ξ * lap (bwd U) ξ = -tipData k m w (fwd U) (fwd U1) (-ξ) := by
  obtain ⟨K, hK, hK1⟩ := h.bwd_expBdd (half_pos hξ)
  have := lap_symbol h.crack.bwdSol hK hK1 (by linarith : ξ.im / 2 < ξ.im)
  rw [← tipData_bwd]
  simpa using this

/-- `P_a` times the transform ahead, continued to `Im ξ > -δ`. -/
noncomputable def PaF (B ζs ψ : κ → ℝ) (U : ℝ → ℝ) (ξ : ℂ) : ℂ :=
  trigPoly B ζs ψ ξ + polyP ζs ξ * lap (ra B ζs ψ U) ξ

/-- `ξ² P_b` times the transform behind, continued to `Im ξ > -δ`. -/
noncomputable def Ngen (ε c₀ : ℝ) (A ξs φ : ι → ℝ) (U : ℝ → ℝ) (ξ : ℂ) : ℂ :=
  ε * polyP ξs ξ + I * c₀ * ξ * polyP ξs ξ + ξ ^ 2 * trigPoly A ξs φ ξ
    + ξ ^ 2 * polyP ξs ξ * lap (rbg ε c₀ A ξs φ U) ξ

theorem trig_integrable (A ξs φ : ι → ℝ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    IntegrableOn (fun s : ℝ => (fun s : ℝ => (trig A ξs φ s : ℂ)) s * cexp (I * ξ * s)) (Ioi 0) := by
  have hb : ExpBdd (fun s : ℝ => (trig A ξs φ s : ℂ)) (∑ j, |A j|) 0 := by
    intro s _
    rw [Complex.norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]
    exact abs_trig_le s
  exact lap_integrableOn (Complex.continuous_ofReal.comp trig_continuous) hb hξ

theorem GenCrack.PaF_eq (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) {ξ : ℂ}
    (hξ : 0 < ξ.im) : PaF B ζs ψ U ξ = polyP ζs ξ * lap (fwd U) ξ := by
  have i0 := trig_integrable B ζs ψ hξ
  have i1 := lap_integrableOn h.ra_continuous h.ra_bdd.1 (by linarith [h.δ_pos] : -δ < ξ.im)
  have split : lap (fwd U) ξ
      = lap (fun s => (trig B ζs ψ s : ℂ)) ξ + lap (ra B ζs ψ U) ξ := by
    unfold lap
    rw [← integral_add i0 i1]
    congr 1
    funext s
    simp only [ra]
    ring
  rw [split, mul_add, trig_lap B ζs ψ hξ]
  rfl

theorem GenCrack.Ngen_eq (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) {ξ : ℂ}
    (hξ : 0 < ξ.im) : Ngen ε c₀ A ξs φ U ξ = ξ ^ 2 * polyP ξs ξ * lap (bwd U) ξ := by
  have ha : 0 < ξ.im / 2 := half_pos hξ
  have i0 := trig_integrable A ξs φ hξ
  have i1 := lap_integrableOn h.rbg_continuous h.rbg_bdd.1 (by linarith [h.δ_pos] : -δ < ξ.im)
  have bl : ExpBdd (fun s : ℝ => ((-ε * s + c₀ : ℝ) : ℂ)) (|(|c₀|)| + |ε| / (ξ.im / 2))
      (ξ.im / 2) := by
    refine expBdd_real ha (abs_nonneg ε) fun s hs => ?_
    have h2 : |-ε * s| = |ε| * s := by rw [abs_mul, abs_neg, abs_of_nonneg hs]
    have h4 := abs_add_le (-ε * s) c₀
    linarith
  have i2 : IntegrableOn (fun s : ℝ => (fun s : ℝ => ((-ε * s + c₀ : ℝ) : ℂ)) s
      * cexp (I * ξ * s)) (Ioi 0) :=
    lap_integrableOn (Complex.continuous_ofReal.comp (by fun_prop)) bl
      (by linarith : ξ.im / 2 < ξ.im)
  have split : lap (bwd U) ξ
      = lap (fun s => ((-ε * s + c₀ : ℝ) : ℂ)) ξ + lap (fun s => (trig A ξs φ s : ℂ)) ξ
        + lap (rbg ε c₀ A ξs φ U) ξ := by
    unfold lap
    have i20 : IntegrableOn (fun s : ℝ => (fun s : ℝ => ((-ε * s + c₀ : ℝ) : ℂ)) s
        * cexp (I * ξ * s) + (fun s : ℝ => (trig A ξs φ s : ℂ)) s * cexp (I * ξ * s)) (Ioi 0) :=
      i2.add i0
    rw [← integral_add i2 i0, ← integral_add i20 i1]
    congr 1
    funext s
    simp only [rbg, lw, Pi.add_apply]
    push_cast
    ring
  have e1 := linear_lap ε c₀ hξ
  have e2 := trig_lap A ξs φ hξ
  rw [split]
  unfold Ngen
  linear_combination (-(polyP ξs ξ)) * e1 - ξ ^ 2 * e2

theorem GenCrack.PaF_differentiableAt (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2)
    {ξ : ℂ} (hξ : -δ < ξ.im) : DifferentiableAt ℂ (PaF B ζs ψ U) ξ :=
  (trigPoly_differentiable B ζs ψ ξ).add
    ((polyP_differentiable ζs ξ).mul (lap_differentiableAt h.ra_continuous h.ra_bdd.1 hξ))

theorem GenCrack.Ngen_differentiableAt
    (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) {ξ : ℂ} (hξ : -δ < ξ.im) :
    DifferentiableAt ℂ (Ngen ε c₀ A ξs φ U) ξ := by
  have hP := polyP_differentiable ξs ξ
  have hT := trigPoly_differentiable A ξs φ ξ
  have hL := lap_differentiableAt h.rbg_continuous h.rbg_bdd.1 hξ
  have hid : DifferentiableAt ℂ (fun ξ : ℂ => ξ) ξ := differentiableAt_id
  have h1 : DifferentiableAt ℂ (fun ξ : ℂ => (ε : ℂ) * polyP ξs ξ) ξ := hP.const_mul _
  have h2 : DifferentiableAt ℂ (fun ξ : ℂ => I * c₀ * ξ * polyP ξs ξ) ξ :=
    (hid.const_mul (I * c₀)).mul hP
  have h3 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 * trigPoly A ξs φ ξ) ξ := (hid.pow 2).mul hT
  have h4 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 * polyP ξs ξ * lap (rbg ε c₀ A ξs φ U) ξ) ξ :=
    ((hid.pow 2).mul hP).mul hL
  exact ((h1.add h2).add h3).add h4

/-- The half-plane `Im ξ > -δ`. -/
def upperHalf (δ : ℝ) : Set ℂ := {ξ : ℂ | -δ < ξ.im}

theorem isOpen_upperHalf (δ : ℝ) : IsOpen (upperHalf δ) :=
  isOpen_lt continuous_const Complex.continuous_im

theorem isPreconnected_upperHalf (δ : ℝ) : IsPreconnected (upperHalf δ) :=
  (convex_halfSpace_im_gt (-δ)).isPreconnected

theorem I_mem_nhds_pos : {ξ : ℂ | 0 < ξ.im} ∈ 𝓝 I :=
  (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp)

/-- The equation ahead of the tip, continued to `Im ξ > -δ`. -/
theorem GenCrack.fwd_identity (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) {ξ : ℂ}
    (hξ : -δ < ξ.im) :
    (kp + hsym k m w ξ) * PaF B ζs ψ U ξ = polyP ζs ξ * tipData k m w (fwd U) (fwd U1) ξ := by
  have hδ := h.δ_pos
  have hT := tipData_differentiable k m w (fwd U1) h.crack.fwdSol.cont
  have hf : DifferentiableOn ℂ (fun ξ => (kp + hsym k m w ξ) * PaF B ζs ψ U ξ) (upperHalf δ) :=
    fun z hz => (((differentiableAt_const _).add (hsym_differentiable k m w z)).mul
      (h.PaF_differentiableAt hz)).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun ξ => polyP ζs ξ * tipData k m w (fwd U) (fwd U1) ξ)
      (upperHalf δ) :=
    fun z _ => ((polyP_differentiable ζs z).mul (hT z)).differentiableWithinAt
  have hI : I ∈ upperHalf δ := by
    show -δ < I.im
    rw [Complex.I_im]; linarith
  have hev : (fun ξ => (kp + hsym k m w ξ) * PaF B ζs ψ U ξ) =ᶠ[𝓝 I]
      fun ξ => polyP ζs ξ * tipData k m w (fwd U) (fwd U1) ξ := by
    filter_upwards [I_mem_nhds_pos] with z hz
    have hz' : 0 < z.im := hz
    show (kp + hsym k m w z) * PaF B ζs ψ U z = _
    rw [h.PaF_eq hz']
    linear_combination (polyP ζs z) * h.fwd_eq hz'
  exact (hf.analyticOnNhd (isOpen_upperHalf δ)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (isOpen_upperHalf δ)) (isPreconnected_upperHalf δ) hI hev hξ

/-- The equation behind the tip, continued to `Im ξ > -δ`. -/
theorem GenCrack.bwd_identity (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) {ξ : ℂ}
    (hξ : -δ < ξ.im) :
    hsym k m w ξ * Ngen ε c₀ A ξs φ U ξ
      = -(ξ ^ 2 * polyP ξs ξ * tipData k m w (fwd U) (fwd U1) (-ξ)) := by
  have hδ := h.δ_pos
  have hT := tipData_differentiable k m w (fwd U1) h.crack.fwdSol.cont
  have hf : DifferentiableOn ℂ (fun ξ => hsym k m w ξ * Ngen ε c₀ A ξs φ U ξ) (upperHalf δ) :=
    fun z hz => ((hsym_differentiable k m w z).mul
      (h.Ngen_differentiableAt hz)).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun ξ => -(ξ ^ 2 * polyP ξs ξ
      * tipData k m w (fwd U) (fwd U1) (-ξ))) (upperHalf δ) := by
    intro z _
    have h1 : DifferentiableAt ℂ (fun ξ : ℂ => tipData k m w (fwd U) (fwd U1) (-ξ)) z :=
      DifferentiableAt.comp (g := tipData k m w (fwd U) (fwd U1)) (f := fun ξ : ℂ => -ξ) z
        (hT (-z)) differentiable_neg.differentiableAt
    have hid : DifferentiableAt ℂ (fun ξ : ℂ => ξ) z := differentiableAt_id
    exact ((((hid.pow 2).mul (polyP_differentiable ξs z)).mul h1).neg).differentiableWithinAt
  have hI : I ∈ upperHalf δ := by
    show -δ < I.im
    rw [Complex.I_im]; linarith
  have hev : (fun ξ => hsym k m w ξ * Ngen ε c₀ A ξs φ U ξ) =ᶠ[𝓝 I]
      fun ξ => -(ξ ^ 2 * polyP ξs ξ * tipData k m w (fwd U) (fwd U1) (-ξ)) := by
    filter_upwards [I_mem_nhds_pos] with z hz
    have hz' : 0 < z.im := hz
    show hsym k m w z * Ngen ε c₀ A ξs φ U z = _
    rw [h.Ngen_eq hz']
    linear_combination (z ^ 2 * polyP ξs z) * h.bwd_eq hz'
  exact (hf.analyticOnNhd (isOpen_upperHalf δ)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (isOpen_upperHalf δ)) (isPreconnected_upperHalf δ) hI hev hξ

/-- **The Wiener–Hopf equation on the strip, general case.** -/
theorem GenCrack.key_identity (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) {ξ : ℂ}
    (hξ : ξ ∈ strip δ) :
    hsym k m w ξ * Ngen ε c₀ A ξs φ U ξ * polyP ζs ξ
      = -(ξ ^ 2 * polyP ξs ξ * ((kp + hsym k m w ξ) * PaF B ζs ψ U (-ξ))) := by
  have i2 := h.bwd_identity (A := A) (ξs := ξs) (φ := φ) (ε := ε) (c₀ := c₀) hξ.1
  have i1 := h.fwd_identity (B := B) (ζs := ζs) (ψ := ψ) (neg_mem_strip hξ).1
  rw [hsym_neg, polyP_neg] at i1
  linear_combination (polyP ζs ξ) * i2 + (ξ ^ 2 * polyP ξs ξ) * i1

end

end LatticeFracture

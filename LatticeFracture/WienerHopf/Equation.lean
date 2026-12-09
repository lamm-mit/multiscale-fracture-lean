/-
# The Wiener–Hopf equation of the steady lattice crack

Hypotheses on the steady solution (`LatticeCrackSolution`): it decays exponentially ahead
of the tip, and behind the tip it approaches exponentially the wake `ε η + c₀ + A cos(ξ₁ η
+ φ)`.  With

* `F₊(ξ) = lap U ξ` (transform of the profile ahead, analytic for `Im ξ > -δ`),
* `G(ξ) = lap (U ∘ neg) ξ` (transform of the profile behind, for `Im ξ > 0`),

the lattice equations ahead of and behind the tip give (`wienerHopf_equation`)

  `h(ξ) G(ξ) = -(k_p + h(ξ)) F₊(-ξ)`   for `0 < Im ξ < δ`.
-/
import LatticeFracture.Atomistic.LatticeCrack
import LatticeFracture.WienerHopf.Transform

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- A steady lattice crack that decays exponentially ahead of the tip and approaches its
wake exponentially behind the tip, with the tip bond at the snapping stretch `r`. -/
structure LatticeCrackSolution (k m kp w r ε c₀ A ξ₁ φ C δ : ℝ) (U U1 U2 : ℝ → ℝ) : Prop where
  crack : SteadyLatticeCrack k m kp w U U1 U2
  δ_pos : 0 < δ
  ahead : ∀ η, 0 ≤ η → |U η| ≤ C * Real.exp (-δ * η) ∧ |U1 η| ≤ C * Real.exp (-δ * η)
  behind : ∀ η, η ≤ 0 → |U η - wakeU ε c₀ A ξ₁ φ η| ≤ C * Real.exp (δ * η) ∧
    |U1 η - wakeU1 ε A ξ₁ φ η| ≤ C * Real.exp (δ * η)
  disp : m * w ^ 2 * ξ₁ ^ 2 = 2 * k * (1 - Real.cos ξ₁)
  ξ₁_ne : ξ₁ ≠ 0
  tip : U 0 = -r

section

variable {k m kp w r ε c₀ A ξ₁ φ C δ : ℝ} {U U1 U2 : ℝ → ℝ}

/-- The profile ahead of the tip, complex valued. -/
def fwd (U : ℝ → ℝ) (s : ℝ) : ℂ := (U s : ℂ)

/-- The profile behind the tip, reflected to the positive half-line. -/
def bwd (U : ℝ → ℝ) (s : ℝ) : ℂ := (U (-s) : ℂ)

/-- Derivative of the reflected profile. -/
def bwd1 (U1 : ℝ → ℝ) (s : ℝ) : ℂ := -(U1 (-s) : ℂ)

theorem LatticeCrackSolution.fwd_solution
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    HalfLineSolution k m w kp (fwd U) (fwd U1) (fwd U2) where
  deriv s := (h.crack.deriv s).ofReal_comp
  deriv2 s hs := (h.crack.deriv2 s hs.ne').ofReal_comp
  cont1 := Complex.continuous_ofReal.comp h.crack.cont1
  eq s hs := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (h.crack.bonded s hs)
    simp only [fwd]
    push_cast at this
    linear_combination this

theorem LatticeCrackSolution.bwd_solution
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    HalfLineSolution k m w 0 (bwd U) (bwd1 U1) (bwd U2) where
  deriv s := by
    have h1 : HasDerivAt (fun s : ℝ => U (-s)) (-U1 (-s)) s := by
      have := HasDerivAt.comp s (h.crack.deriv (-s)) (hasDerivAt_neg s)
      exact this.congr_deriv (by ring)
    have h2 := h1.ofReal_comp
    simp only [bwd1]
    push_cast at h2
    exact h2
  deriv2 s hs := by
    have h1 : HasDerivAt (fun s : ℝ => -U1 (-s)) (U2 (-s)) s := by
      have := (HasDerivAt.comp s (h.crack.deriv2 (-s) (by linarith [neg_neg_of_pos hs] : -s ≠ 0)
        ) (hasDerivAt_neg s)).neg
      exact this.congr_deriv (by ring)
    have h2 := h1.ofReal_comp
    have e : (fun s : ℝ => ((-U1 (-s) : ℝ) : ℂ)) = bwd1 U1 := by
      funext s; simp [bwd1]
    rw [e] at h2
    exact h2
  cont1 := by
    unfold bwd1
    exact (Complex.continuous_ofReal.comp (h.crack.cont1.comp continuous_neg)).neg
  eq s hs := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (h.crack.free (-s) (by linarith))
    have e1 : -(s + 1) = -s - 1 := by ring
    have e2 : -(s - 1) = -s + 1 := by ring
    simp only [bwd, e1, e2]
    push_cast at this
    push_cast
    linear_combination this

theorem LatticeCrackSolution.fwd_bdd
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    ExpBdd (fwd U) C (-δ) ∧ ExpBdd (fwd U1) C (-δ) := by
  constructor
  · intro s hs
    simp only [fwd, Complex.norm_real, Real.norm_eq_abs]
    exact (h.ahead s hs).1
  · intro s hs
    simp only [fwd, Complex.norm_real, Real.norm_eq_abs]
    exact (h.ahead s hs).2

/-- A function bounded by `K + L s` is exponentially bounded at every positive rate. -/
theorem expBdd_of_linear {f : ℝ → ℂ} {K L a : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hf : ∀ s : ℝ, 0 ≤ s → ‖f s‖ ≤ K + L * s) : ExpBdd f (|K| + L / a) a := by
  intro s hs
  have h1 : 1 ≤ Real.exp (a * s) := Real.one_le_exp (by positivity)
  have h2 : a * s ≤ Real.exp (a * s) := by linarith [Real.add_one_le_exp (a * s)]
  have h3 : L * s ≤ L / a * Real.exp (a * s) := by
    have : L / a * (a * s) ≤ L / a * Real.exp (a * s) :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg hL ha.le)
    have e : L / a * (a * s) = L * s := by field_ring
    linarith
  have h4 : K ≤ |K| * Real.exp (a * s) := by
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg K)
    linarith [le_abs_self K]
  calc ‖f s‖ ≤ K + L * s := hf s hs
    _ ≤ |K| * Real.exp (a * s) + L / a * Real.exp (a * s) := by linarith
    _ = (|K| + L / a) * Real.exp (a * s) := by ring

theorem abs_wakeU_le (ε c₀ A ξ φ η : ℝ) : |wakeU ε c₀ A ξ φ η| ≤ |c₀| + |A| + |ε| * |η| := by
  unfold wakeU
  have h1 := Real.abs_cos_le_one (ξ * η + φ)
  calc |ε * η + c₀ + A * Real.cos (ξ * η + φ)|
      ≤ |ε * η + c₀| + |A * Real.cos (ξ * η + φ)| := abs_add_le _ _
    _ ≤ |ε * η| + |c₀| + |A| * |Real.cos (ξ * η + φ)| := by
        rw [abs_mul A]; linarith [abs_add_le (ε * η) c₀]
    _ ≤ |ε| * |η| + |c₀| + |A| * 1 := by
        rw [abs_mul ε]; gcongr
    _ = |c₀| + |A| + |ε| * |η| := by ring

/-- Growth of the profile behind the tip: at most linear. -/
theorem LatticeCrackSolution.bwd_bdd
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, ExpBdd (bwd U) K a ∧ ExpBdd (bwd1 U1) K a := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (h.ahead 0 le_rfl).1
    simpa using this
  have hB0 : ∀ s : ℝ, 0 ≤ s → ‖bwd U s‖ ≤ (C + |c₀| + |A| + |ε| + |A * ξ₁|) + |ε| * s := by
    intro s hs
    simp only [bwd, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (h.behind (-s) (by linarith)).1
    have h2 := abs_wakeU_le ε c₀ A ξ₁ φ (-s)
    have h3 : Real.exp (δ * -s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h.δ_pos])
    have h4 : |U (-s)| ≤ |U (-s) - wakeU ε c₀ A ξ₁ φ (-s)| + |wakeU ε c₀ A ξ₁ φ (-s)| := by
      have := abs_add_le (U (-s) - wakeU ε c₀ A ξ₁ φ (-s)) (wakeU ε c₀ A ξ₁ φ (-s))
      simpa using this
    rw [abs_neg, abs_of_nonneg hs] at h2
    have h5 : C * Real.exp (δ * -s) ≤ C := by nlinarith
    linarith [abs_nonneg ε, abs_nonneg (A * ξ₁)]
  have hB1 : ∀ s : ℝ, 0 ≤ s → ‖bwd1 U1 s‖ ≤ (C + |c₀| + |A| + |ε| + |A * ξ₁|) + |ε| * s := by
    intro s hs
    simp only [bwd1, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (h.behind (-s) (by linarith)).2
    have h2 := wake_velocity_bdd ε A ξ₁ φ (-s)
    have h3 : Real.exp (δ * -s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h.δ_pos])
    have h4 : |U1 (-s)| ≤ |U1 (-s) - wakeU1 ε A ξ₁ φ (-s)| + |wakeU1 ε A ξ₁ φ (-s)| := by
      have := abs_add_le (U1 (-s) - wakeU1 ε A ξ₁ φ (-s)) (wakeU1 ε A ξ₁ φ (-s))
      simpa using this
    have h5 : C * Real.exp (δ * -s) ≤ C := by nlinarith
    have h6 : 0 ≤ |ε| * s := by positivity
    linarith [abs_nonneg c₀, abs_nonneg A]
  exact ⟨_, expBdd_of_linear ha (abs_nonneg ε) hB0, expBdd_of_linear ha (abs_nonneg ε) hB1⟩

/-- Transformed equation ahead of the tip. -/
theorem LatticeCrackSolution.fwd_eq
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {ξ : ℂ} (hξ : -δ < ξ.im) :
    (kp + hsym k m w ξ) * lap (fwd U) ξ = tipData k m w (fwd U) (fwd U1) ξ :=
  lap_symbol h.fwd_solution h.fwd_bdd.1 h.fwd_bdd.2 hξ

/-- Transformed equation behind the tip. -/
theorem LatticeCrackSolution.bwd_eq
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {ξ : ℂ} (hξ : 0 < ξ.im) :
    hsym k m w ξ * lap (bwd U) ξ = tipData k m w (bwd U) (bwd1 U1) ξ := by
  obtain ⟨K, hK, hK1⟩ := h.bwd_bdd (half_pos hξ)
  have := lap_symbol h.bwd_solution hK hK1 (by linarith : ξ.im / 2 < ξ.im)
  simpa using this

/-- The tip data of the reflected profile are those of the profile at `-ξ`, with the
opposite sign. -/
theorem tipData_bwd (k m w : ℝ) (U U1 : ℝ → ℝ) (ξ : ℂ) :
    tipData k m w (bwd U) (bwd1 U1) ξ = -tipData k m w (fwd U) (fwd U1) (-ξ) := by
  have e1 : (∫ t in (0 : ℝ)..1, bwd U t * cexp (I * ξ * (t - 1)))
      = ∫ t in (-1 : ℝ)..0, fwd U t * cexp (I * -ξ * (t + 1)) := by
    have hfun : (fun t : ℝ => bwd U t * cexp (I * ξ * (t - 1)))
        = fun t : ℝ => (fun x : ℝ => fwd U x * cexp (I * -ξ * (x + 1))) (-t) := by
      funext t
      simp only [bwd, fwd]
      congr 2
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_comp_neg (fun x : ℝ => fwd U x * cexp (I * -ξ * (x + 1)))]
    simp
  have e2 : (∫ t in (-1 : ℝ)..0, bwd U t * cexp (I * ξ * (t + 1)))
      = ∫ t in (0 : ℝ)..1, fwd U t * cexp (I * -ξ * (t - 1)) := by
    have hfun : (fun t : ℝ => bwd U t * cexp (I * ξ * (t + 1)))
        = fun t : ℝ => (fun x : ℝ => fwd U x * cexp (I * -ξ * (x - 1))) (-t) := by
      funext t
      simp only [bwd, fwd]
      congr 2
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_comp_neg (fun x : ℝ => fwd U x * cexp (I * -ξ * (x - 1)))]
    simp
  unfold tipData
  rw [e1, e2]
  simp only [bwd, bwd1, fwd, neg_zero]
  ring

/-- **The Wiener–Hopf equation.** -/
theorem LatticeCrackSolution.wienerHopf_equation
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) {ξ : ℂ} (h0 : 0 < ξ.im)
    (h1 : ξ.im < δ) :
    hsym k m w ξ * lap (bwd U) ξ = -((kp + hsym k m w ξ) * lap (fwd U) (-ξ)) := by
  have hneg : -δ < (-ξ).im := by rw [Complex.neg_im]; linarith
  rw [h.bwd_eq h0, tipData_bwd, ← h.fwd_eq hneg, hsym_neg]

end

end LatticeFracture

/-
# Uniqueness of the steady lattice crack

A steady lattice crack (exponential decay ahead of the tip, one-wave wake behind it) whose
tip stretch is zero vanishes identically (`LatticeCrackSolution.eq_zero_of_tip_zero`).  Since
the problem is linear, two steady cracks with the same tip stretch coincide
(`steady_crack_unique`): the profile, and with it the wake, is determined by the speed and
the snapping stretch.

Proof.  For tip stretch zero the Liouville argument of `Resistance` gives `Ψ ≡ 0`, so the
product of the transforms of the profile ahead of and behind the tip vanishes in the upper
half-plane.  By the identity theorem one of the two transforms vanishes identically, so the
profile vanishes on one side of the tip (Fourier inversion), and the advance-delay equation
then forces it to vanish everywhere, one lattice spacing at a time.

Consequence: for weak pinning *every* steady crack is admissible
(`weak_pinning_all_admissible`), not only the constructed one.
-/
import LatticeFracture.WienerHopf.WeakAdmissible

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

section

variable {k m kp w : ℝ} {U U1 U2 : ℝ → ℝ}

theorem SteadyLatticeCrack.U2_zero (h : SteadyLatticeCrack k m kp w U U1 U2) {η : ℝ}
    (hη : η ≠ 0) (hev : ∀ᶠ x in 𝓝 η, U x = 0) : U2 η = 0 := by
  have h1 : ∀ᶠ x in 𝓝 η, U1 x = 0 := by
    filter_upwards [hev.eventually_nhds] with x hx
    have hd : HasDerivAt U 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hx
    exact (h.deriv x).unique hd
  have hd : HasDerivAt U1 0 η := (hasDerivAt_const η (0 : ℝ)).congr_of_eventuallyEq h1
  exact (h.deriv2 η hη).unique hd

/-- If the profile vanishes ahead of the tip, it vanishes everywhere. -/
theorem SteadyLatticeCrack.zero_of_ahead (h : SteadyLatticeCrack k m kp w U U1 U2) (hk : k ≠ 0)
    (h0 : ∀ η, 0 ≤ η → U η = 0) : ∀ η, U η = 0 := by
  have hc : Continuous U := continuous_iff_continuousAt.mpr fun s => (h.deriv s).continuousAt
  have hcl : IsClosed {x | U x = 0} := isClosed_eq hc continuous_const
  have P : ∀ n : ℕ, ∀ η, -(n : ℝ) ≤ η → U η = 0 := by
    intro n
    induction n with
    | zero => intro η hη; exact h0 η (by simpa using hη)
    | succ n ih =>
      have hopen : ∀ t, -((n : ℝ) + 1) < t → U t = 0 := by
        intro t ht
        by_cases htn : -(n : ℝ) ≤ t
        · exact ih t htn
        push Not at htn
        have hη : t + 1 ≠ 0 := by
          intro h1
          have h2 : (n : ℝ) < 1 := by linarith
          have hn : n = 0 := by
            have : n < 1 := by exact_mod_cast h2
            omega
          subst hn
          simp at ht
          linarith
        have hev : ∀ᶠ x in 𝓝 (t + 1), U x = 0 := by
          filter_upwards [Ioi_mem_nhds (show -(n : ℝ) < t + 1 by linarith)] with x hx
          exact ih x (le_of_lt hx)
        have h2 := h.U2_zero hη hev
        have e0 : U (t + 1) = 0 := ih _ (by linarith)
        have e1 : U (t + 1 + 1) = 0 := ih _ (by linarith)
        have e3 : t + 1 - 1 = t := by ring
        have e : k * U t = 0 := by
          rcases lt_or_gt_of_ne hη with hlt | hgt
          · have := h.free _ hlt
            rw [h2, e0, e1, e3] at this
            linarith
          · have := h.bonded _ hgt
            rw [h2, e0, e1, e3] at this
            linarith
        exact (mul_eq_zero.mp e).resolve_left hk
      intro η hη
      have hsub : Ici (-((n : ℝ) + 1)) ⊆ {x | U x = 0} := by
        rw [← closure_Ioi]
        exact hcl.closure_subset_iff.mpr fun t ht => hopen t ht
      push_cast at hη
      exact hsub hη
  intro η
  obtain ⟨n, hn⟩ := exists_nat_ge (-η)
  exact P n η (by linarith)

/-- If the profile vanishes behind the tip, it vanishes everywhere. -/
theorem SteadyLatticeCrack.zero_of_behind (h : SteadyLatticeCrack k m kp w U U1 U2) (hk : k ≠ 0)
    (h0 : ∀ η, η ≤ 0 → U η = 0) : ∀ η, U η = 0 := by
  have hc : Continuous U := continuous_iff_continuousAt.mpr fun s => (h.deriv s).continuousAt
  have hcl : IsClosed {x | U x = 0} := isClosed_eq hc continuous_const
  have P : ∀ n : ℕ, ∀ η, η ≤ (n : ℝ) → U η = 0 := by
    intro n
    induction n with
    | zero => intro η hη; exact h0 η (by simpa using hη)
    | succ n ih =>
      have hopen : ∀ t, t < (n : ℝ) + 1 → U t = 0 := by
        intro t ht
        by_cases htn : t ≤ (n : ℝ)
        · exact ih t htn
        push Not at htn
        have hη : t - 1 ≠ 0 := by
          intro h1
          have h2 : (n : ℝ) < 1 := by linarith
          have hn : n = 0 := by
            have : n < 1 := by exact_mod_cast h2
            omega
          subst hn
          simp at ht
          linarith
        have hev : ∀ᶠ x in 𝓝 (t - 1), U x = 0 := by
          filter_upwards [Iio_mem_nhds (show t - 1 < (n : ℝ) by linarith)] with x hx
          exact ih x (le_of_lt hx)
        have h2 := h.U2_zero hη hev
        have e0 : U (t - 1) = 0 := ih _ (by linarith)
        have e1 : U (t - 1 - 1) = 0 := ih _ (by linarith)
        have e3 : t - 1 + 1 = t := by ring
        have e : k * U t = 0 := by
          rcases lt_or_gt_of_ne hη with hlt | hgt
          · have := h.free _ hlt
            rw [h2, e0, e1, e3] at this
            linarith
          · have := h.bonded _ hgt
            rw [h2, e0, e1, e3] at this
            linarith
        exact (mul_eq_zero.mp e).resolve_left hk
      intro η hη
      have hsub : Iic ((n : ℝ) + 1) ⊆ {x | U x = 0} := by
        rw [← closure_Iio]
        exact hcl.closure_subset_iff.mpr fun t ht => hopen t ht
      push_cast at hη
      exact hsub hη
  intro η
  obtain ⟨n, hn⟩ := exists_nat_ge η
  exact P n η hn

end

/-- A continuous function of exponential type whose one-sided transform vanishes on a
horizontal line vanishes on the half-line. -/
theorem eq_zero_of_lap_line {u : ℝ → ℝ} {C a b : ℝ} (hc : Continuous u)
    (hb : ∀ s, 0 ≤ s → |u s| ≤ C * Real.exp (a * s)) (hab : a < b)
    (hz : ∀ x : ℝ, lap (fun s => (u s : ℂ)) ((x : ℂ) + b * I) = 0) {η : ℝ} (hη : 0 ≤ η) :
    u η = 0 := by
  have hv : ∀ x : ℝ, lap (fun s => ((u s * Real.exp (-b * s) : ℝ) : ℂ)) x = 0 := by
    intro x
    rw [← hz x]
    unfold lap
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have e : cexp (-(b : ℂ) * s) * cexp (I * x * s) = cexp (I * ((x : ℂ) + b * I) * s) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination (-(b : ℂ) * s) * I_mul_I
    simp only
    push_cast
    rw [mul_assoc, e]
  have hvc : Continuous fun s => u s * Real.exp (-b * s) := by fun_prop
  have hvb : ∀ s, 0 ≤ s → |u s * Real.exp (-b * s)| ≤ C * Real.exp (-(b - a) * s) := by
    intro s hs
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |u s| * Real.exp (-b * s) ≤ C * Real.exp (a * s) * Real.exp (-b * s) :=
          mul_le_mul_of_nonneg_right (hb s hs) (Real.exp_pos _).le
      _ = C * Real.exp (-(b - a) * s) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint : Integrable fun x : ℝ =>
      (lap (fun s => ((u s * Real.exp (-b * s) : ℝ) : ℂ)) x).re := by
    simp only [hv, Complex.zero_re]
    exact integrable_zero _ _ _
  have key := even_ext_inversion hvc (sub_pos.mpr hab) hvb hint hη
  simp only [hv, Complex.zero_re, mul_zero, zero_mul, integral_zero] at key
  exact (mul_eq_zero.mp key).resolve_right (Real.exp_pos _).ne'

section

variable {k m kp w ε c₀ A ξ₁ φ C δ ζ₁ : ℝ} {U U1 U2 : ℝ → ℝ}

/-- **A steady crack with zero tip stretch vanishes.** -/
theorem LatticeCrackSolution.eq_zero_of_tip_zero
    (h : LatticeCrackSolution k m kp w 0 ε c₀ A ξ₁ φ C δ U U1 U2) (hk : k ≠ 0) (hkp : kp ≠ 0)
    (hζ' : kp + 2 * k * (1 - Real.cos ζ₁) - m * w ^ 2 * ζ₁ ^ 2 = 0) : ∀ η, U η = 0 := by
  have hδ := h.δ_pos
  have hcU : Continuous U := continuous_iff_continuousAt.mpr fun s => (h.crack.deriv s).continuousAt
  have hζ : (kp : ℂ) + hsym k m w (ζ₁ : ℂ) = 0 := by
    rw [hsym_ofReal, ← Complex.ofReal_add]
    have e : kp + (2 * k * (1 - Real.cos ζ₁) - m * w ^ 2 * ζ₁ ^ 2) = 0 := by linarith
    rw [e, Complex.ofReal_zero]
  have hζne : (ζ₁ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, hsym_zero, add_zero] at hζ
    exact hkp (by exact_mod_cast hζ)
  obtain ⟨c, hc⟩ := h.Efun_quadratic hkp hζ
  have hres := h.resistance hkp hζ'
  have hF0 := h.fwd_zero
  have hP0 : Psi ε c₀ A ξ₁ φ U 0 = 0 := by
    have hN0 : Nfun ε c₀ A ξ₁ φ U 0 = -(ε : ℂ) * ξ₁ ^ 2 := by
      unfold Nfun wakePoly; ring
    have hP : Psi ε c₀ A ξ₁ φ U 0 = lap (fwd U) 0 * Nfun ε c₀ A ξ₁ φ U 0 := rfl
    rw [hP, hN0]
    have hres' : (k - m * w ^ 2) * ε ^ 2 * ξ₁ ^ 2 = 0 := by rw [hres]; ring
    have hresC : ((k : ℂ) - m * w ^ 2) * ε ^ 2 * ξ₁ ^ 2 = 0 := by exact_mod_cast hres'
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hkp)
    linear_combination (-(ε : ℂ) * ξ₁ ^ 2) * hF0 + hresC
  have hc0 : c = 0 := by
    have h1 := hc 0
    rw [h.Efun_eq hkp hζ (ξ := 0) (by simpa using hδ), hP0] at h1
    have h2 : c * (ζ₁ : ℂ) ^ 2 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 hζne)
  have hprod : ∀ ξ : ℂ, 0 < ξ.im → lap (fwd U) ξ * lap (bwd U) ξ = 0 := by
    intro ξ hξ
    have e1 := hc ξ
    rw [h.Efun_eq hkp hζ (by linarith), hc0, zero_mul] at e1
    unfold Psi at e1
    rw [h.Nfun_eq hξ] at e1
    have hne1 : ξ ≠ 0 := fun h0 => by rw [h0] at hξ; simp at hξ
    have hne2 : ξ ^ 2 - (ξ₁ : ℂ) ^ 2 ≠ 0 := by
      intro h0
      have h3 : (ξ - ξ₁) * (ξ + ξ₁) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp h3 with h1 | h1
      · have := congrArg Complex.im h1
        simp at this
        linarith
      · have := congrArg Complex.im h1
        simp at this
        linarith
    have h4 : (ξ ^ 2 * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) * (lap (fwd U) ξ * lap (bwd U) ξ) = 0 := by
      linear_combination e1
    exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (pow_ne_zero 2 hne1) hne2)
  have hHo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hHc : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (lap (fwd U)) {z : ℂ | 0 < z.im} :=
    DifferentiableOn.analyticOnNhd (fun z hz => by
      have hz' : 0 < z.im := hz
      exact (h.fwd_differentiableAt (by linarith)).differentiableWithinAt) hHo
  have hg : AnalyticOnNhd ℂ (lap (bwd U)) {z : ℂ | 0 < z.im} :=
    DifferentiableOn.analyticOnNhd (fun z hz => by
      have hz' : 0 < z.im := hz
      obtain ⟨K, hK, _⟩ := h.bwd_bdd (half_pos hz')
      exact (lap_differentiableAt h.bwd_solution.cont hK (by linarith)).differentiableWithinAt) hHo
  by_cases hall : ∀ z : ℂ, 0 < z.im → lap (fwd U) z = 0
  · apply h.crack.zero_of_ahead hk
    intro η hη
    refine eq_zero_of_lap_line (u := U) (C := C) (a := -δ) (b := 1) hcU
      (fun s hs => (h.ahead s hs).1) (by linarith) (fun x => ?_) hη
    exact hall _ (by simp)
  · push Not at hall
    obtain ⟨z₀, hz₀, hfz⟩ := hall
    have hgz : ∀ᶠ z in 𝓝 z₀, lap (bwd U) z = 0 := by
      have hcont : ContinuousAt (lap (fwd U)) z₀ := (hf z₀ hz₀).continuousAt
      filter_upwards [hcont.eventually_ne hfz, hHo.mem_nhds hz₀] with z hz hzH
      exact (mul_eq_zero.mp (hprod z hzH)).resolve_left hz
    have hg0 := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hHc hz₀ hgz
    obtain ⟨K, hK, _⟩ := h.bwd_bdd (a := 1 / 2) (by norm_num)
    have hb0 : ∀ s, 0 ≤ s → U (-s) = 0 := fun s hs => by
      refine eq_zero_of_lap_line (u := fun s => U (-s)) (C := K) (a := 1 / 2) (b := 1)
        (hcU.comp continuous_neg) (fun s hs => ?_) (by norm_num) (fun x => ?_) hs
      · have := hK s hs
        simpa [bwd] using this
      · have := hg0 (show ((x : ℂ) + (1 : ℝ) * I) ∈ {z : ℂ | 0 < z.im} by simp)
        have e : bwd U = fun s => ((U (-s) : ℝ) : ℂ) := rfl
        rw [e] at this
        simpa using this
    apply h.crack.zero_of_behind hk
    intro η hη
    have := hb0 (-η) (by linarith)
    simpa using this

end

/-- The difference of two wakes with the same wavenumber is a wake. -/
theorem wake_sub (ε ε' c₀ c₀' A A' ξ φ φ' : ℝ) : ∃ A'' φ'' : ℝ, ∀ s : ℝ,
    wakeU ε c₀ A ξ φ s - wakeU ε' c₀' A' ξ φ' s = wakeU (ε - ε') (c₀ - c₀') A'' ξ φ'' s ∧
    wakeU1 ε A ξ φ s - wakeU1 ε' A' ξ φ' s = wakeU1 (ε - ε') A'' ξ φ'' s := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨A * Real.cos φ - A' * Real.cos φ',
    A * Real.sin φ - A' * Real.sin φ'⟩ := ⟨_, rfl⟩
  have hcos : ‖z‖ * Real.cos (arg z) = A * Real.cos φ - A' * Real.cos φ' := by
    rw [Complex.norm_mul_cos_arg, hz]
  have hsin : ‖z‖ * Real.sin (arg z) = A * Real.sin φ - A' * Real.sin φ' := by
    rw [Complex.norm_mul_sin_arg, hz]
  refine ⟨‖z‖, arg z, fun s => ⟨?_, ?_⟩⟩
  · unfold wakeU
    rw [Real.cos_add, Real.cos_add, Real.cos_add]
    linear_combination (-Real.cos (ξ * s)) * hcos + Real.sin (ξ * s) * hsin
  · unfold wakeU1
    rw [Real.sin_add, Real.sin_add, Real.sin_add]
    linear_combination (ξ * Real.sin (ξ * s)) * hcos + (ξ * Real.cos (ξ * s)) * hsin

section

variable {k m kp w r ε ε' c₀ c₀' A A' ξ₁ φ φ' C C' δ δ' : ℝ} {U U1 U2 V V1 V2 : ℝ → ℝ}

/-- The difference of two steady cracks with the same tip stretch is a steady crack with tip
stretch zero. -/
theorem LatticeCrackSolution.sub
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2)
    (h' : LatticeCrackSolution k m kp w r ε' c₀' A' ξ₁ φ' C' δ' V V1 V2) :
    ∃ A'' φ'' : ℝ, LatticeCrackSolution k m kp w 0 (ε - ε') (c₀ - c₀') A'' ξ₁ φ'' (C + C')
      (min δ δ') (fun η => U η - V η) (fun η => U1 η - V1 η) (fun η => U2 η - V2 η) := by
  obtain ⟨A'', φ'', hw⟩ := wake_sub ε ε' c₀ c₀' A A' ξ₁ φ φ'
  have hC : 0 ≤ C := (abs_nonneg _).trans (by simpa using (h.ahead 0 le_rfl).1)
  have hC' : 0 ≤ C' := (abs_nonneg _).trans (by simpa using (h'.ahead 0 le_rfl).1)
  have hδ := h.δ_pos
  have hδ' := h'.δ_pos
  refine ⟨A'', φ'', ?_⟩
  refine
    { crack :=
        { deriv := fun η => (h.crack.deriv η).sub (h'.crack.deriv η)
          deriv2 := fun η hη => (h.crack.deriv2 η hη).sub (h'.crack.deriv2 η hη)
          cont1 := h.crack.cont1.sub h'.crack.cont1
          free := fun η hη => by
            linear_combination h.crack.free η hη - h'.crack.free η hη
          bonded := fun η hη => by
            linear_combination h.crack.bonded η hη - h'.crack.bonded η hη }
      δ_pos := lt_min hδ hδ'
      ahead := fun η hη => ?_
      behind := fun η hη => ?_
      disp := h.disp
      ξ₁_ne := h.ξ₁_ne
      tip := by simp [h.tip, h'.tip] }
  · have e1 : Real.exp (-δ * η) ≤ Real.exp (-min δ δ' * η) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (min_le_left δ δ') hη
      linarith
    have e2 : Real.exp (-δ' * η) ≤ Real.exp (-min δ δ' * η) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (min_le_right δ δ') hη
      linarith
    have b1 := mul_le_mul_of_nonneg_left e1 hC
    have b2 := mul_le_mul_of_nonneg_left e2 hC'
    constructor
    · have := abs_sub (U η) (V η)
      linarith [(h.ahead η hη).1, (h'.ahead η hη).1]
    · have := abs_sub (U1 η) (V1 η)
      linarith [(h.ahead η hη).2, (h'.ahead η hη).2]
  · have e1 : Real.exp (δ * η) ≤ Real.exp (min δ δ' * η) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_right (min_le_left δ δ') hη
    have e2 : Real.exp (δ' * η) ≤ Real.exp (min δ δ' * η) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_right (min_le_right δ δ') hη
    have b1 := mul_le_mul_of_nonneg_left e1 hC
    have b2 := mul_le_mul_of_nonneg_left e2 hC'
    rw [← (hw η).1, ← (hw η).2]
    constructor
    · have := abs_sub (U η - wakeU ε c₀ A ξ₁ φ η) (V η - wakeU ε' c₀' A' ξ₁ φ' η)
      have e : U η - V η - (wakeU ε c₀ A ξ₁ φ η - wakeU ε' c₀' A' ξ₁ φ' η)
          = (U η - wakeU ε c₀ A ξ₁ φ η) - (V η - wakeU ε' c₀' A' ξ₁ φ' η) := by ring
      rw [e]
      linarith [(h.behind η hη).1, (h'.behind η hη).1]
    · have := abs_sub (U1 η - wakeU1 ε A ξ₁ φ η) (V1 η - wakeU1 ε' A' ξ₁ φ' η)
      have e : U1 η - V1 η - (wakeU1 ε A ξ₁ φ η - wakeU1 ε' A' ξ₁ φ' η)
          = (U1 η - wakeU1 ε A ξ₁ φ η) - (V1 η - wakeU1 ε' A' ξ₁ φ' η) := by ring
      rw [e]
      linarith [(h.behind η hη).2, (h'.behind η hη).2]

/-- Two steady cracks with the same tip stretch and the same wake wavenumber coincide. -/
theorem LatticeCrackSolution.unique {ζ₁ : ℝ}
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2)
    (h' : LatticeCrackSolution k m kp w r ε' c₀' A' ξ₁ φ' C' δ' V V1 V2) (hk : k ≠ 0)
    (hkp : kp ≠ 0) (hζ' : kp + 2 * k * (1 - Real.cos ζ₁) - m * w ^ 2 * ζ₁ ^ 2 = 0) :
    U = V := by
  obtain ⟨A'', φ'', hd⟩ := h.sub h'
  funext η
  have := hd.eq_zero_of_tip_zero hk hkp hζ' η
  linarith

/-- The sign of the wake wavenumber is a convention. -/
theorem LatticeCrackSolution.neg_wavenumber
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    LatticeCrackSolution k m kp w r ε c₀ A (-ξ₁) (-φ) C δ U U1 U2 := by
  have e1 : ∀ s, wakeU ε c₀ A (-ξ₁) (-φ) s = wakeU ε c₀ A ξ₁ φ s := by
    intro s
    unfold wakeU
    rw [show -ξ₁ * s + -φ = -(ξ₁ * s + φ) by ring, Real.cos_neg]
  have e2 : ∀ s, wakeU1 ε A (-ξ₁) (-φ) s = wakeU1 ε A ξ₁ φ s := by
    intro s
    unfold wakeU1
    rw [show -ξ₁ * s + -φ = -(ξ₁ * s + φ) by ring, Real.sin_neg]
    ring
  exact
    { crack := h.crack
      δ_pos := h.δ_pos
      ahead := h.ahead
      behind := fun η hη => by rw [e1, e2]; exact h.behind η hη
      disp := by rw [neg_sq, Real.cos_neg]; exact h.disp
      ξ₁_ne := neg_ne_zero.mpr h.ξ₁_ne
      tip := h.tip }

end

section

variable {k m kp w r ε ε' c₀ c₀' A A' ξ₁ ξ₁' φ φ' C C' δ δ' : ℝ} {U U1 U2 V V1 V2 : ℝ → ℝ}

/-- Every steady crack can be written with the positive wake wavenumber. -/
theorem LatticeCrackSolution.normalize (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2)
    (hhi : m * w ^ 2 < k) (hkp : 0 < kp)
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    ∃ φ₂ : ℝ, LatticeCrackSolution k m kp w r ε c₀ A (freeWavenumber k m w) φ₂ C δ U U1 U2 := by
  obtain ⟨h0, hlt, hfree, hbond, huniq⟩ := wavenumbers_spec hk hlo hhi hkp
  have habs : |ξ₁| = freeWavenumber k m w := by
    apply huniq _ (abs_pos.mpr h.ξ₁_ne)
    rw [sq_abs, Real.cos_abs]
    exact h.disp
  rcases le_or_gt 0 ξ₁ with hpos | hneg
  · rw [abs_of_nonneg hpos] at habs
    exact ⟨φ, habs ▸ h⟩
  · rw [abs_of_neg hneg] at habs
    exact ⟨-φ, habs ▸ h.neg_wavenumber⟩

/-- **Uniqueness of the steady lattice crack.**  For `k/4 ≤ m w² < k` and `k_p > 0`, two
steady cracks (exponential decay ahead, one-wave wake behind) with the same tip stretch have
the same profile. -/
theorem steady_crack_unique (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2) (hhi : m * w ^ 2 < k)
    (hkp : 0 < kp)
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2)
    (h' : LatticeCrackSolution k m kp w r ε' c₀' A' ξ₁' φ' C' δ' V V1 V2) : U = V := by
  obtain ⟨h0, hlt, hfree, hbond, huniq⟩ := wavenumbers_spec hk hlo hhi hkp
  obtain ⟨φ₂, g⟩ := h.normalize hk hlo hhi hkp
  obtain ⟨φ₂', g'⟩ := h'.normalize hk hlo hhi hkp
  exact g.unique g' hk.ne' hkp.ne' (ζ₁ := bondedWavenumber k m kp w) (by linarith)

end

section

variable {k m w : ℝ}

/-- **For weak pinning every steady crack is admissible.**  For `0 < k_p < k_p⁰`, any steady
crack with tip stretch `r ≠ 0` (exponential decay ahead, one-wave wake behind) has all
springs ahead of the tip strictly below the snapping stretch. -/
theorem weak_pinning_all_admissible (hk : 0 < k) (hlo : k / 4 ≤ m * w ^ 2)
    (hhi : m * w ^ 2 < k) :
    ∃ kp₀ : ℝ, 0 < kp₀ ∧ ∀ kp : ℝ, 0 < kp → kp < kp₀ → ∀ r : ℝ, r ≠ 0 →
      ∀ (ε c₀ A ξ₁ φ C δ : ℝ) (U U1 U2 : ℝ → ℝ),
        LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2 → Admissible |r| U := by
  obtain ⟨kp₀, hkp₀, hadm⟩ := steady_crack_admissible (k := k) (m := m) (w := w) hk hlo hhi
  refine ⟨kp₀, hkp₀, fun kp hkp hlt r hr ε c₀ A ξ₁ φ C δ U U1 U2 h => ?_⟩
  obtain ⟨ε', c₀', A', φ', C', δ', V, V1, V2, hV, hA⟩ := hadm kp hkp hlt r hr
  rw [steady_crack_unique hk hlo hhi hkp h hV]
  exact hA

end

end LatticeFracture

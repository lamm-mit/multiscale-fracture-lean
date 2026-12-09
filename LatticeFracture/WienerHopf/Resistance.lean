/-
# The exact resistance of the lattice crack

For a steady crack in the chain (`LatticeCrackSolution`: exponential decay ahead of the tip,
exponential approach to the wake `ε η + c₀ + A cos(ξ₁ η + φ)` behind it, tip bond at the
snapping stretch `r`), and a real zero `ζ₁` of the bonded-chain symbol
`k_p + 2k(1 - cos ζ) - m w² ζ²`,

  `(k - m w²) ε² ξ₁² = k_p r² ζ₁²`   (`LatticeCrackSolution.resistance`),

that is, energy release per bond over bond energy equals `(ζ₁/ξ₁)²`
(`LatticeCrackSolution.resistance_ratio`).

Proof: `Ψ = F₊ · N` (see `Entire.lean`) is even on the strip, so it glues with its
reflection to an entire function `E` of at most quadratic growth, with zeros at `±ζ₁`.
By Liouville, `E(ξ) = c (ξ² - ζ₁²)`.  The limit `ξ = i y → i∞` gives `c = -U(0)² = -r²`;
the value at `ξ = 0`, computed from the long-wave limit of the Wiener–Hopf equation, gives
`k_p E(0) = (k - m w²) ε² ξ₁²`.
-/
import LatticeFracture.WienerHopf.Entire
import LatticeFracture.WienerHopf.Liouville

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Bounds on a transform and on `ξ` times it, uniform in the closed upper half-plane. -/
theorem lap_upper_bdd {f f' : ℝ → ℂ} {C δ : ℝ} (hδ : 0 < δ) (hd : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (hb : ExpBdd f C (-δ)) (hb' : ExpBdd f' C (-δ)) {ξ : ℂ}
    (hξ : 0 ≤ ξ.im) : ‖lap f ξ‖ ≤ C / δ ∧ ‖ξ * lap f ξ‖ ≤ ‖f 0‖ + C / δ := by
  have hlt : -δ < ξ.im := by linarith
  have hC := hb.nonneg
  have hle : C / (ξ.im - -δ) ≤ C / δ := div_le_div_of_nonneg_left hC hδ (by linarith)
  have h1 := (lap_norm_le hb hlt).trans hle
  have h2 := (lap_norm_le hb' hlt).trans hle
  refine ⟨h1, ?_⟩
  have e := lap_deriv hd hf' hb hb' hlt
  have e2 : ‖ξ * lap f ξ‖ = ‖I * ξ * lap f ξ‖ := by
    rw [mul_assoc, norm_mul I, Complex.norm_I, one_mul]
  rw [e2, e]
  calc ‖-f 0 - lap f' ξ‖ ≤ ‖-f 0‖ + ‖lap f' ξ‖ := norm_sub_le _ _
    _ ≤ ‖f 0‖ + C / δ := by rw [norm_neg]; linarith

/-- `y · (lap f)(i y) → f(0)` as `y → ∞`. -/
theorem tendsto_mul_lap_atTop {f f' : ℝ → ℂ} {C a : ℝ} (hd : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (hb : ExpBdd f C a) (hb' : ExpBdd f' C a) :
    Tendsto (fun y : ℝ => (y : ℂ) * lap f ((y : ℂ) * I)) atTop (𝓝 (f 0)) := by
  have him : ∀ y : ℝ, ((y : ℂ) * I).im = y := fun y => by simp
  have hev : (fun y : ℝ => f 0 + lap f' ((y : ℂ) * I))
      =ᶠ[atTop] fun y : ℝ => (y : ℂ) * lap f ((y : ℂ) * I) := by
    filter_upwards [eventually_gt_atTop a] with y hy
    have e := lap_deriv hd hf' hb hb' (ξ := (y : ℂ) * I) (by rw [him]; exact hy)
    linear_combination e - ((y : ℂ) * lap f ((y : ℂ) * I)) * Complex.I_sq
  have h0 : Tendsto (fun y : ℝ => lap f' ((y : ℂ) * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun y : ℝ => C / (y - a)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-a) tendsto_id)
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop a] with y hy
    have := lap_norm_le hb' (ξ := (y : ℂ) * I) (by rw [him]; exact hy)
    rwa [him] at this
  have := (tendsto_const_nhds (x := f 0)).add h0
  rw [add_zero] at this
  exact this.congr' hev

section

variable {k m kp w r ε c₀ A ξ₁ φ C δ ζ₁ : ℝ} {U U1 U2 : ℝ → ℝ}

/-- `Ψ` grows at most quadratically in the closed upper half-plane. -/
theorem LatticeCrackSolution.Psi_bdd
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    ∃ B : ℝ, ∀ ξ : ℂ, 0 ≤ ξ.im → ‖Psi ε c₀ A ξ₁ φ U ξ‖ ≤ B * (1 + ‖ξ‖) ^ 2 := by
  have hδ := h.δ_pos
  have hw : PolyBdd (wakePoly ε c₀ A ξ₁ φ) 3 := by
    have e : wakePoly ε c₀ A ξ₁ φ = fun ξ : ℂ => (-(ε : ℂ) * ξ₁ ^ 2) + (-(I * c₀ * ξ₁ ^ 2)) * ξ
        + ((ε : ℂ) - A * ξ₁ * Real.sin φ) * ξ ^ 2 + (I * c₀ + A * I * Real.cos φ) * ξ ^ 3 := by
      funext ξ; unfold wakePoly; ring
    rw [e]; exact polyBdd_cubic _ _ _ _
  have hp : PolyBdd (fun ξ : ℂ => ξ * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) 3 := by
    have e : (fun ξ : ℂ => ξ * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2))
        = fun ξ : ℂ => 0 + (-(ξ₁ : ℂ) ^ 2) * ξ + 0 * ξ ^ 2 + 1 * ξ ^ 3 := by
      funext ξ; ring
    rw [e]; exact polyBdd_cubic _ _ _ _
  have hr : PolyBdd (fun ξ : ℂ => ξ * lap (rb ε c₀ A ξ₁ φ U) ξ) 0 :=
    ⟨‖rb ε c₀ A ξ₁ φ U 0‖ + C / δ, fun ξ hξ => by
      rw [pow_zero, mul_one]
      exact (lap_upper_bdd hδ h.rb_hasDerivAt h.rb1_continuous h.rb_bdd.1 h.rb_bdd.2 hξ).2⟩
  have hN : PolyBdd (Nfun ε c₀ A ξ₁ φ U) 3 := by
    have e : Nfun ε c₀ A ξ₁ φ U = fun ξ => wakePoly ε c₀ A ξ₁ φ ξ
        + (ξ * (ξ ^ 2 - (ξ₁ : ℂ) ^ 2)) * (ξ * lap (rb ε c₀ A ξ₁ φ U) ξ) := by
      funext ξ; unfold Nfun; ring
    rw [e]; exact hw.add (hp.mul hr)
  obtain ⟨K, hK⟩ := hN
  refine ⟨(C / δ + (‖fwd U 0‖ + C / δ)) * |K|, fun ξ hξ => ?_⟩
  obtain ⟨f1, f2⟩ := lap_upper_bdd hδ h.fwd_solution.deriv h.fwd_solution.cont1
    h.fwd_bdd.1 h.fwd_bdd.2 hξ
  have hX : 0 < 1 + ‖ξ‖ := by positivity
  have hF : (1 + ‖ξ‖) * ‖lap (fwd U) ξ‖ ≤ C / δ + (‖fwd U 0‖ + C / δ) := by
    rw [norm_mul] at f2
    linarith
  have hNb : ‖Nfun ε c₀ A ξ₁ φ U ξ‖ ≤ |K| * (1 + ‖ξ‖) ^ 3 :=
    (hK ξ hξ).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  unfold Psi
  rw [norm_mul]
  calc ‖lap (fwd U) ξ‖ * ‖Nfun ε c₀ A ξ₁ φ U ξ‖
      ≤ ‖lap (fwd U) ξ‖ * (|K| * (1 + ‖ξ‖) ^ 3) :=
        mul_le_mul_of_nonneg_left hNb (norm_nonneg _)
    _ = ((1 + ‖ξ‖) * ‖lap (fwd U) ξ‖) * (|K| * (1 + ‖ξ‖) ^ 2) := by ring
    _ ≤ (C / δ + (‖fwd U 0‖ + C / δ)) * (|K| * (1 + ‖ξ‖) ^ 2) :=
        mul_le_mul_of_nonneg_right hF (by positivity)
    _ = (C / δ + (‖fwd U 0‖ + C / δ)) * |K| * (1 + ‖ξ‖) ^ 2 := by ring

/-- `Ψ` in the upper half-plane, glued with its reflection in the lower half-plane. -/
noncomputable def Efun (ε c₀ A ξ₁ φ : ℝ) (U : ℝ → ℝ) (ξ : ℂ) : ℂ :=
  if 0 ≤ ξ.im then Psi ε c₀ A ξ₁ φ U ξ else Psi ε c₀ A ξ₁ φ U (-ξ)

theorem LatticeCrackSolution.Efun_eq
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hkp : kp ≠ 0)
    (hζ : (kp : ℂ) + hsym k m w (ζ₁ : ℂ) = 0) {ξ : ℂ} (hξ : -δ < ξ.im) :
    Efun ε c₀ A ξ₁ φ U ξ = Psi ε c₀ A ξ₁ φ U ξ := by
  unfold Efun
  split_ifs with h0
  · rfl
  · push_neg at h0
    exact (h.Psi_even hkp hζ ⟨hξ, by linarith [h.δ_pos]⟩).symm

/-- The glued function is entire. -/
theorem LatticeCrackSolution.Efun_differentiable
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hkp : kp ≠ 0)
    (hζ : (kp : ℂ) + hsym k m w (ζ₁ : ℂ) = 0) : Differentiable ℂ (Efun ε c₀ A ξ₁ φ U) := by
  intro ξ
  by_cases hξ : -δ < ξ.im
  · have hopen : IsOpen {z : ℂ | -δ < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hev : Efun ε c₀ A ξ₁ φ U =ᶠ[𝓝 ξ] Psi ε c₀ A ξ₁ φ U := by
      filter_upwards [hopen.mem_nhds hξ] with z hz using h.Efun_eq hkp hζ hz
    exact (h.Psi_differentiableAt hξ).congr_of_eventuallyEq hev
  · push_neg at hξ
    have hneg : ξ.im < 0 := by linarith [h.δ_pos]
    have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hev : Efun ε c₀ A ξ₁ φ U =ᶠ[𝓝 ξ] fun z => Psi ε c₀ A ξ₁ φ U (-z) := by
      filter_upwards [hopen.mem_nhds hneg] with z hz
      have hz' : z.im < 0 := hz
      unfold Efun
      rw [if_neg (not_le.mpr hz')]
    have hd : DifferentiableAt ℂ (fun z => Psi ε c₀ A ξ₁ φ U (-z)) ξ :=
      DifferentiableAt.comp (g := Psi ε c₀ A ξ₁ φ U) (f := fun z : ℂ => -z) ξ
        (h.Psi_differentiableAt (by rw [Complex.neg_im]; linarith [h.δ_pos]))
        differentiable_neg.differentiableAt
    exact hd.congr_of_eventuallyEq hev

/-- **Liouville step**: the glued function is `c (ξ² - ζ₁²)`. -/
theorem LatticeCrackSolution.Efun_quadratic
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hkp : kp ≠ 0)
    (hζ : (kp : ℂ) + hsym k m w (ζ₁ : ℂ) = 0) :
    ∃ c : ℂ, ∀ ξ, Efun ε c₀ A ξ₁ φ U ξ = c * (ξ ^ 2 - (ζ₁ : ℂ) ^ 2) := by
  have hδ := h.δ_pos
  obtain ⟨B, hB⟩ := h.Psi_bdd
  have hbd : ∀ ξ, ‖Efun ε c₀ A ξ₁ φ U ξ‖ ≤ B * (1 + ‖ξ‖) ^ 2 := by
    intro ξ
    unfold Efun
    split_ifs with h0
    · exact hB ξ h0
    · push_neg at h0
      have := hB (-ξ) (by rw [Complex.neg_im]; linarith)
      rwa [norm_neg] at this
  have hζne : (ζ₁ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, hsym_zero, add_zero] at hζ
    exact hkp (by exact_mod_cast hζ)
  have hz := h.Psi_zero hkp hζ
  have z1 : Efun ε c₀ A ξ₁ φ U (ζ₁ : ℂ) = 0 := by
    rw [h.Efun_eq hkp hζ (by rw [Complex.ofReal_im]; linarith)]; exact hz.1
  have z2 : Efun ε c₀ A ξ₁ φ U (-(ζ₁ : ℂ)) = 0 := by
    rw [h.Efun_eq hkp hζ (by rw [Complex.neg_im, Complex.ofReal_im]; linarith)]; exact hz.2
  exact quadratic_of_growth (h.Efun_differentiable hkp hζ) hbd hζne z1 z2

/-- Long-wave limit of the Wiener–Hopf equation: `k_p ∫₀^∞ U = -(k - m w²) ε`. -/
theorem LatticeCrackSolution.fwd_zero
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) :
    (kp : ℂ) * lap (fwd U) 0 = -((k : ℂ) - m * w ^ 2) * ε := by
  have hδ := h.δ_pos
  have h0mem : (0 : ℂ) ∈ strip δ := ⟨by simpa using hδ, by simpa using hδ⟩
  have hN0 : Nfun ε c₀ A ξ₁ φ U 0 = -(ε : ℂ) * ξ₁ ^ 2 := by
    unfold Nfun wakePoly; ring
  have hL : Tendsto (fun ξ : ℂ => hsym k m w ξ / ξ ^ 2 * Nfun ε c₀ A ξ₁ φ U ξ) (𝓝[≠] 0)
      (𝓝 (((k : ℂ) - m * w ^ 2) * Nfun ε c₀ A ξ₁ φ U 0)) :=
    (hsym_div_tendsto k m w).mul
      ((h.Nfun_differentiableAt h0mem.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hRd : DifferentiableAt ℂ (fun ξ : ℂ => -((ξ ^ 2 - (ξ₁ : ℂ) ^ 2)
      * (((kp : ℂ) + hsym k m w ξ) * lap (fwd U) (-ξ)))) 0 := by
    have h1 : DifferentiableAt ℂ (fun ξ : ℂ => lap (fwd U) (-ξ)) 0 :=
      DifferentiableAt.comp (g := lap (fwd U)) (f := fun ξ : ℂ => -ξ) 0
        (h.fwd_differentiableAt (neg_mem_strip h0mem).1) differentiable_neg.differentiableAt
    have h2 : DifferentiableAt ℂ (fun ξ : ℂ => ξ ^ 2 - (ξ₁ : ℂ) ^ 2) 0 := by fun_prop
    have h3 : DifferentiableAt ℂ (fun ξ : ℂ => (kp : ℂ) + hsym k m w ξ) 0 :=
      (differentiableAt_const _).add (hsym_differentiable k m w 0)
    exact (h2.mul (h3.mul h1)).neg
  have hR := hRd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  have hev : (fun ξ : ℂ => hsym k m w ξ / ξ ^ 2 * Nfun ε c₀ A ξ₁ φ U ξ) =ᶠ[𝓝[≠] 0]
      fun ξ : ℂ => -((ξ ^ 2 - (ξ₁ : ℂ) ^ 2) * (((kp : ℂ) + hsym k m w ξ) * lap (fwd U) (-ξ))) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((isOpen_strip δ).mem_nhds h0mem)] with ξ hξ hs
    have hne : ξ ≠ 0 := hξ
    have key := h.key_identity hs
    field_simp
    linear_combination key
  have huniq := tendsto_nhds_unique_of_eventuallyEq hL hR hev
  rw [hN0] at huniq
  simp only [hsym_zero, neg_zero, add_zero] at huniq
  have hξne : (ξ₁ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h.ξ₁_ne)
  apply mul_left_cancel₀ hξne
  linear_combination -huniq

/-- **Exact resistance of the lattice crack** (Wiener–Hopf result):
`(k - m w²) ε² ξ₁² = k_p r² ζ₁²`. -/
theorem LatticeCrackSolution.resistance
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hkp : kp ≠ 0)
    (hζ' : kp + 2 * k * (1 - Real.cos ζ₁) - m * w ^ 2 * ζ₁ ^ 2 = 0) :
    (k - m * w ^ 2) * ε ^ 2 * ξ₁ ^ 2 = kp * r ^ 2 * ζ₁ ^ 2 := by
  have hδ := h.δ_pos
  have hζ : (kp : ℂ) + hsym k m w (ζ₁ : ℂ) = 0 := by
    rw [hsym_ofReal, ← Complex.ofReal_add]
    have e : kp + (2 * k * (1 - Real.cos ζ₁) - m * w ^ 2 * ζ₁ ^ 2) = 0 := by linarith
    rw [e, Complex.ofReal_zero]
  obtain ⟨c, hc⟩ := h.Efun_quadratic hkp hζ
  have hE0 : Psi ε c₀ A ξ₁ φ U 0 = -c * (ζ₁ : ℂ) ^ 2 := by
    rw [← h.Efun_eq hkp hζ (ξ := 0) (by simpa using hδ), hc]; ring
  -- the limit at `i∞`
  have hc_val : c = -((r : ℂ) ^ 2) := by
    obtain ⟨K, hK, hK1⟩ := h.bwd_bdd one_pos
    have ha := tendsto_mul_lap_atTop h.fwd_solution.deriv h.fwd_solution.cont1
      h.fwd_bdd.1 h.fwd_bdd.2
    have hb := tendsto_mul_lap_atTop h.bwd_solution.deriv h.bwd_solution.cont1 hK hK1
    have hi : Tendsto (fun y : ℝ => ((y : ℂ))⁻¹) atTop (𝓝 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      rw [Complex.ofReal_zero] at h1
      exact h1.congr fun y => by simp
    have hL := ((((hi.pow 2).const_mul ((ζ₁ : ℂ) ^ 2)).const_add 1).const_mul (-c))
    have hR := ((((hi.pow 2).const_mul ((ξ₁ : ℂ) ^ 2)).const_add 1).mul ha).mul hb
    have hev : (fun y : ℝ => -c * (1 + (ζ₁ : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2)) =ᶠ[atTop]
        fun y : ℝ => (1 + (ξ₁ : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2)
          * ((y : ℂ) * lap (fwd U) ((y : ℂ) * I)) * ((y : ℂ) * lap (bwd U) ((y : ℂ) * I)) := by
      filter_upwards [eventually_gt_atTop 0] with y hy
      have him : ((y : ℂ) * I).im = y := by simp
      have e1 := hc ((y : ℂ) * I)
      rw [h.Efun_eq hkp hζ (by rw [him]; linarith)] at e1
      unfold Psi at e1
      rw [h.Nfun_eq (by rw [him]; exact hy)] at e1
      have hI : ((y : ℂ) * I) ^ 2 = -(y : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
      rw [hI] at e1
      have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have e2 : (y : ℂ) * ((y : ℂ))⁻¹ = 1 := mul_inv_cancel₀ hyne
      have H : -c * ((y : ℂ) ^ 2 + (ζ₁ : ℂ) ^ 2) = ((y : ℂ) ^ 2 + (ξ₁ : ℂ) ^ 2)
          * ((y : ℂ) * lap (fwd U) ((y : ℂ) * I)) * ((y : ℂ) * lap (bwd U) ((y : ℂ) * I)) := by
        linear_combination -e1
      linear_combination ((y : ℂ))⁻¹ ^ 2 * H
        + (c + ((y : ℂ) * lap (fwd U) ((y : ℂ) * I)) * ((y : ℂ) * lap (bwd U) ((y : ℂ) * I)))
          * ((y : ℂ) * ((y : ℂ))⁻¹ + 1) * e2
    have huniq := tendsto_nhds_unique_of_eventuallyEq hL hR hev
    have e0 : fwd U 0 = -(r : ℂ) := by simp [fwd, h.tip]
    have e1 : bwd U 0 = -(r : ℂ) := by simp [bwd, h.tip]
    rw [e0, e1] at huniq
    linear_combination -huniq
  have hF0 := h.fwd_zero
  have hN0 : Nfun ε c₀ A ξ₁ φ U 0 = -(ε : ℂ) * ξ₁ ^ 2 := by
    unfold Nfun wakePoly; ring
  have hP : Psi ε c₀ A ξ₁ φ U 0 = lap (fwd U) 0 * Nfun ε c₀ A ξ₁ φ U 0 := rfl
  rw [hP, hN0, hc_val] at hE0
  have hfin : ((k : ℂ) - m * w ^ 2) * ε ^ 2 * ξ₁ ^ 2 = kp * r ^ 2 * ζ₁ ^ 2 := by
    linear_combination (kp : ℂ) * hE0 + ((ε : ℂ) * ξ₁ ^ 2) * hF0
  exact_mod_cast hfin

/-- **Resistance over bond energy** for the lattice crack: with `G = (k - m w²) ε²/2` the
energy released per bond and `Γ = k_p r²/2` the energy of the snapped bond,
`G = Γ · (ζ₁/ξ₁)²`. -/
theorem LatticeCrackSolution.resistance_ratio
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hkp : kp ≠ 0)
    (hζ' : kp + 2 * k * (1 - Real.cos ζ₁) - m * w ^ 2 * ζ₁ ^ 2 = 0) :
    (k - m * w ^ 2) / 2 * ε ^ 2 = kp / 2 * r ^ 2 * (ζ₁ / ξ₁) ^ 2 := by
  have h1 := h.resistance hkp hζ'
  have hne := h.ξ₁_ne
  field_simp
  linarith

/-- **The radiated wave as a function of the speed.**  The energy carried away by the lattice
wave behind the crack is `Γ ((ζ₁/ξ₁)² - 1)`: the amplitude `A` left open by
`lattice_energy_balance` is determined. -/
theorem LatticeCrackSolution.radiated_wave
    (h : LatticeCrackSolution k m kp w r ε c₀ A ξ₁ φ C δ U U1 U2) (hkp : kp ≠ 0)
    (hζ' : kp + 2 * k * (1 - Real.cos ζ₁) - m * w ^ 2 * ζ₁ ^ 2 = 0) :
    k * A ^ 2 / 2 * (2 * (1 - Real.cos ξ₁) - ξ₁ * Real.sin ξ₁)
      = kp / 2 * r ^ 2 * ((ζ₁ / ξ₁) ^ 2 - 1) := by
  have hδ := h.δ_pos
  have hexp : Tendsto (fun η : ℝ => C * Real.exp (-δ * η)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul C
    rw [mul_zero] at this
    refine this.congr fun η => ?_
    simp only [Function.comp, id, neg_mul]
  have hexp' : Tendsto (fun η : ℝ => C * Real.exp (δ * η)) atBot (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)).const_mul C
    rw [mul_zero] at this
    refine this.congr fun η => ?_
    simp only [Function.comp, id]
  have hU0 : Tendsto U atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop 0] with η hη
    rw [Real.norm_eq_abs]; exact (h.ahead η hη).1
  have hU1 : Tendsto U1 atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop 0] with η hη
    rw [Real.norm_eq_abs]; exact (h.ahead η hη).2
  have hw0 : Tendsto (fun x => U x - wakeU ε c₀ A ξ₁ φ x) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp'
    filter_upwards [eventually_le_atBot 0] with η hη
    rw [Real.norm_eq_abs]; exact (h.behind η hη).1
  have hw1 : Tendsto (fun x => U1 x - wakeU1 ε A ξ₁ φ x) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp'
    filter_upwards [eventually_le_atBot 0] with η hη
    rw [Real.norm_eq_abs]; exact (h.behind η hη).2
  have hb := lattice_energy_balance h.crack hU0 hU1 h.tip h.ξ₁_ne h.disp hw0 hw1
  have hr := h.resistance_ratio hkp hζ'
  linear_combination hr - hb

end

end LatticeFracture

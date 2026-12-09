/-
# The lattice resistance with any number of radiated waves

For a steady crack (`GenCrack`) with waves `ζ_j` (`j ∈ κ`) ahead of the tip and `ξ_j`
(`j ∈ ι`) in the wake, let `Z` be a set of positive reals, each a real zero of the
bonded-chain symbol that is not one of the `ζ_j`, or a real zero of the free-chain symbol
that is not one of the `ξ_j`, with `|Z| = |ι| + |κ|`.  Then (`GenCrack.resistance`)

  `(k - m w²) ε² ∏ ζ_j² ∏ ξ_j² = k_p r² ∏_{z ∈ Z} z²`.

The proof is the one of `Resistance.lean`: `Ψ = PaF · N` is even on the strip, glues to an
entire function of growth order `2|Z|` vanishing at `±z`, hence is `c ∏ (ξ² - z²)`;
`ξ → i∞` gives `c = -r²` and `ξ → 0` gives the left-hand side.
-/
import LatticeFracture.WienerHopf.General

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-! ### Gluing an even function across the real axis -/

/-- `Ψ` in the closed upper half-plane, its reflection below. -/
noncomputable def glue (Ψ : ℂ → ℂ) (ξ : ℂ) : ℂ := if 0 ≤ ξ.im then Ψ ξ else Ψ (-ξ)

theorem glue_eq {Ψ : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hev : ∀ ξ ∈ strip δ, Ψ ξ = Ψ (-ξ)) {ξ : ℂ}
    (hξ : -δ < ξ.im) : glue Ψ ξ = Ψ ξ := by
  unfold glue
  split_ifs with h0
  · rfl
  · exact (hev ξ ⟨hξ, by linarith [not_le.mp h0]⟩).symm

theorem glue_differentiable {Ψ : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ ξ : ℂ, -δ < ξ.im → DifferentiableAt ℂ Ψ ξ) (hev : ∀ ξ ∈ strip δ, Ψ ξ = Ψ (-ξ)) :
    Differentiable ℂ (glue Ψ) := by
  intro ξ
  by_cases hξ : -δ < ξ.im
  · have hopen : IsOpen {z : ℂ | -δ < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hE : glue Ψ =ᶠ[𝓝 ξ] Ψ := by
      filter_upwards [hopen.mem_nhds hξ] with z hz using glue_eq hδ hev hz
    exact (hd ξ hξ).congr_of_eventuallyEq hE
  · have hneg : ξ.im < 0 := by linarith [not_lt.mp hξ]
    have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hE : glue Ψ =ᶠ[𝓝 ξ] fun z => Ψ (-z) := by
      filter_upwards [hopen.mem_nhds hneg] with z hz
      have hz' : z.im < 0 := hz
      unfold glue
      rw [if_neg (not_le.mpr hz')]
    have hd' : DifferentiableAt ℂ (fun z => Ψ (-z)) ξ :=
      DifferentiableAt.comp (g := Ψ) (f := fun z : ℂ => -z) ξ
        (hd (-ξ) (by rw [Complex.neg_im]; linarith)) differentiable_neg.differentiableAt
    exact hd'.congr_of_eventuallyEq hE

theorem glue_bdd {Ψ : ℂ → ℂ} {B : ℝ} {n : ℕ}
    (hB : ∀ ξ : ℂ, 0 ≤ ξ.im → ‖Ψ ξ‖ ≤ B * (1 + ‖ξ‖) ^ n) (ξ : ℂ) :
    ‖glue Ψ ξ‖ ≤ B * (1 + ‖ξ‖) ^ n := by
  unfold glue
  split_ifs with h0
  · exact hB ξ h0
  · have := hB (-ξ) (by rw [Complex.neg_im]; linarith [not_le.mp h0])
    rwa [norm_neg] at this

/-- A transform of an exponentially decaying function with decaying derivative has growth
order `-1` in the closed upper half-plane. -/
theorem lap_zBdd {f f' : ℝ → ℂ} {C δ : ℝ} (hδ : 0 < δ) (hd : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (hb : ExpBdd f C (-δ)) (hb' : ExpBdd f' C (-δ)) : ZBdd (lap f) (-1) := by
  refine ⟨C / δ + (‖f 0‖ + C / δ), fun ξ hξ => ?_⟩
  obtain ⟨f1, f2⟩ := lap_upper_bdd hδ hd hf' hb hb' hξ
  rw [norm_mul] at f2
  have hX := one_add_norm_pos ξ
  rw [zpow_neg_one, le_mul_inv_iff₀ hX]
  linarith

section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {k m kp w r ε c₀ C δ : ℝ} {A ξs φ : ι → ℝ} {B ζs ψ : κ → ℝ} {U U1 U2 : ℝ → ℝ}

/-- Product of the two continued transforms. -/
noncomputable def Psig (B ζs ψ : κ → ℝ) (ε c₀ : ℝ) (A ξs φ : ι → ℝ) (U : ℝ → ℝ) (ξ : ℂ) : ℂ :=
  PaF B ζs ψ U ξ * Ngen ε c₀ A ξs φ U ξ

theorem GenCrack.Psig_differentiableAt
    (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) {ξ : ℂ} (hξ : -δ < ξ.im) :
    DifferentiableAt ℂ (Psig B ζs ψ ε c₀ A ξs φ U) ξ :=
  (h.PaF_differentiableAt hξ).mul (h.Ngen_differentiableAt hξ)

theorem GenCrack.Psig_zBdd (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2) :
    ZBdd (Psig B ζs ψ ε c₀ A ξs φ U) (2 * (Fintype.card κ : ℤ) + 2 * (Fintype.card ι : ℤ)) := by
  have hδ := h.δ_pos
  have la : ZBdd (lap (ra B ζs ψ U)) (-1) :=
    lap_zBdd hδ h.ra_hasDerivAt h.ra1_continuous h.ra_bdd.1 h.ra_bdd.2
  have lb : ZBdd (lap (rbg ε c₀ A ξs φ U)) (-1) :=
    lap_zBdd hδ h.rbg_hasDerivAt h.rbg1_continuous h.rbg_bdd.1 h.rbg_bdd.2
  have hPa := polyP_zBdd ζs
  have hPb := polyP_zBdd ξs
  have hF : ZBdd (PaF B ζs ψ U) (2 * (Fintype.card κ : ℤ) - 1) :=
    ((trigPoly_zBdd B ζs ψ).add ((hPa.mul la).mono (le_of_eq (by ring)))).congr fun ξ => rfl
  have hsq : ZBdd (fun ξ : ℂ => ξ ^ 2) 2 := (zBdd_id.mul zBdd_id).congr fun ξ => by ring
  have t1 : ZBdd (fun ξ : ℂ => (ε : ℂ) * polyP ξs ξ) (2 * (Fintype.card ι : ℤ) + 1) :=
    (hPb.const_mul _).mono (by linarith)
  have t2 : ZBdd (fun ξ : ℂ => I * c₀ * ξ * polyP ξs ξ) (2 * (Fintype.card ι : ℤ) + 1) :=
    ((zBdd_id.const_mul (I * c₀)).mul hPb).mono (le_of_eq (by ring))
  have t3 : ZBdd (fun ξ : ℂ => ξ ^ 2 * trigPoly A ξs φ ξ) (2 * (Fintype.card ι : ℤ) + 1) :=
    (hsq.mul (trigPoly_zBdd A ξs φ)).mono (le_of_eq (by ring))
  have t4 : ZBdd (fun ξ : ℂ => ξ ^ 2 * polyP ξs ξ * lap (rbg ε c₀ A ξs φ U) ξ)
      (2 * (Fintype.card ι : ℤ) + 1) :=
    ((hsq.mul hPb).mul lb).mono (le_of_eq (by ring))
  have hN : ZBdd (Ngen ε c₀ A ξs φ U) (2 * (Fintype.card ι : ℤ) + 1) :=
    (((t1.add t2).add t3).add t4).congr fun ξ => rfl
  exact ((hF.mul hN).mono (le_of_eq (by ring))).congr fun ξ => rfl

/-- `Ψ` is even on the strip. -/
theorem GenCrack.Psig_even (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2)
    (hk : k ≠ m * w ^ 2) (hζ0 : ∀ j, ζs j ≠ 0) :
    ∀ ξ ∈ strip δ, Psig B ζs ψ ε c₀ A ξs φ U ξ = Psig B ζs ψ ε c₀ A ξs φ U (-ξ) := by
  have hδ := h.δ_pos
  have h0mem : (0 : ℂ) ∈ strip δ := ⟨by simpa using hδ, by simpa using hδ⟩
  have hf : DifferentiableOn ℂ (Psig B ζs ψ ε c₀ A ξs φ U) (strip δ) :=
    fun z hz => (h.Psig_differentiableAt hz.1).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun ξ => Psig B ζs ψ ε c₀ A ξs φ U (-ξ)) (strip δ) :=
    fun z hz => (DifferentiableAt.comp (g := Psig B ζs ψ ε c₀ A ξs φ U) (f := fun ξ : ℂ => -ξ) z
      (h.Psig_differentiableAt (neg_mem_strip hz).1)
      differentiable_neg.differentiableAt).differentiableWithinAt
  have hkc : (k : ℂ) - m * w ^ 2 ≠ 0 := by
    have : k - m * w ^ 2 ≠ 0 := sub_ne_zero.mpr hk
    exact_mod_cast this
  have hP0 : polyP ζs 0 ≠ 0 := by
    have := polyP_ne_zero (ξs := ζs) (z := 0) fun j => by
      have := pow_ne_zero 2 (hζ0 j)
      intro h0
      apply this
      rw [← h0]; ring
    rwa [Complex.ofReal_zero] at this
  have e1 : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), hsym k m w ξ / ξ ^ 2 ≠ 0 :=
    (hsym_div_tendsto k m w).eventually_ne hkc
  have e2 : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), polyP ζs ξ ≠ 0 :=
    ((polyP_differentiable ζs 0).continuousAt.eventually_ne hP0).filter_mono nhdsWithin_le_nhds
  have e3 : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ξ ∈ strip δ :=
    nhdsWithin_le_nhds ((isOpen_strip δ).mem_nhds h0mem)
  have hfreq : ∃ᶠ ξ in 𝓝[≠] (0 : ℂ),
      Psig B ζs ψ ε c₀ A ξs φ U ξ = Psig B ζs ψ ε c₀ A ξs φ U (-ξ) := by
    refine Eventually.frequently ?_
    filter_upwards [e1, e2, e3] with ξ h1 h2 h3
    have hh : hsym k m w ξ ≠ 0 := by
      intro h0
      apply h1
      rw [h0, zero_div]
    have k1 := h.key_identity (A := A) (ξs := ξs) (φ := φ) (ε := ε) (c₀ := c₀) (B := B)
      (ζs := ζs) (ψ := ψ) h3
    have k2 := h.key_identity (A := A) (ξs := ξs) (φ := φ) (ε := ε) (c₀ := c₀) (B := B)
      (ζs := ζs) (ψ := ψ) (neg_mem_strip h3)
    simp only [hsym_neg, polyP_neg, neg_sq, neg_neg] at k2
    have : (hsym k m w ξ * polyP ζs ξ) * Psig B ζs ψ ε c₀ A ξs φ U ξ
        = (hsym k m w ξ * polyP ζs ξ) * Psig B ζs ψ ε c₀ A ξs φ U (-ξ) := by
      unfold Psig
      linear_combination (PaF B ζs ψ U ξ) * k1 - (PaF B ζs ψ U (-ξ)) * k2
    exact mul_left_cancel₀ (mul_ne_zero hh h2) this
  exact (hf.analyticOnNhd (isOpen_strip δ)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (isOpen_strip δ)) (isPreconnected_strip δ) h0mem hfreq

/-- `Ψ` vanishes at `±z` for a real zero `z` of the bonded symbol that is not a wavenumber
ahead, and for a real zero of the free symbol that is not a wavenumber of the wake. -/
theorem GenCrack.Psig_zero (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2)
    (hkp : kp ≠ 0) (hk : k ≠ m * w ^ 2) (hζ0 : ∀ j, ζs j ≠ 0) {z : ℝ} (hz : 0 < z)
    (hroot : (kp + 2 * k * (1 - Real.cos z) = m * w ^ 2 * z ^ 2 ∧ ∀ j, z ^ 2 ≠ ζs j ^ 2) ∨
      (2 * k * (1 - Real.cos z) = m * w ^ 2 * z ^ 2 ∧ ∀ j, z ^ 2 ≠ ξs j ^ 2)) :
    Psig B ζs ψ ε c₀ A ξs φ U (z : ℂ) = 0 ∧ Psig B ζs ψ ε c₀ A ξs φ U (-(z : ℂ)) = 0 := by
  have hδ := h.δ_pos
  have hzs : (z : ℂ) ∈ strip δ :=
    ⟨by rw [Complex.ofReal_im]; linarith, by rw [Complex.ofReal_im]; linarith⟩
  have hev := h.Psig_even (A := A) (ξs := ξs) (φ := φ) (ε := ε) (c₀ := c₀) hk hζ0 (z : ℂ) hzs
  have key := h.key_identity (A := A) (ξs := ξs) (φ := φ) (ε := ε) (c₀ := c₀) (B := B)
    (ζs := ζs) (ψ := ψ) hzs
  have hkpc : (kp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkp
  have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  rcases hroot with ⟨hb, hne⟩ | ⟨hh, hne⟩
  · have hζ : (kp : ℂ) + hsym k m w (z : ℂ) = 0 := by
      rw [hsym_ofReal, ← Complex.ofReal_add]
      have e : kp + (2 * k * (1 - Real.cos z) - m * w ^ 2 * z ^ 2) = 0 := by linarith
      rw [e, Complex.ofReal_zero]
    have hhne : hsym k m w (z : ℂ) ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hζ
      exact hkpc hζ
    have hPa := polyP_ne_zero hne
    rw [hζ] at key
    have hN : Ngen ε c₀ A ξs φ U (z : ℂ) = 0 := by
      have : (hsym k m w (z : ℂ) * polyP ζs (z : ℂ)) * Ngen ε c₀ A ξs φ U (z : ℂ) = 0 := by
        linear_combination key
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hhne hPa)
    have h1 : Psig B ζs ψ ε c₀ A ξs φ U (z : ℂ) = 0 := by
      unfold Psig; rw [hN, mul_zero]
    exact ⟨h1, by rw [← hev]; exact h1⟩
  · have hh0 : hsym k m w (z : ℂ) = 0 := by
      rw [hsym_ofReal]
      have e : 2 * k * (1 - Real.cos z) - m * w ^ 2 * z ^ 2 = 0 := by linarith
      rw [e, Complex.ofReal_zero]
    have hPb := polyP_ne_zero hne
    rw [hh0] at key
    have hF : PaF B ζs ψ U (-(z : ℂ)) = 0 := by
      have : ((z : ℂ) ^ 2 * polyP ξs (z : ℂ) * (kp : ℂ)) * PaF B ζs ψ U (-(z : ℂ)) = 0 := by
        linear_combination key
      exact (mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hzc) hPb) hkpc)
    have h1 : Psig B ζs ψ ε c₀ A ξs φ U (-(z : ℂ)) = 0 := by
      unfold Psig; rw [hF, zero_mul]
    exact ⟨by rw [hev]; exact h1, h1⟩

/-- Value of the tip data at `ξ = 0`, from the long-wave limit behind the tip. -/
theorem GenCrack.tipData_zero (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2)
    (hξ0 : ∀ j, ξs j ≠ 0) :
    tipData k m w (fwd U) (fwd U1) 0 = -((k : ℂ) - m * w ^ 2) * ε := by
  have hδ := h.δ_pos
  have h0 : (0 : ℂ) ∈ upperHalf δ := by
    show -δ < (0 : ℂ).im
    simpa using hδ
  have hT := tipData_differentiable k m w (fwd U1) h.crack.fwdSol.cont
  have hN0 : Ngen ε c₀ A ξs φ U 0 = ε * polyP ξs 0 := by
    unfold Ngen; ring
  have hP0 : polyP ξs 0 ≠ 0 := by
    have := polyP_ne_zero (ξs := ξs) (z := 0) fun j => by
      have := pow_ne_zero 2 (hξ0 j)
      intro h0
      apply this
      rw [← h0]; ring
    rwa [Complex.ofReal_zero] at this
  have hL : Tendsto (fun ξ : ℂ => hsym k m w ξ / ξ ^ 2 * Ngen ε c₀ A ξs φ U ξ) (𝓝[≠] 0)
      (𝓝 (((k : ℂ) - m * w ^ 2) * Ngen ε c₀ A ξs φ U 0)) :=
    (hsym_div_tendsto k m w).mul
      ((h.Ngen_differentiableAt (show -δ < (0 : ℂ).im from h0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hRd : DifferentiableAt ℂ (fun ξ : ℂ => -(polyP ξs ξ
      * tipData k m w (fwd U) (fwd U1) (-ξ))) 0 := by
    have h1 : DifferentiableAt ℂ (fun ξ : ℂ => tipData k m w (fwd U) (fwd U1) (-ξ)) 0 :=
      DifferentiableAt.comp (g := tipData k m w (fwd U) (fwd U1)) (f := fun ξ : ℂ => -ξ) 0
        (hT (-0)) differentiable_neg.differentiableAt
    exact ((polyP_differentiable ξs 0).mul h1).neg
  have hR := hRd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  have hev : (fun ξ : ℂ => hsym k m w ξ / ξ ^ 2 * Ngen ε c₀ A ξs φ U ξ) =ᶠ[𝓝[≠] 0]
      fun ξ : ℂ => -(polyP ξs ξ * tipData k m w (fwd U) (fwd U1) (-ξ)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((isOpen_upperHalf δ).mem_nhds h0)] with ξ hξ hs
    have hne : ξ ≠ 0 := hξ
    have key := h.bwd_identity (A := A) (ξs := ξs) (φ := φ) (ε := ε) (c₀ := c₀) hs
    field_simp
    linear_combination key
  have huniq := tendsto_nhds_unique_of_eventuallyEq hL hR hev
  rw [hN0] at huniq
  simp only [neg_zero] at huniq
  apply mul_left_cancel₀ hP0
  linear_combination huniq

/-- **The lattice resistance with any number of radiated waves.** -/
theorem GenCrack.resistance (h : GenCrack k m kp w r ε c₀ A ξs φ B ζs ψ C δ U U1 U2)
    (hkp : kp ≠ 0) (hk : k ≠ m * w ^ 2) (hξ0 : ∀ j, ξs j ≠ 0) (hζ0 : ∀ j, ζs j ≠ 0)
    (Z : Finset ℝ) (hcard : Z.card = Fintype.card ι + Fintype.card κ)
    (hZ : ∀ z ∈ Z, 0 < z ∧
      ((kp + 2 * k * (1 - Real.cos z) = m * w ^ 2 * z ^ 2 ∧ ∀ j, z ^ 2 ≠ ζs j ^ 2) ∨
        (2 * k * (1 - Real.cos z) = m * w ^ 2 * z ^ 2 ∧ ∀ j, z ^ 2 ≠ ξs j ^ 2))) :
    (k - m * w ^ 2) * ε ^ 2 * ((∏ j, ζs j ^ 2) * ∏ j, ξs j ^ 2) = kp * r ^ 2 * ∏ z ∈ Z, z ^ 2 := by
  have hδ := h.δ_pos
  have hev := h.Psig_even (A := A) (ξs := ξs) (φ := φ) (ε := ε) (c₀ := c₀) hk hζ0
  -- the glued entire function
  obtain ⟨K, hK⟩ := h.Psig_zBdd (A := A) (ξs := ξs) (φ := φ) (ε := ε) (c₀ := c₀)
  have hKn : ∀ ξ : ℂ, 0 ≤ ξ.im →
      ‖Psig B ζs ψ ε c₀ A ξs φ U ξ‖ ≤ K * (1 + ‖ξ‖) ^ (2 * Z.card) := by
    intro ξ hξ
    have := hK ξ hξ
    have e : (2 * (Fintype.card κ : ℤ) + 2 * (Fintype.card ι : ℤ)) = ((2 * Z.card : ℕ) : ℤ) := by
      rw [hcard]; push_cast; ring
    rwa [e, zpow_natCast] at this
  have hEd : Differentiable ℂ (glue (Psig B ζs ψ ε c₀ A ξs φ U)) :=
    glue_differentiable hδ (fun ξ hξ => h.Psig_differentiableAt hξ) hev
  have hEz : ∀ z ∈ Z, 0 < z ∧ glue (Psig B ζs ψ ε c₀ A ξs φ U) (z : ℂ) = 0 ∧
      glue (Psig B ζs ψ ε c₀ A ξs φ U) (-(z : ℂ)) = 0 := by
    intro z hz
    obtain ⟨hzpos, hroot⟩ := hZ z hz
    obtain ⟨z1, z2⟩ := h.Psig_zero (A := A) (ξs := ξs) (φ := φ) (ε := ε) (c₀ := c₀)
      hkp hk hζ0 hzpos hroot
    refine ⟨hzpos, ?_, ?_⟩
    · rw [glue_eq hδ hev (by rw [Complex.ofReal_im]; linarith)]; exact z1
    · rw [glue_eq hδ hev (by rw [Complex.neg_im, Complex.ofReal_im]; linarith)]; exact z2
  obtain ⟨c, hc⟩ := poly_of_growth Z hEd (glue_bdd hKn) hEz
  -- the limit at `i∞`: `c = -r²`
  have hc_val : c = -((r : ℂ) ^ 2) := by
    obtain ⟨Kf, hKf, hKf1⟩ := h.fwd_expBdd
    obtain ⟨Kb, hKb, hKb1⟩ := h.bwd_expBdd (A := A) (ξs := ξs) (φ := φ) (ε := ε) (c₀ := c₀)
      one_pos
    have ha := tendsto_mul_lap_atTop h.crack.fwdSol.deriv h.crack.fwdSol.cont1 hKf hKf1
    have hb := tendsto_mul_lap_atTop h.crack.bwdSol.deriv h.crack.bwdSol.cont1 hKb hKb1
    have hi : Tendsto (fun y : ℝ => ((y : ℂ))⁻¹) atTop (𝓝 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      rw [Complex.ofReal_zero] at h1
      exact h1.congr fun y => by simp
    have hQ : ∀ (s : Finset ℝ), Tendsto (fun y : ℝ => ∏ z ∈ s, (1 + (z : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2))
        atTop (𝓝 (∏ z ∈ s, (1 + (z : ℂ) ^ 2 * 0 ^ 2))) := fun s =>
      tendsto_finsetProd _ fun z _ => ((hi.pow 2).const_mul ((z : ℂ) ^ 2)).const_add 1
    have hQa : Tendsto (fun y : ℝ => ∏ j, (1 + (ζs j : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2))
        atTop (𝓝 (∏ j, (1 + (ζs j : ℂ) ^ 2 * 0 ^ 2))) :=
      tendsto_finsetProd _ fun j _ => ((hi.pow 2).const_mul ((ζs j : ℂ) ^ 2)).const_add 1
    have hQb : Tendsto (fun y : ℝ => ∏ j, (1 + (ξs j : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2))
        atTop (𝓝 (∏ j, (1 + (ξs j : ℂ) ^ 2 * 0 ^ 2))) :=
      tendsto_finsetProd _ fun j _ => ((hi.pow 2).const_mul ((ξs j : ℂ) ^ 2)).const_add 1
    have hL := (hQ Z).const_mul c
    have hR := (((hQa.mul hQb).mul ha).mul hb).neg
    have hevy : (fun y : ℝ => c * ∏ z ∈ Z, (1 + (z : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2)) =ᶠ[atTop]
        fun y : ℝ => -((∏ j, (1 + (ζs j : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2))
          * (∏ j, (1 + (ξs j : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2))
          * ((y : ℂ) * lap (fwd U) ((y : ℂ) * I)) * ((y : ℂ) * lap (bwd U) ((y : ℂ) * I))) := by
      filter_upwards [eventually_gt_atTop 0] with y hy
      have him : ((y : ℂ) * I).im = y := by simp
      have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have e2 : (y : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hyne, one_pow]
      have fac : ∀ x : ℝ, ((y : ℂ) * I) ^ 2 - (x : ℂ) ^ 2
          = (-(y : ℂ) ^ 2) * (1 + (x : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2) := by
        intro x
        rw [mul_pow, Complex.I_sq]
        linear_combination ((x : ℂ) ^ 2) * e2
      have e1 := hc ((y : ℂ) * I)
      rw [glue_eq hδ hev (by rw [him]; linarith)] at e1
      unfold Psig at e1
      rw [h.PaF_eq (by rw [him]; exact hy), h.Ngen_eq (by rw [him]; exact hy)] at e1
      have pZ : ∏ z ∈ Z, (((y : ℂ) * I) ^ 2 - (z : ℂ) ^ 2)
          = (-(y : ℂ) ^ 2) ^ Z.card * ∏ z ∈ Z, (1 + (z : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2) := by
        rw [Finset.prod_congr rfl fun z _ => fac z, Finset.prod_mul_distrib, Finset.prod_const]
      have pa : polyP ζs ((y : ℂ) * I)
          = (-(y : ℂ) ^ 2) ^ Fintype.card κ * ∏ j, (1 + (ζs j : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2) := by
        unfold polyP
        rw [Finset.prod_congr rfl fun j _ => fac (ζs j), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ]
      have pb : polyP ξs ((y : ℂ) * I)
          = (-(y : ℂ) ^ 2) ^ Fintype.card ι * ∏ j, (1 + (ξs j : ℂ) ^ 2 * ((y : ℂ))⁻¹ ^ 2) := by
        unfold polyP
        rw [Finset.prod_congr rfl fun j _ => fac (ξs j), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ]
      have hI : ((y : ℂ) * I) ^ 2 = -(y : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
      rw [pZ, pa, pb, hI, hcard, pow_add] at e1
      have hpow : (-(y : ℂ) ^ 2) ^ Fintype.card ι * (-(y : ℂ) ^ 2) ^ Fintype.card κ ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero 2 hyne)))
          (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero 2 hyne)))
      apply mul_left_cancel₀ hpow
      linear_combination -e1
    have huniq := tendsto_nhds_unique_of_eventuallyEq hL hR hevy
    have e0 : fwd U 0 = -(r : ℂ) := by simp [fwd, h.tip]
    have e1 : bwd U 0 = -(r : ℂ) := by simp [bwd, h.tip]
    rw [e0, e1] at huniq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      Finset.prod_const_one, mul_one, one_mul] at huniq
    linear_combination huniq
  -- the value at 0
  have hE0 := hc 0
  rw [glue_eq hδ hev (by simpa using hδ)] at hE0
  have hT0 := h.tipData_zero (A := A) (ξs := ξs) (φ := φ) (ε := ε) (c₀ := c₀) hξ0
  have hF0 := h.fwd_identity (B := B) (ζs := ζs) (ψ := ψ) (ξ := 0) (by simpa using hδ)
  rw [hsym_zero, add_zero, hT0] at hF0
  have hN0 : Ngen ε c₀ A ξs φ U 0 = ε * polyP ξs 0 := by
    unfold Ngen; ring
  have hP : Psig B ζs ψ ε c₀ A ξs φ U 0 = PaF B ζs ψ U 0 * Ngen ε c₀ A ξs φ U 0 := rfl
  rw [hP, hN0, hc_val] at hE0
  have hmain : ((k : ℂ) - m * w ^ 2) * ε ^ 2 * (polyP ζs 0 * polyP ξs 0)
      = kp * r ^ 2 * ∏ z ∈ Z, ((0 : ℂ) ^ 2 - (z : ℂ) ^ 2) := by
    linear_combination (-(kp : ℂ)) * hE0 + ((ε : ℂ) * polyP ξs 0) * hF0
  have s1 : polyP ζs 0 = (-1) ^ Fintype.card κ * ∏ j, (ζs j : ℂ) ^ 2 := by
    rw [polyP_zero, Finset.prod_neg, Finset.card_univ]
  have s2 : polyP ξs 0 = (-1) ^ Fintype.card ι * ∏ j, (ξs j : ℂ) ^ 2 := by
    rw [polyP_zero, Finset.prod_neg, Finset.card_univ]
  have s3 : ∏ z ∈ Z, ((0 : ℂ) ^ 2 - (z : ℂ) ^ 2)
      = (-1) ^ Fintype.card ι * (-1) ^ Fintype.card κ * ∏ z ∈ Z, (z : ℂ) ^ 2 := by
    rw [Finset.prod_congr rfl fun (z : ℝ) _ => (by ring : (0 : ℂ) ^ 2 - (z : ℂ) ^ 2 = -(z : ℂ) ^ 2),
      Finset.prod_neg, hcard, pow_add]
  rw [s1, s2, s3] at hmain
  have hsign : ((-1 : ℂ)) ^ Fintype.card ι * (-1) ^ Fintype.card κ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hfin : ((k : ℂ) - m * w ^ 2) * ε ^ 2 * ((∏ j, (ζs j : ℂ) ^ 2) * ∏ j, (ξs j : ℂ) ^ 2)
      = kp * r ^ 2 * ∏ z ∈ Z, (z : ℂ) ^ 2 := by
    apply mul_left_cancel₀ hsign
    linear_combination hmain
  exact_mod_cast hfin

end

end LatticeFracture

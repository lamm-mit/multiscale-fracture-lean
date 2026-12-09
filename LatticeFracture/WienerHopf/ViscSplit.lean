/-
# The additive split as an explicit linear operator

`splitP ℓ`, `splitM ℓ` are the plus and minus parts of a function `ℓ` that is analytic on
an open strip `|Im ξ| < s` and bounded there by `K / (1 + (Re ξ)²)` (`StripBdd ℓ s K`).
They are analytic on the half planes `Im ξ > -s`, `Im ξ < s`, bounded there by
`K (1 + 2/s)` (no loss of strip width: on the far half of the strip the other part is
used), sum to `ℓ` on the strip, and depend linearly on `ℓ`.
-/
import LatticeFracture.WienerHopf.Factor

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- Plus part of the additive split. -/
noncomputable def splitP (ℓ : ℂ → ℂ) (ξ : ℂ) : ℂ := lap (lamF ℓ) ξ

/-- Minus part of the additive split. -/
noncomputable def splitM (ℓ : ℂ → ℂ) (ξ : ℂ) : ℂ := lap (fun s => lamF ℓ (-s)) (-ξ)

section closed

variable {ℓ : ℂ → ℂ} {σ K : ℝ}

/-- **Additive Wiener–Hopf decomposition**, explicit form. -/
theorem additive_split_explicit (hσ : 0 < σ)
    (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ ℓ ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2)) :
      (∀ ξ : ℂ, -σ < ξ.im → DifferentiableAt ℂ (splitP ℓ) ξ) ∧
      (∀ ξ : ℂ, ξ.im < σ → DifferentiableAt ℂ (splitM ℓ) ξ) ∧
      (∀ ξ : ℂ, -(σ / 2) ≤ ξ.im → ‖splitP ℓ ξ‖ ≤ K / σ) ∧
      (∀ ξ : ℂ, ξ.im ≤ σ / 2 → ‖splitM ℓ ξ‖ ≤ K / σ) ∧
      ∀ ξ : ℂ, |ξ.im| < σ → ℓ ξ = splitP ℓ ξ + splitM ℓ ξ := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb 0 (by simpa using hσ.le))
    simpa using this
  have hcont := lamF_continuous hσ.le hd hb
  have hint := lamF_integrable hσ hd hb
  set lamN : ℝ → ℂ := fun s => lamF ℓ (-s) with hlamN
  have hcontN : Continuous lamN := hcont.comp continuous_neg
  have eb : ExpBdd (lamF ℓ) (K / 2) (-σ) := fun s _ =>
    lamF_bound hd hb s (y := -σ) (by rw [abs_neg, abs_of_pos hσ])
  have ebN : ExpBdd lamN (K / 2) (-σ) := fun s _ => by
    have := lamF_bound hd hb (-s) (y := σ) (by rw [abs_of_pos hσ])
    rw [mul_neg, ← neg_mul] at this
    exact this
  have hbd : ∀ {f : ℝ → ℂ}, ExpBdd f (K / 2) (-σ) → ∀ ξ : ℂ, -(σ / 2) ≤ ξ.im →
      ‖lap f ξ‖ ≤ K / σ := by
    intro f hf ξ hξ
    refine (lap_norm_le hf (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by linarith) hσ]
    nlinarith
  have hMeq : splitM ℓ = fun ξ => lap lamN (-ξ) := rfl
  have hPeq : splitP ℓ = lap (lamF ℓ) := rfl
  rw [hMeq, hPeq]
  refine ⟨fun ξ hξ => lap_differentiableAt hcont eb hξ,
    fun ξ hξ => ?_, fun ξ hξ => hbd eb ξ hξ, fun ξ hξ => hbd ebN (-ξ) (by simpa using hξ), ?_⟩
  · have h1 : DifferentiableAt ℂ (lap lamN) (-ξ) :=
      lap_differentiableAt hcontN ebN (by simpa using hξ)
    exact DifferentiableAt.comp (g := lap lamN) (f := fun ξ : ℂ => -ξ) ξ h1 (by fun_prop)
  -- the identity on the real axis
  have hreal : ∀ x : ℝ, ℓ x = lap (lamF ℓ) x + lap lamN (-(x : ℂ)) := by
    intro x
    have hinv := fourier_inversion (f := fun x : ℝ => ℓ x) (g := lamF ℓ)
      (real_line_continuous hσ.le hd) (real_line_integrable hσ.le hd hb) (fun s => rfl) hint x
    have hG : Integrable fun s : ℝ => lamF ℓ s * cexp (I * x * s) := by
      refine hint.norm.mono' (hcont.mul (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun s => ?_)
      rw [norm_mul]
      have : ‖cexp (I * x * s)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [this, mul_one]
    have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := 0) hG.integrableOn hG.integrableOn
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ => lamF ℓ s * cexp (I * x * s))
    rw [neg_zero] at hneg
    have e1 : lap lamN (-(x : ℂ))
        = ∫ s in Ioi (0 : ℝ), (fun s : ℝ => lamF ℓ s * cexp (I * x * s)) (-s) := by
      unfold lap
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      beta_reduce
      rw [hlamN]
      beta_reduce
      congr 2; push_cast; ring
    rw [hinv, ← hsplit, ← hneg, e1, add_comm]
    rfl
  -- extend to the strip
  have h0mem : (0 : ℂ) ∈ strip σ := ⟨by simpa using hσ, by simpa using hσ⟩
  have hf : DifferentiableOn ℂ ℓ (strip σ) := fun z hz =>
    (hd z (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun ξ => lap (lamF ℓ) ξ + lap lamN (-ξ)) (strip σ) := by
    intro z hz
    have h1 : DifferentiableAt ℂ (lap lamN) (-z) :=
      lap_differentiableAt hcontN ebN (by simpa using hz.2)
    exact ((lap_differentiableAt hcont eb hz.1).add
      (DifferentiableAt.comp (g := lap lamN) (f := fun ξ : ℂ => -ξ) z h1
        (by fun_prop))).differentiableWithinAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ℓ z = lap (lamF ℓ) z + lap lamN (-z) := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rw [ofReal_zero] at this
        exact this
      · have : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
        exact ofReal_ne_zero.mpr this
    exact ht.frequently (Frequently.of_forall fun n => hreal _)
  have heq := (hf.analyticOnNhd (isOpen_strip σ)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (isOpen_strip σ)) (isPreconnected_strip σ) h0mem hfreq
  intro ξ hξ
  exact heq ⟨(abs_lt.mp hξ).1, (abs_lt.mp hξ).2⟩

theorem lamF_integrand_integrable (hσ : 0 ≤ σ)
    (hd : ∀ ξ : ℂ, |ξ.im| ≤ σ → DifferentiableAt ℂ ℓ ξ)
    (hb : ∀ ξ : ℂ, |ξ.im| ≤ σ → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2)) (t : ℝ) :
    Integrable fun x : ℝ => ℓ x * cexp (-(I * x * t)) := by
  refine (real_line_integrable hσ hd hb).norm.mono'
    ((real_line_continuous hσ hd).mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_cexp_neg_I_mul]
  simp

end closed

/-- Analytic on the open strip `|Im ξ| < s`, bounded by `K / (1 + (Re ξ)²)`. -/
structure StripBdd (ℓ : ℂ → ℂ) (s K : ℝ) : Prop where
  diff : ∀ ξ : ℂ, |ξ.im| < s → DifferentiableAt ℂ ℓ ξ
  bdd : ∀ ξ : ℂ, |ξ.im| < s → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2)

theorem exists_tau {s y : ℝ} (hs : 0 < s) (hy : -s < y) : ∃ τ : ℝ, s / 2 ≤ τ ∧ τ < s ∧ -τ < y := by
  refine ⟨max (s / 2) ((s - y) / 2), le_max_left _ _, max_lt (by linarith) (by linarith), ?_⟩
  have := le_max_right (s / 2) ((s - y) / 2)
  linarith

section open_strip

variable {ℓ ℓ₁ ℓ₂ : ℂ → ℂ} {s K K₁ K₂ : ℝ}

theorem StripBdd.nonneg (hs : 0 < s) (h : StripBdd ℓ s K) : 0 ≤ K := by
  have := (norm_nonneg _).trans (h.bdd 0 (by simpa using hs))
  simpa using this

theorem StripBdd.closed (h : StripBdd ℓ s K) {τ : ℝ} (hτ : τ < s) :
    (∀ ξ : ℂ, |ξ.im| ≤ τ → DifferentiableAt ℂ ℓ ξ) ∧
      ∀ ξ : ℂ, |ξ.im| ≤ τ → ‖ℓ ξ‖ ≤ K / (1 + ξ.re ^ 2) :=
  ⟨fun ξ hξ => h.diff ξ (lt_of_le_of_lt hξ hτ), fun ξ hξ => h.bdd ξ (lt_of_le_of_lt hξ hτ)⟩

theorem StripBdd.sub (h₁ : StripBdd ℓ₁ s K₁) (h₂ : StripBdd ℓ₂ s K₂) :
    StripBdd (fun ξ => ℓ₁ ξ - ℓ₂ ξ) s (K₁ + K₂) :=
  ⟨fun ξ hξ => (h₁.diff ξ hξ).sub (h₂.diff ξ hξ), fun ξ hξ => by
    rw [add_div]
    exact (norm_sub_le _ _).trans (add_le_add (h₁.bdd ξ hξ) (h₂.bdd ξ hξ))⟩

theorem StripBdd.splitP_diff (hs : 0 < s) (h : StripBdd ℓ s K) {ξ : ℂ} (hξ : -s < ξ.im) :
    DifferentiableAt ℂ (splitP ℓ) ξ := by
  obtain ⟨τ, h1, h2, h3⟩ := exists_tau hs hξ
  obtain ⟨hd, hb⟩ := h.closed h2
  exact (additive_split_explicit (by linarith) hd hb).1 ξ h3

theorem StripBdd.splitM_diff (hs : 0 < s) (h : StripBdd ℓ s K) {ξ : ℂ} (hξ : ξ.im < s) :
    DifferentiableAt ℂ (splitM ℓ) ξ := by
  obtain ⟨τ, h1, h2, h3⟩ := exists_tau (y := -ξ.im) hs (by linarith)
  obtain ⟨hd, hb⟩ := h.closed h2
  exact (additive_split_explicit (by linarith) hd hb).2.1 ξ (by linarith)

theorem StripBdd.split_eq (hs : 0 < s) (h : StripBdd ℓ s K) {ξ : ℂ} (hξ : |ξ.im| < s) :
    ℓ ξ = splitP ℓ ξ + splitM ℓ ξ := by
  obtain ⟨τ, h1, h2, h3⟩ := exists_tau (y := -|ξ.im|) hs (by linarith)
  obtain ⟨hd, hb⟩ := h.closed h2
  exact (additive_split_explicit (by linarith) hd hb).2.2.2.2 ξ (by linarith)

theorem StripBdd.norm_le (h : StripBdd ℓ s K) {ξ : ℂ} (hξ : |ξ.im| < s) : ‖ℓ ξ‖ ≤ K := by
  refine (h.bdd ξ hξ).trans ?_
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (h.bdd ξ hξ)
    have h2 : 0 < 1 + ξ.re ^ 2 := by positivity
    by_contra hneg
    push_neg at hneg
    have := div_neg_of_neg_of_pos hneg h2
    linarith
  exact div_le_self hK (by nlinarith [sq_nonneg ξ.re])

/-- **No loss of strip width**: the plus part is bounded on the whole half plane. -/
theorem StripBdd.splitP_bdd (hs : 0 < s) (h : StripBdd ℓ s K) {ξ : ℂ} (hξ : -s < ξ.im) :
    ‖splitP ℓ ξ‖ ≤ K * (1 + 2 / s) := by
  have hK := h.nonneg hs
  obtain ⟨τ, h1, h2, h3⟩ := exists_tau hs hξ
  obtain ⟨hd, hb⟩ := h.closed h2
  have hτ : 0 < τ := by linarith
  obtain ⟨-, -, bP, bM, -⟩ := additive_split_explicit hτ hd hb
  have hKτ : K / τ ≤ K * (2 / s) := by
    rw [div_le_iff₀ hτ]
    have : 1 ≤ 2 / s * τ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
    nlinarith
  rcases le_or_gt (-(τ / 2)) ξ.im with hc | hc
  · have := bP ξ hc
    nlinarith
  · have habs : |ξ.im| < s := abs_lt.mpr ⟨hξ, by linarith⟩
    have e := h.split_eq hs habs
    have e' : splitP ℓ ξ = ℓ ξ - splitM ℓ ξ := by rw [e]; ring
    rw [e']
    have t1 := h.norm_le habs
    have t2 := bM ξ (by linarith)
    have := norm_sub_le (ℓ ξ) (splitM ℓ ξ)
    nlinarith

theorem StripBdd.splitM_bdd (hs : 0 < s) (h : StripBdd ℓ s K) {ξ : ℂ} (hξ : ξ.im < s) :
    ‖splitM ℓ ξ‖ ≤ K * (1 + 2 / s) := by
  have hK := h.nonneg hs
  obtain ⟨τ, h1, h2, h3⟩ := exists_tau (y := -ξ.im) hs (by linarith)
  obtain ⟨hd, hb⟩ := h.closed h2
  have hτ : 0 < τ := by linarith
  obtain ⟨-, -, bP, bM, -⟩ := additive_split_explicit hτ hd hb
  have hKτ : K / τ ≤ K * (2 / s) := by
    rw [div_le_iff₀ hτ]
    have : 1 ≤ 2 / s * τ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
    nlinarith
  rcases le_or_gt ξ.im (τ / 2) with hc | hc
  · have := bM ξ hc
    nlinarith
  · have habs : |ξ.im| < s := abs_lt.mpr ⟨by linarith, hξ⟩
    have e := h.split_eq hs habs
    have e' : splitM ℓ ξ = ℓ ξ - splitP ℓ ξ := by rw [e]; ring
    rw [e']
    have t1 := h.norm_le habs
    have t2 := bP ξ (by linarith)
    have := norm_sub_le (ℓ ξ) (splitP ℓ ξ)
    nlinarith

theorem StripBdd.lamF_sub (hs : 0 < s) (h₁ : StripBdd ℓ₁ s K₁) (h₂ : StripBdd ℓ₂ s K₂) (t : ℝ) :
    lamF (fun ξ => ℓ₁ ξ - ℓ₂ ξ) t = lamF ℓ₁ t - lamF ℓ₂ t := by
  obtain ⟨hd1, hb1⟩ := h₁.closed (τ := 0) hs
  obtain ⟨hd2, hb2⟩ := h₂.closed (τ := 0) hs
  unfold lamF
  rw [← mul_sub, ← integral_sub (lamF_integrand_integrable le_rfl hd1 hb1 t)
    (lamF_integrand_integrable le_rfl hd2 hb2 t)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce; ring

theorem StripBdd.splitP_sub (hs : 0 < s) (h₁ : StripBdd ℓ₁ s K₁) (h₂ : StripBdd ℓ₂ s K₂) {ξ : ℂ}
    (hξ : -s < ξ.im) :
    splitP (fun ξ => ℓ₁ ξ - ℓ₂ ξ) ξ = splitP ℓ₁ ξ - splitP ℓ₂ ξ := by
  obtain ⟨τ, h1, h2, h3⟩ := exists_tau hs hξ
  have hτ : 0 < τ := by linarith
  obtain ⟨hd1, hb1⟩ := h₁.closed h2
  obtain ⟨hd2, hb2⟩ := h₂.closed h2
  have c1 := lamF_continuous hτ.le hd1 hb1
  have c2 := lamF_continuous hτ.le hd2 hb2
  have e1 : ExpBdd (lamF ℓ₁) (K₁ / 2) (-τ) := fun t _ =>
    lamF_bound hd1 hb1 t (y := -τ) (by rw [abs_neg, abs_of_pos hτ])
  have e2 : ExpBdd (lamF ℓ₂) (K₂ / 2) (-τ) := fun t _ =>
    lamF_bound hd2 hb2 t (y := -τ) (by rw [abs_neg, abs_of_pos hτ])
  unfold splitP lap
  rw [← integral_sub (lap_integrableOn c1 e1 h3) (lap_integrableOn c2 e2 h3)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [h₁.lamF_sub hs h₂]; ring

theorem StripBdd.splitM_sub (hs : 0 < s) (h₁ : StripBdd ℓ₁ s K₁) (h₂ : StripBdd ℓ₂ s K₂) {ξ : ℂ}
    (hξ : ξ.im < s) :
    splitM (fun ξ => ℓ₁ ξ - ℓ₂ ξ) ξ = splitM ℓ₁ ξ - splitM ℓ₂ ξ := by
  obtain ⟨τ, h1, h2, h3⟩ := exists_tau (y := -ξ.im) hs (by linarith)
  have hτ : 0 < τ := by linarith
  obtain ⟨hd1, hb1⟩ := h₁.closed h2
  obtain ⟨hd2, hb2⟩ := h₂.closed h2
  have c1 : Continuous fun t : ℝ => lamF ℓ₁ (-t) :=
    (lamF_continuous hτ.le hd1 hb1).comp continuous_neg
  have c2 : Continuous fun t : ℝ => lamF ℓ₂ (-t) :=
    (lamF_continuous hτ.le hd2 hb2).comp continuous_neg
  have e1 : ExpBdd (fun t : ℝ => lamF ℓ₁ (-t)) (K₁ / 2) (-τ) := fun t _ => by
    have := lamF_bound hd1 hb1 (-t) (y := τ) (by rw [abs_of_pos hτ])
    rw [mul_neg, ← neg_mul] at this
    exact this
  have e2 : ExpBdd (fun t : ℝ => lamF ℓ₂ (-t)) (K₂ / 2) (-τ) := fun t _ => by
    have := lamF_bound hd2 hb2 (-t) (y := τ) (by rw [abs_of_pos hτ])
    rw [mul_neg, ← neg_mul] at this
    exact this
  have h3' : -τ < (-ξ).im := by simpa using h3
  unfold splitM lap
  rw [← integral_sub (lap_integrableOn c1 e1 h3') (lap_integrableOn c2 e2 h3')]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [h₁.lamF_sub hs h₂]; ring

end open_strip

end LatticeFracture

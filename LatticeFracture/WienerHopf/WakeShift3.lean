/-
# Moving an inversion line from below the real axis up to `Im ξ = 3`, general form

`WHData.wake_rep` and `WHData.wake_line3` do this for the transform of the harmonic crack.
Here the same step for any transform `Φ` that is a regular function plus the pole terms
`RhatF` (double pole at `0`, simple poles at `0`, `±ξ₁`) near the real axis and is analytic
with decay in the band up to `Im ξ = 3`: behind the tip its inverse transform is line plus
wave plus the line integral at height `3`.
-/
import LatticeFracture.WienerHopf.WakeExplicit

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

/-- **Line plus wave plus the integral at height `3`.** -/
theorem wake_shift3 {Φ Ψ : ℂ → ℂ} {ξ₁ : ℝ} {a α₁ β₁ β₂ : ℂ} {τ K K3 CΦ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ ≤ 1 / 2)
    (hΨd : ∀ ξ : ℂ, |ξ.im| ≤ τ → DifferentiableAt ℂ Ψ ξ)
    (hΨb : ∀ ξ : ℂ, |ξ.im| ≤ τ → ‖Ψ ξ‖ ≤ K / (1 + ξ.re ^ 2))
    (hΦ : ∀ ξ : ℂ, |ξ.im| ≤ τ → ξ.im ≠ 0 → Φ ξ = Ψ ξ + RhatF ξ₁ a α₁ β₁ β₂ ξ)
    (hΦL : LineBdd Φ (-τ) CΦ)
    (hΦd : ∀ ξ : ℂ, τ ≤ ξ.im → ξ.im ≤ 3 → DifferentiableAt ℂ Φ ξ)
    (hΦb : ∀ ξ : ℂ, τ ≤ ξ.im → ξ.im ≤ 3 → ‖Φ ξ‖ ≤ K3 / (1 + ξ.re ^ 2))
    {η : ℝ} (hη : η < 0) :
    invT Φ (-τ) η = a * η + α₁ * I + β₁ * (I * cexp (-(I * ξ₁ * η)))
      + β₂ * (I * cexp (-(I * (-ξ₁ : ℝ) * η))) + invT Φ 3 η := by
  have hy : (-1 : ℝ) < -τ := by linarith
  have hy0 : -τ < 0 := by linarith
  obtain ⟨L1, S1⟩ := strip_shift hτ hΨd hΨb
  have hline : ∀ x : ℝ, Φ ((x : ℂ) + ((-τ : ℝ) : ℂ) * I)
      = Ψ ((x : ℂ) + ((-τ : ℝ) : ℂ) * I) + RhatF ξ₁ a α₁ β₁ β₂ ((x : ℂ) + ((-τ : ℝ) : ℂ) * I) :=
    fun x => hΦ _ (by rw [line_im, abs_neg, abs_of_pos hτ]) (by rw [line_im]; linarith)
  have LR : LineBdd (RhatF ξ₁ a α₁ β₁ β₂) (-τ) (CΦ + ‖(-1 : ℂ)‖ * K) :=
    (hΦL.add (L1.const_mul (-1))).congr fun x => by
      beta_reduce; rw [hline x]; ring
  have hF : ∀ η : ℝ, FwF ξ₁ a α₁ β₁ β₂ η = invT (RhatF ξ₁ a α₁ β₁ β₂) (-τ) η :=
    line_inversion (FwF_continuous ξ₁ a α₁ β₁ β₂) (FwF_integrable ξ₁ a α₁ β₁ β₂ hy hy0)
      (FwF_transform ξ₁ a α₁ β₁ β₂ hy hy0) LR
  have hU : invT Φ (-τ) η = invT Ψ τ η + FwF ξ₁ a α₁ β₁ β₂ η := by
    rw [hF η, ← (S1 η).1, ← invT_add L1 LR]
    exact invT_congr hline η
  -- the band
  obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, CR = ‖a‖ * (1 / τ ^ 2 + 1)
      + (‖α₁‖ + (ξ₁ ^ 2 + 1) * (‖β₁‖ + ‖β₂‖)) / τ := ⟨_, rfl⟩
  have hRup : ∀ ξ : ℂ, τ ≤ ξ.im → ‖RhatF ξ₁ a α₁ β₁ β₂ ξ‖ ≤ CR / (1 + ξ.re ^ 2) := by
    intro ξ h; rw [hCR]; exact RhatF_upper_band ξ₁ a α₁ β₁ β₂ hτ (by linarith) h
  have hRd : ∀ ξ : ℂ, τ ≤ ξ.im → DifferentiableAt ℂ (RhatF ξ₁ a α₁ β₁ β₂) ξ :=
    fun ξ h => RhatF_differentiableAt ξ₁ a α₁ β₁ β₂ (by linarith)
  have LR3 : LineBdd (RhatF ξ₁ a α₁ β₁ β₂) 3 CR := by
    refine ⟨line_continuous fun ξ hξ => hRd ξ (by linarith), fun x => ?_⟩
    have := hRup ((x : ℂ) + ((3 : ℝ) : ℂ) * I) (by rw [line_im]; linarith)
    rwa [line_re] at this
  have L0 : LineBdd Φ 3 K3 := by
    refine ⟨line_continuous fun ξ hξ => hΦd ξ (by linarith) (by linarith), fun x => ?_⟩
    have := hΦb ((x : ℂ) + ((3 : ℝ) : ℂ) * I) (by rw [line_im]; linarith) (by rw [line_im])
    rwa [line_re] at this
  obtain ⟨Ψ₂, hΨ₂⟩ : ∃ Ψ₂ : ℂ → ℂ,
      Ψ₂ = fun ξ => Φ ξ + (-1 : ℂ) * RhatF ξ₁ a α₁ β₁ β₂ ξ := ⟨_, rfl⟩
  have hΨ₂d : ∀ ξ : ℂ, τ ≤ ξ.im → ξ.im ≤ 3 → DifferentiableAt ℂ Ψ₂ ξ := by
    intro ξ h1 h2
    rw [hΨ₂]
    exact (hΦd ξ h1 h2).add ((hRd ξ h1).const_mul _)
  have hΨ₂b : ∀ ξ : ℂ, τ ≤ ξ.im → ξ.im ≤ 3 → ‖Ψ₂ ξ‖ ≤ (K3 + CR) / (1 + ξ.re ^ 2) := by
    intro ξ h1 h2
    rw [hΨ₂]
    beta_reduce
    have t1 := hΦb ξ h1 h2
    have t2 := hRup ξ h1
    have t3 : ‖(-1 : ℂ) * RhatF ξ₁ a α₁ β₁ β₂ ξ‖ = ‖RhatF ξ₁ a α₁ β₁ β₂ ξ‖ := by
      rw [norm_mul, norm_neg, norm_one, one_mul]
    rw [add_div]
    exact (norm_add_le _ _).trans (add_le_add t1 (t3 ▸ t2))
  have hK0R : 0 ≤ K3 + CR := by
    have := (norm_nonneg _).trans (hΨ₂b ((0 : ℝ) + ((3 : ℝ) : ℂ) * I)
      (by rw [line_im]; linarith) (by rw [line_im]))
    rw [line_re] at this
    simpa using this
  have hline4 : ∀ x : ℝ, Ψ ((x : ℂ) + ((τ : ℝ) : ℂ) * I)
      = Ψ₂ ((x : ℂ) + ((τ : ℝ) : ℂ) * I) := by
    intro x
    have := hΦ ((x : ℂ) + ((τ : ℝ) : ℂ) * I) (by rw [line_im, abs_of_pos hτ])
      (by rw [line_im]; exact hτ.ne')
    rw [hΨ₂]
    beta_reduce
    rw [this]; ring
  have hshift : invT Ψ τ η = invT Ψ₂ 3 η := by
    rw [invT_congr hline4 η, invT_eq_lineInt, invT_eq_lineInt]
    refine congrArg (HMul.hMul (1 / (2 * (Real.pi : ℂ)))) ?_
    refine lineInt_eq (K := (K3 + CR) * Real.exp (3 * |η|)) (by linarith)
      (fun ξ h1 h2 => ?_) (fun ξ h1 h2 => ?_)
    · exact (hΨ₂d ξ h1 h2).mul (by fun_prop)
    · rw [norm_mul, norm_cexp_neg_I_mul, mul_div_right_comm]
      have he : Real.exp (ξ.im * η) ≤ Real.exp (3 * |η|) := by
        apply Real.exp_le_exp.mpr
        calc ξ.im * η ≤ |ξ.im * η| := le_abs_self _
          _ = |ξ.im| * |η| := abs_mul _ _
          _ ≤ 3 * |η| := mul_le_mul_of_nonneg_right
              (by rw [abs_of_nonneg (by linarith)]; exact h2) (abs_nonneg _)
      exact mul_le_mul (hΨ₂b ξ h1 h2) he (Real.exp_nonneg _) (by positivity)
  have hsplit : invT Ψ₂ 3 η = invT Φ 3 η := by
    have h1 := invT_add L0 (LR3.const_mul (-1)) η
    rw [hΨ₂, h1]
    rw [invT_const_mul, RhatF_invT_zero ξ₁ a α₁ β₁ β₂ (by norm_num) hη]
    ring
  rw [hU, hshift, hsplit, FwF_nonpos ξ₁ a α₁ β₁ β₂ hη.le]; ring

end LatticeFracture

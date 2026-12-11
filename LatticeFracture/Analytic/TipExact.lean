/-
# The exact tip value of the harmonic crack in terms of the kernel factor

`H(0) = β · exp (Re Λ₊(0))`: the value of the harmonic crack at the tip is exactly the
leading coefficient of its exponential profile ahead of the tip.  It follows from the tip
value given by the energy balance and the value of the reduced kernel at the origin.
-/
import LatticeFracture.WienerHopf.WaveAmp
import LatticeFracture.WienerHopf.AheadBound
import LatticeFracture.WienerHopf.AheadSharp

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β : ℝ}

/-- The reduced kernel at the origin. -/
theorem SupKData.exp_ellR_zero (S : SupKData k b kp ξ₁ ζ₁ β) :
    Real.exp (ellR k kp ξ₁ ζ₁ β 0) * (ζ₁ ^ 2 * β ^ 2 * (k - b)) = kp * ξ₁ ^ 2 := by
  have kd := S.kd
  have hβ := S.hβ
  obtain ⟨σ, K, hσ, -, -, hst⟩ := S.strip
  obtain ⟨hH0, -, -, -⟩ := hst (0 : ℂ) (by simpa using hσ.le)
  have hG3 := (kd.G3_factor hβ S.root).2
  obtain ⟨e0, he0⟩ : ∃ e0 : ℝ, e0 = Real.exp (ellR k kp ξ₁ ζ₁ β 0) := ⟨_, rfl⟩
  rw [← he0]
  have hE := S.exp_ellR 0
  rw [← he0] at hE
  have a1 := kd.gC_factor (0 : ℂ)
  have a2 := hG3 (0 : ℂ)
  have a3 := kd.qF_factor (0 : ℂ)
  rw [qF_zero] at a3
  have a4 : gC k b kp (0 : ℂ) = kp := by
    unfold gC hC; simp
  rw [a4] at a1
  have hEr : Ered k b kp ξ₁ ζ₁ β (0 : ℂ) * H4 k b ξ₁ (0 : ℂ) = G3 k b kp ζ₁ β (0 : ℂ) := by
    unfold Ered; exact div_mul_cancel₀ _ hH0
  have hc : (e0 : ℂ) * ((ζ₁ : ℂ) ^ 2 * (β : ℂ) ^ 2 * ((k : ℂ) - b)) = (kp : ℂ) * (ξ₁ : ℂ) ^ 2 := by
    rw [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero] at hE
    rw [hE]
    linear_combination ((ζ₁ : ℂ) ^ 2 * (β : ℂ) ^ 2 * Ered k b kp ξ₁ ζ₁ β 0) * a3
      - (ξ₁ : ℂ) ^ 2 * (ζ₁ : ℂ) ^ 2 * (β : ℂ) ^ 2 * hEr + (ξ₁ : ℂ) ^ 2 * (ζ₁ : ℂ) ^ 2 * a2
      - (ξ₁ : ℂ) ^ 2 * a1
  exact_mod_cast hc

/-- **The tip value of the harmonic crack is exactly the coefficient of its exponential
profile ahead of the tip.** -/
theorem SupKData.tip_exact (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) :
    (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re
      = β * Real.exp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re := by
  have kd := S.kd
  have hβ := S.hβ
  have hkb : 0 < k - b := by linarith [kd.hbk]
  have hζ : 0 < ζ₁ := kd.hζ
  have h0 : 0 ≤ (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re :=
    (abs_nonneg _).trans (W.re_UcF_ahead_le S.hβ (fun x => (S.Up_re' x).1)
      (fun x => (S.Up_re' x).2) le_rfl)
  have ht := W.tip_value_sq
  have he := S.exp_ellR_zero
  have r0 := S.lap_re_real 0
  rw [Complex.ofReal_zero] at r0
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp (lap (lamF (wS k b kp ξ₁ ζ₁ β)) 0).re := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact Real.exp_pos _
  have hgg : Real.exp (ellR k kp ξ₁ ζ₁ β 0) = g ^ 2 := by
    rw [← r0, hg, ← Real.exp_nat_mul]; norm_num
  rw [hgg] at he
  rw [← hg]
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re := ⟨_, rfl⟩
  rw [← hH] at ht h0 ⊢
  have e1 : (k - b) * (kp / (k - b)) ^ 2 * ξ₁ ^ 2 * (k - b) = kp * (kp * ξ₁ ^ 2) := by
    field_simp
  have e2 : (H ^ 2 - (β * g) ^ 2) * (kp * ζ₁ ^ 2 * (k - b)) = 0 := by
    linear_combination (k - b) * ht + e1 - kp * he
  have hne : kp * ζ₁ ^ 2 * (k - b) ≠ 0 := by have := kd.hkp; positivity
  have e3 : H ^ 2 = (β * g) ^ 2 := by
    have := (mul_eq_zero.mp e2).resolve_right hne
    linarith
  have hbg : 0 ≤ β * g := by positivity
  nlinarith [sq_nonneg (H - β * g), sq_nonneg (H + β * g)]

end LatticeFracture

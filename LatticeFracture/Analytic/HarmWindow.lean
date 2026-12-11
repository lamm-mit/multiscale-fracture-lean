/-
# The harmonic strain right of the window

The inputs `hE`, `he1` of the bound system: the strain of the harmonic crack on the bonds
right of the window, relative to the drift `p = kp / (k - b)`.  Behind the tip it is the wave
form `1 - ρ cos(phase)` up to the exponentially small remainder (`SupKData.harm_bond`,
`harm_window_behind`, `harm_e1`); for a bond whose right end is ahead of the tip the left end
is given by the wake form anchored at the tip value (`SupKData.harm_wake_anchored`).
-/
import LatticeFracture.Analytic.SysCross
import LatticeFracture.Analytic.Rho975
import LatticeFracture.WienerHopf.StrainWave

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k b kp ξ₁ ζ₁ β : ℝ}

theorem SupKData.harmR_nonneg (S : SupKData k b kp ξ₁ ζ₁ β) : 0 ≤ harmR k kp β := by
  have h1 := S.kd.hkp
  have h2 := S.kd.hk
  have h3 := S.hβ
  unfold harmR
  positivity

/-- The strain of one bond behind the tip. -/
theorem SupKData.harm_bond (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) {s : ℝ} (hs : s + 1 ≤ 0) :
    |-((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
        - kp / (k - b) * (1 - waveRho k b kp ξ₁ ζ₁ β
            * Real.cos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s + 1 / 2)))|
      ≤ harmR k kp β * (Real.exp (3 * (s + 1)) + Real.exp (3 * s)) := by
  have key := S.strain_wave_cos W hs
  have e : ∀ a p Y : ℝ, -a - p * Y = -(a - -p * Y) := fun a p Y => by ring
  rw [e, abs_neg]
  unfold harmR
  exact key

/-- **The bonds right of the window, all behind the tip.** -/
theorem SupKData.harm_window_behind (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ Real.pi)
    {ηs ψ cL cU rr : ℝ} (hηs : ηs + 3 ≤ 0)
    (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    (hcos : ∀ θ, ψ - 2 * ξ₁ ≤ θ → θ ≤ ψ - ξ₁ → cL ≤ Real.cos θ ∧ Real.cos θ ≤ cU)
    (hrr : harmR k kp β * (Real.exp (3 * (ηs + 3)) + Real.exp (3 * (ηs + 2)))
      ≤ rr * (kp / (k - b))) {s : ℝ} (h1 : ηs + 1 ≤ s) (h2 : s ≤ ηs + 2) :
    (1 - waveRho k b kp ξ₁ ζ₁ β * cU - rr) * (kp / (k - b))
        ≤ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
    ∧ -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (s + 1)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re)
        ≤ (1 - waveRho k b kp ξ₁ ζ₁ β * cL + rr) * (kp / (k - b)) := by
  have hξ := S.kd.hξ
  have hp : 0 < kp / (k - b) := div_pos S.kd.hkp (by linarith [S.kd.hbk])
  have hρ := S.waveRho_nonneg hπ
  have hR := S.harmR_nonneg
  have key := abs_le.mp (S.harm_bond W (s := s) (by linarith))
  have x1 : Real.exp (3 * (s + 1)) ≤ Real.exp (3 * (ηs + 3)) :=
    Real.exp_le_exp.mpr (by linarith)
  have x2 : Real.exp (3 * s) ≤ Real.exp (3 * (ηs + 2)) := Real.exp_le_exp.mpr (by linarith)
  have hRb : harmR k kp β * (Real.exp (3 * (s + 1)) + Real.exp (3 * s))
      ≤ rr * (kp / (k - b)) :=
    (mul_le_mul_of_nonneg_left (add_le_add x1 x2) hR).trans hrr
  obtain ⟨c1, c2⟩ := hcos (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (s + 1 / 2))
    (by rw [hψ]; nlinarith) (by rw [hψ]; nlinarith)
  have hpρ : 0 ≤ kp / (k - b) * waveRho k b kp ξ₁ ζ₁ β := mul_nonneg hp.le hρ
  have a1 := mul_le_mul_of_nonneg_left c1 hpρ
  have a2 := mul_le_mul_of_nonneg_left c2 hpρ
  constructor
  · linarith [key.1]
  · linarith [key.2]

/-- **The first bond right of the window.** -/
theorem SupKData.harm_e1 (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm)
    {ηs ψ rr e1 : ℝ} (hηs : ηs + 2 ≤ 0)
    (hψ : ψ = waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    (hrr : harmR k kp β * (Real.exp (3 * (ηs + 2)) + Real.exp (3 * (ηs + 1)))
      ≤ rr * (kp / (k - b)))
    (he1 : e1 * (kp / (k - b)) = -((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (ηs + 2)).re
          - (UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) (ηs + 1)).re)) :
    |e1 - (1 - waveRho k b kp ξ₁ ζ₁ β * Real.cos (ψ - ξ₁))| ≤ rr := by
  have hp : 0 < kp / (k - b) := div_pos S.kd.hkp (by linarith [S.kd.hbk])
  have key := S.harm_bond W (s := ηs + 1) (by linarith)
  have e2 : ηs + 1 + 1 = ηs + 2 := by ring
  have e3 : waveChi k b kp ξ₁ ζ₁ β - ξ₁ * (ηs + 1 + 1 / 2) = ψ - ξ₁ := by rw [hψ]; ring
  rw [e2, e3, ← he1] at key
  have key2 := abs_le.mp (key.trans hrr)
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_of_mul_le_mul_right (by linarith [key2.1]) hp
  · exact le_of_mul_le_mul_right (by linarith [key2.2]) hp

/-- **The wake form anchored at the tip value.** -/
theorem SupKData.harm_wake_anchored (S : SupKData k b kp ξ₁ ζ₁ β) {σ B : ℝ} {Lm : ℂ → ℂ}
    (W : WHData k b kp ξ₁ ζ₁ σ B (LpS k b kp ξ₁ ζ₁ β) Lm) (hπ : ξ₁ ≤ Real.pi)
    {s : ℝ} (hs : s ≤ 0) :
    |(UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re
        - ((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re - kp / (k - b) * s
          - kp / (k - b) * waveRho k b kp ξ₁ ζ₁ β / (2 * Real.sin (ξ₁ / 2))
            * (Real.sin (waveChi k b kp ξ₁ ζ₁ β - ξ₁ * s)
              - Real.sin (waveChi k b kp ξ₁ ζ₁ β)))|
      ≤ harmR k kp β * (1 + Real.exp (3 * s)) := by
  have hξ := S.kd.hξ
  have hsin : 0 < Real.sin (ξ₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hp : kp / (k - b) ≠ 0 := div_ne_zero S.kd.hkp.ne' (by linarith [S.kd.hbk])
  obtain ⟨c₀, h⟩ := S.wake_real W
  have h1 := h s hs
  have h0 := h 0 le_rfl
  have eA : kp / (k - b) * waveRho k b kp ξ₁ ζ₁ β / (2 * Real.sin (ξ₁ / 2))
      = 2 * kp * ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁) := by
    unfold waveRho
    generalize 2 * kp * ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁)
      = Aw
    have hs' := hsin.ne'
    have hkp0 := S.kd.hkp.ne'
    have hkb0 : k - b ≠ 0 := by linarith [S.kd.hbk]
    field_simp
  rw [eA]
  unfold waveChi
  simp only [mul_zero, sub_zero, zero_add, Real.exp_zero, mul_one] at h0
  unfold harmR
  have t := abs_sub (((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) s).re
      - (-(kp / (k - b)) * s + c₀
        - 2 * kp * ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖ / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁)
          * Real.sin ((Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)).arg - ξ₁ * s))))
    ((UcF k b kp σ (LpS k b kp ξ₁ ζ₁ β) 0).re
      - (c₀ - 2 * kp * ‖Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)‖
          / (2 * b * ξ₁ - 2 * k * Real.sin ξ₁)
          * Real.sin ((Up (LpS k b kp ξ₁ ζ₁ β) (ξ₁ : ℂ)).arg)))
  refine le_trans (le_of_eq ?_) (t.trans (by linarith))
  congr 1
  ring

end LatticeFracture

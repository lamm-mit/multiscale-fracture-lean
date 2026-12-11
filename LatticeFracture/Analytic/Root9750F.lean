/-
# Piece 9750: the root of `Root9750` together with the force of the constructed solution

Between the two trial positions (wave phases `π + 5973/10000` and `π - 641/625`) the crossing
strain of the constructed solutions changes sign (`P9750.signAbove`, `P9750.signBelow`), and it
is continuous in the crossing position (`crossing_root` with the uniform bound
`P9750.strain_apriori`).  So some constructed solution has crossing strain exactly `d`.
-/
import LatticeFracture.Analytic.A9750
import LatticeFracture.Analytic.S9750Above
import LatticeFracture.Analytic.S9750Below
import LatticeFracture.Fracture.RootIVT
import LatticeFracture.Fracture.RootBounds
import LatticeFracture.WienerHopf.SupFamily
import LatticeFracture.Analytic.Root9750

namespace LatticeFracture.P9750

open Complex MeasureTheory Set Filter Topology

set_option maxHeartbeats 1600000 in
/-- **A root of the crossing strain between the two trial positions.** -/
theorem rootF {k b' ξ₁ ζ₁ β σ d ω ν s Bt q0 : ℝ} {Lm Ls Ms : ℂ → ℂ}
    (P : PieceB k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β (3798601 / 4000000 : ℝ) (3806401 / 4000000 : ℝ))
    (W : WHData k (b' * k) (1 / 10 * k) ξ₁ ζ₁ σ (0.08 + mobB β) (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) Lm) (hσβ : σ ≤ β)
    (Ws : SupWH k (1 / 4 * k) (b' * k) (1 / 10 * k) ζ₁ s Bt q0 Ls Ms) (hσs : σ ≤ s / 4)
    (hd : 0 < d)
    (hω0 : 0 < ω) (hω : ω ^ 2 * (b' * k) = k) (hν : 0 < ν) (hνb : ν ^ 2 * (b' * k) = 2 * k) :
    ∃ (ηs : ℝ) (U U1 : ℝ → ℝ) (ε c M γ : ℝ) (f : ℝ → ℂ) (Mf : ℝ),
      (CForce f (-(min ηs (-1))) Mf ∧
        (∀ η : ℝ, η ∉ ({ηs, ηs + 1, -1, 0, 1} : Set ℝ) → ContinuousAt f η) ∧
        (∀ η : ℝ, f η = ((linF (k - 1 / 4 * k) d ηs (fun x =>
          (GYc (1 / 4 * k) (b' * k) (1 / 10 * k) 0 (k - 1 / 4 * k) s (supP (1 / 4 * k) (b' * k) ζ₁ Ls Ms) f x).re) η : ℝ) : ℂ)) ∧
        U = (fun η => (GYc (1 / 4 * k) (b' * k) (1 / 10 * k) 0 (k - 1 / 4 * k) s (supP (1 / 4 * k) (b' * k) ζ₁ Ls Ms) f η).re)) ∧
      ηs ≤ -2 ∧
      Real.pi - (641 / 625 : ℝ) ≤ waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2) ∧
      waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2) ≤ Real.pi + (5973 / 10000 : ℝ) ∧
      AffSol k (1 / 4 * k) (1 / 10 * k) (b' * k) ηs d ε ({ηs, ηs + 1, -1, 0, 1} : Set ℝ) U U1 ∧
      StepForce ηs γ M (affG1 k (1 / 4 * k) U) (affG1 k (1 / 4 * k) U1) (affG2 k (1 / 4 * k) d U) (affG2' k (1 / 4 * k) U1) ∧
      (∀ η, U η = c * (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) η).re
        + (invT (fun ξ => sfF ηs (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U) ξ / hC k (b' * k) ξ)
            (-(σ / 2 / 4)) η).re
        + (cTip k (b' * k) ξ₁ ζ₁ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) Lm (sfF ηs (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U))
            * UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) η).re
        + (I / cN (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) * ∫ s in Ioi (0 : ℝ),
            tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U) ζ
              * RMq (qU k (b' * k) ξ₁) Lm ζ) (-3)) s
              * U1cF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) (η - s)).re) ∧
      U (ηs + 1) - U ηs = d := by
  have hk := P.S.kd.hk
  have hb0 := P.S.kd.hb
  have hkb := P.S.kd.hbk
  have hkp := P.S.kd.hkp
  have hb1 := P.hb1
  have hb2 := P.hb2
  have x := xi P
  have hξ : 0 < ξ₁ := by linarith [x.1]
  have hK : 1 / 4 * k < k := by linarith
  have hKb : 1 / 4 * k < b' * k := by linarith
  have h0 : 0 ≤ (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) 0).re :=
    (abs_nonneg _).trans (W.re_UcF_ahead_le P.S.hβ (fun x => (P.S.Up_re' x).1)
      (fun x => (P.S.Up_re' x).2) le_rfl)
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (χ - (Real.pi + (5973 / 10000 : ℝ))) / ξ₁ - 1 / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (χ - (Real.pi - (641 / 625 : ℝ))) / ξ₁ - 1 / 2 := ⟨_, rfl⟩
  have hψp : Real.pi + (5973 / 10000 : ℝ) = waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (p + 1 / 2) := by
    rw [← hχ, hp]; field_simp; ring
  have hψq : Real.pi - (641 / 625 : ℝ) = waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (q + 1 / 2) := by
    rw [← hχ, hq]; field_simp; ring
  have hpq : p ≤ q := by
    have : ξ₁ * (p + 1 / 2) ≤ ξ₁ * (q + 1 / 2) := by linarith
    linarith [le_of_mul_le_mul_left this hξ]
  have hq2 : q ≤ -2 := by
    have := (endBelow P W hψq).1.2
    linarith
  have fam : ∀ x : ℝ, x ≤ -1 → ∃ (U U1 : ℝ → ℝ) (ε c M γ : ℝ) (f : ℝ → ℂ) (Mf : ℝ),
      (CForce f (-(min x (-1))) Mf ∧
        (∀ η : ℝ, η ∉ ({x, x + 1, -1, 0, 1} : Set ℝ) → ContinuousAt f η) ∧
        (∀ η : ℝ, f η = ((linF (k - 1 / 4 * k) d x (fun x =>
          (GYc (1 / 4 * k) (b' * k) (1 / 10 * k) 0 (k - 1 / 4 * k) s (supP (1 / 4 * k) (b' * k) ζ₁ Ls Ms) f x).re) η : ℝ) : ℂ)) ∧
        U = (fun η => (GYc (1 / 4 * k) (b' * k) (1 / 10 * k) 0 (k - 1 / 4 * k) s (supP (1 / 4 * k) (b' * k) ζ₁ Ls Ms) f η).re)) ∧
      AffSol k (1 / 4 * k) (1 / 10 * k) (b' * k) x d ε ({x, x + 1, -1, 0, 1} : Set ℝ) U U1 ∧
      StepForce x γ M (affG1 k (1 / 4 * k) U) (affG1 k (1 / 4 * k) U1) (affG2 k (1 / 4 * k) d U) (affG2' k (1 / 4 * k) U1) ∧
      (∀ η, U η = c * (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) η).re
        + (invT (fun ξ => sfF x (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U) ξ / hC k (b' * k) ξ)
            (-(σ / 2 / 4)) η).re
        + (cTip k (b' * k) ξ₁ ζ₁ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) Lm (sfF x (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U))
            * UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) η).re
        + (I / cN (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) * ∫ s in Ioi (0 : ℝ),
            tipS ζ₁ (invT (fun ζ => sfF x (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U) ζ
              * RMq (qU k (b' * k) ξ₁) Lm ζ) (-3)) s
              * U1cF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) (η - s)).re) :=
    fun x hx => Ws.family' hK hKb hx d W hσs (by linarith) (by linarith)
  choose! U U1 ε c M γ f Mf hfam0 using fam
  have hfam := fun x hx => (hfam0 x hx).2
  have hsol : ∀ x ∈ Icc p q, AffSol k (1 / 4 * k) (1 / 10 * k) (b' * k) x d (ε x)
      ((fun x => ({x, x + 1, -1, 0, 1} : Set ℝ)) x) (U x) (U1 x) :=
    fun x hx => (hfam x (by linarith [hx.2])).1
  have hstr : ∀ x ∈ Icc p q, ∀ t, t ≤ 0 → |U x (t + 1) - U x t| ≤ (221 / 5 : ℝ) * d :=
    fun x hx => strain_apriori P W hσβ (hfam x (by linarith [hx.2])).1 hd hω0 hω hν hνb
      (hfam x (by linarith [hx.2])).2.1 (fun η _ => (hfam x (by linarith [hx.2])).2.2 η)
      (by linarith [hx.2])
  have hN : ∀ x ∈ Icc p q, ∀ t, p ≤ t → t ≤ q → |U x (t + 1) - U x t - d| ≤ (221 / 5 : ℝ) * d + d := by
    intro x hx t _ ht
    have a := abs_le.mp (hstr x hx t (by linarith))
    rw [abs_le]
    constructor <;> linarith
  have hM : ∀ x ∈ Icc p q, ∀ t, p ≤ t → t ≤ q + 1 → |U1 x t|
      ≤ (221 / 5 : ℝ) * d + 2 * (k * ((221 / 5 : ℝ) * d) + (k - 1 / 4 * k) * |d|) / (b' * k) :=
    fun x hx t _ ht => (hsol x hx).slope_abs_le (by linarith) hK.le hb0 (by linarith)
      (fun s _ hs => hstr x hx s (by linarith))
  have hpm : p ≤ -1 := by linarith
  have hqm : q ≤ -1 := by linarith
  have sa := signAbove P W hσβ (hfam p hpm).1 hd hω0 hω hν hνb (hfam p hpm).2.1
    (fun η _ => (hfam p hpm).2.2 η) hψp h0
  have sb := signBelow P W hσβ (hfam q hqm).1 hd hω0 hω hν hνb (hfam q hqm).2.1
    (fun η _ => (hfam q hqm).2.2 η) hψq
  rw [le_div_iff₀ hd] at sa
  rw [div_le_iff₀ hd] at sb
  obtain ⟨x, hx, hroot⟩ := crossing_root hpq hsol hK hKb hkp.le hb0.ne' hM hN
    (by nlinarith) (by nlinarith)
  have hxm : x ≤ -1 := by linarith [hx.2]
  refine ⟨x, U x, U1 x, ε x, c x, M x, γ x, f x, Mf x, (hfam0 x hxm).1, by linarith [hx.2], ?_, ?_, (hfam x hxm).1,
    (hfam x hxm).2.1, (hfam x hxm).2.2, hroot⟩
  · have : ξ₁ * (x + 1 / 2) ≤ ξ₁ * (q + 1 / 2) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hξ.le
    linarith
  · have : ξ₁ * (p + 1 / 2) ≤ ξ₁ * (x + 1 / 2) := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hξ.le
    linarith

end LatticeFracture.P9750

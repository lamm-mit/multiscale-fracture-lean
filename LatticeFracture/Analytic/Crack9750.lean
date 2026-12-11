/-
# Piece 9750: the supersonic crack on the first speed piece

Assembly.  `P9750.rootF` gives a constructed solution whose crossing strain is exactly `d`, with
its wave phase between the two trial phases.  The phase lies in one of the sub-ranges: there
either no root is possible (`excl…`), or the strain slope condition holds (`cut…` by the
free-body cut, `slope…` pointwise), so every bond behind the crossing position is stretched
beyond `d` and the window bonds are not (`AffSol.pattern_of_root`).  The bonds further right are
below `d` by `AffSol.mid_bonds` and `SupKData.right_bonds`.  With this sign pattern the linear
solution is a steady crack of the bilinear chain (`supersonic_crack_of_linear_force`).
-/
import LatticeFracture.Analytic.Root9750F
import LatticeFracture.Analytic.RightBonds
import LatticeFracture.Analytic.Str9750
import LatticeFracture.Fracture.MidBonds
import LatticeFracture.WienerHopf.SuperLinF
import LatticeFracture.Analytic.GlueAdm

import LatticeFracture.Analytic.D9750XL1
import LatticeFracture.Analytic.D9750XL2
import LatticeFracture.Analytic.D9750XL3
import LatticeFracture.Analytic.D9750XL4
import LatticeFracture.Analytic.D9750XL5
import LatticeFracture.Analytic.D9750XL6
import LatticeFracture.Analytic.D9750XL7
import LatticeFracture.Analytic.K9750KA
import LatticeFracture.Analytic.K9750KB
import LatticeFracture.Analytic.K9750KC
import LatticeFracture.Analytic.K9750KD
import LatticeFracture.Analytic.K9750KE
import LatticeFracture.Analytic.K9750KF
import LatticeFracture.Analytic.K9750KG
import LatticeFracture.Analytic.L9750R30
import LatticeFracture.Analytic.L9750RB
import LatticeFracture.Analytic.L9750RC
import LatticeFracture.Analytic.L9750RD
import LatticeFracture.Analytic.L9750RE
import LatticeFracture.Analytic.L9750RF
import LatticeFracture.Analytic.L9750RG
import LatticeFracture.Analytic.D9750XU1
import LatticeFracture.Analytic.D9750XU2
import LatticeFracture.Analytic.D9750XU3
import LatticeFracture.Analytic.D9750XU4
import LatticeFracture.Analytic.D9750XU5
import LatticeFracture.Analytic.D9750XU6
import LatticeFracture.Analytic.D9750XU7
import LatticeFracture.Analytic.D9750XU8
import LatticeFracture.Analytic.D9750XU9

namespace LatticeFracture.P9750

open Complex MeasureTheory Set Filter Topology

set_option maxHeartbeats 1600000 in
/-- **Glue admissibility at a root**: the tip spring is stretched (`U 0 < 0`) and every glue
spring ahead of the tip is stretched less than it (`SupKData.glue_admissible` with the boxes of
this piece). -/
theorem glue {k b' ξ₁ ζ₁ β σ ηs d ε cT rL rU Fn dn : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ} {Lm : ℂ → ℂ}
    (P : PieceB k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β (3798601 / 4000000 : ℝ) (3806401 / 4000000 : ℝ))
    (W : WHData k (b' * k) (1 / 10 * k) ξ₁ ζ₁ σ (0.08 + mobB β) (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) Lm)
    (h : AffSol k (1 / 4 * k) (1 / 10 * k) (b' * k) ηs d ε E U U1) (hηs : ηs ≤ -2) (hd : 0 < d)
    (a1 : rL * d ≤ -cT * ((1 / 10 * k) / (k - (b' * k)))) (a2 : -cT * ((1 / 10 * k) / (k - (b' * k))) ≤ rU * d)
    (a7 : restP U (fun t => (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) t).re) cT ηs (Fn * d) (dn * d))
    (hrL0 : (49 / 100 : ℝ) ≤ rL) (hrU0 : rU ≤ (71 / 100 : ℝ)) (hFn0 : 0 ≤ Fn) (hFn : Fn ≤ (23 / 2000 : ℝ))
    (hdn0 : 0 ≤ dn) (hdn : dn ≤ (1 / 5000 : ℝ)) :
    U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0 := by
  have hk := P.S.kd.hk
  have hkb := P.S.kd.hbk
  have hkp := P.S.kd.hkp
  have x := xi P
  have bt := beta P
  have r := rho P
  have hχ := chiS P
  have hp : 0 < ((1 / 10 * k) / (k - (b' * k))) := div_pos hkp (by linarith)
  have h0 : 0 ≤ (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) 0).re :=
    (abs_nonneg _).trans (W.re_UcF_ahead_le P.S.hβ (fun x => (P.S.Up_re' x).1)
      (fun x => (P.S.Up_re' x).2) le_rfl)
  have ht := tip P W h0
  have hh : harmR k (1 / 10 * k) β ≤ (2703 / 500000 : ℝ) * ((1 / 10 * k) / (k - (b' * k))) := by
    have := (harmR_div_le hk hkp hkb P.S.hβ P.hb1 bt.2.le).trans
      (by norm_num : (1 - (3798601 / 4000000 : ℝ)) * ((9181 / 10000 : ℝ) / (3 + (9181 / 10000 : ℝ))) / (1 - 0.158) / 2.592 ≤ (2703 / 500000 : ℝ))
    exact (div_le_iff₀ hp).mp this
  have a1' : (49 / 100 : ℝ) * d ≤ -cT * ((1 / 10 * k) / (k - (b' * k))) := (mul_le_mul_of_nonneg_right hrL0 hd.le).trans a1
  have a2' : -cT * ((1 / 10 * k) / (k - (b' * k))) ≤ (71 / 100 : ℝ) * d := a2.trans (mul_le_mul_of_nonneg_right hrU0 hd.le)
  exact P.S.glue_admissible W h hηs hd rfl a7 hdn0
    (βL := (2261 / 2500 : ℝ)) (βU := (9181 / 10000 : ℝ)) (ξL := (481 / 625 : ℝ)) (ξU := (1571 / 2000 : ℝ))
    (ρL := (1873 / 2500 : ℝ)) (ρU := (76437 / 100000 : ℝ)) (χL := (6743 / 10000 : ℝ)) (χU := (1477 / 2000 : ℝ))
    (tL := (43899 / 100000 : ℝ)) (rL := (49 / 100 : ℝ)) (rU := (71 / 100 : ℝ)) (hrU := (2703 / 500000 : ℝ)) (X := (3 / 10 : ℝ))
    (qX := (38121 / 50000 : ℝ)) (qB := (40551 / 100000 : ℝ)) (sL := (45777 / 50000 : ℝ)) (sU := (67321 / 100000 : ℝ)) (cU := (4883 / 6250 : ℝ))
    P.hb1 P.hb2 (by norm_num) (by norm_num) bt.1.le bt.2.le (by norm_num) x.1.le x.2.le (by norm_num)
    r.1 r.2 hχ.1 hχ.2 (by norm_num) ht.1 a1' a2' hh (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    hFn0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)

set_option maxHeartbeats 1600000 in
/-- The sign pattern at a root, from the slope condition and the size of the tip multiple. -/
theorem finish {k b' ξ₁ ζ₁ β σ ηs d ε cT rL rU Fn dn : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ} {Lm : ℂ → ℂ}
    (P : PieceB k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β (3798601 / 4000000 : ℝ) (3806401 / 4000000 : ℝ))
    (W : WHData k (b' * k) (1 / 10 * k) ξ₁ ζ₁ σ (0.08 + mobB β) (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) Lm)
    (h : AffSol k (1 / 4 * k) (1 / 10 * k) (b' * k) ηs d ε E U U1) (hd : 0 < d)
    (a1 : rL * d ≤ -cT * ((1 / 10 * k) / (k - (b' * k)))) (hrL : 0 ≤ rL) (a2 : -cT * ((1 / 10 * k) / (k - (b' * k))) ≤ rU * d) (hrU : rU ≤ 3 / 4)
    (a7 : restP U (fun t => (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) t).re) cT ηs (Fn * d) (dn * d)) (hFn : Fn ≤ 1 / 50) (hdn0 : 0 ≤ dn) (hdn : dn ≤ 1 / 500)
    (hψ2 : waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2) ≤ Real.pi + (69 / 500 : ℝ))
    (hpw : ∀ s, ηs + 1 ≤ s → s ≤ ηs + 2 → U1 (s + 1) - U1 s ≤ 0)
    (hbeh : ∀ η, η ≤ ηs → d ≤ U (η + 1) - U η)
    (hwin : ∀ η, ηs ≤ η → η ≤ ηs + 1 → U (η + 1) - U η ≤ d) (hηs : ηs ≤ -2)
    (hrL0 : (49 / 100 : ℝ) ≤ rL) (hrU0 : rU ≤ (71 / 100 : ℝ)) (hFn0 : 0 ≤ Fn) (hFn' : Fn ≤ (23 / 2000 : ℝ))
    (hdn' : dn ≤ (1 / 5000 : ℝ)) :
    ((∀ x, ηs ≤ x → U (x + 1) - U x ≤ d) ∧ (∀ x, x < ηs → d ≤ U (x + 1) - U x)) ∧
      (U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0) := by
  have hk := P.S.kd.hk
  have hkb := P.S.kd.hbk
  have hkp := P.S.kd.hkp
  have x := xi P
  have bt := beta P
  have r := rho P
  have hχ := chiS P
  have hp : 0 < ((1 / 10 * k) / (k - (b' * k))) := div_pos hkp (by linarith)
  have hπ2 := Real.pi_lt_d6
  have hπ1 := Real.pi_gt_d6
  have hπ : ξ₁ ≤ Real.pi := by linarith [x.2]
  have h0 : 0 ≤ (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) 0).re :=
    (abs_nonneg _).trans (W.re_UcF_ahead_le P.S.hβ (fun x => (P.S.Up_re' x).1)
      (fun x => (P.S.Up_re' x).2) le_rfl)
  have ht := tip P W h0
  have hh : harmR k (1 / 10 * k) β ≤ (2703 / 500000 : ℝ) * ((1 / 10 * k) / (k - (b' * k))) := by
    have := (harmR_div_le hk hkp hkb P.S.hβ P.hb1 bt.2.le).trans
      (by norm_num : (1 - (3798601 / 4000000 : ℝ)) * ((9181 / 10000 : ℝ) / (3 + (9181 / 10000 : ℝ))) / (1 - 0.158) / 2.592 ≤ (2703 / 500000 : ℝ))
    exact (div_le_iff₀ hp).mp this
  have hst := straddle P W
  have hmid := h.mid_bonds hpw (hwin (ηs + 1) (by linarith) le_rfl)
  have hright := P.S.right_bonds W hπ hd a7 (mul_nonneg hdn0 hd.le) rfl
    ((mul_nonneg hrL hd.le).trans a1) a2
    (mul_le_mul_of_nonneg_right hFn hd.le) (mul_le_mul_of_nonneg_right hdn hd.le) rfl
    (by linarith [hχ.1]) (cn := (17 / 100 : ℝ)) (by linarith [x.1]) (by norm_num) r.2 hh
    (fun s h1 h2 => (hst s h1 h2).2) (by norm_num) ht.2 (by norm_num)
    (by nlinarith) (by nlinarith) (by nlinarith)
  refine ⟨⟨fun y hy => ?_, fun y hy => hbeh y hy.le⟩,
    glue P W h hηs hd a1 a2 a7 hrL0 hrU0 hFn0 hFn' hdn0 hdn'⟩
  rcases le_total y (ηs + 1) with c1 | c1
  · exact hwin y hy c1
  rcases le_total y (ηs + 2) with c2 | c2
  · exact hmid y c1 c2
  · exact hright y c2


set_option maxHeartbeats 3200000 in
/-- **The sign pattern at every root** between the two trial phases. -/
theorem signs {k b' ξ₁ ζ₁ β σ ηs d ε γ M c ω ν : ℝ} {U U1 : ℝ → ℝ} {Lm : ℂ → ℂ}
    (P : PieceB k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β (3798601 / 4000000 : ℝ) (3806401 / 4000000 : ℝ))
    (W : WHData k (b' * k) (1 / 10 * k) ξ₁ ζ₁ σ (0.08 + mobB β) (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) Lm) (hσβ : σ ≤ β)
    (h : AffSol k (1 / 4 * k) (1 / 10 * k) (b' * k) ηs d ε ({ηs, ηs + 1, -1, 0, 1} : Set ℝ) U U1) (hd : 0 < d)
    (hω0 : 0 < ω) (hω : ω ^ 2 * (b' * k) = k) (hν : 0 < ν) (hνb : ν ^ 2 * (b' * k) = 2 * k)
    (hS : StepForce ηs γ M (affG1 k (1 / 4 * k) U) (affG1 k (1 / 4 * k) U1) (affG2 k (1 / 4 * k) d U) (affG2' k (1 / 4 * k) U1))
    (hdec : ∀ η, ηs + 1 ≤ η → U η = c * (UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) η).re
        + (invT (fun ξ => sfF ηs (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U) ξ / hC k (b' * k) ξ)
            (-(σ / 2 / 4)) η).re
        + (cTip k (b' * k) ξ₁ ζ₁ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) Lm (sfF ηs (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U))
            * UcF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) η).re
        + (I / cN (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) * ∫ s in Ioi (0 : ℝ),
            tipS ζ₁ (invT (fun ζ => sfF ηs (affG1 k (1 / 4 * k) U) (affG2 k (1 / 4 * k) d U) ζ
              * RMq (qU k (b' * k) ξ₁) Lm ζ) (-3)) s
              * U1cF k (b' * k) (1 / 10 * k) σ (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) (η - s)).re)
    (hψ1 : Real.pi - (641 / 625 : ℝ) ≤ waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2))
    (hψ2 : waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2) ≤ Real.pi + (5973 / 10000 : ℝ))
    (hroot : U (ηs + 1) - U ηs = d) (hηs : ηs ≤ -2) :
    ((∀ x, ηs ≤ x → U (x + 1) - U x ≤ d) ∧ (∀ x, x < ηs → d ≤ U (x + 1) - U x)) ∧
      (U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0) := by
  have g0 := hψ1
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (591 / 625 : ℝ)) with g1 | g1
  · exact (exclXL1 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g0
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (1107 / 1250 : ℝ)) with g2 | g2
  · exact (exclXL2 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g1
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (17 / 20 : ℝ)) with g3 | g3
  · exact (exclXL3 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g2
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (409 / 500 : ℝ)) with g4 | g4
  · exact (exclXL4 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g3
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (4 / 5 : ℝ)) with g5 | g5
  · exact (exclXL5 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g4
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (97 / 125 : ℝ)) with g6 | g6
  · exact (exclXL6 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g5
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (383 / 500 : ℝ)) with g7 | g7
  · exact (exclXL7 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g6
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (7 / 10 : ℝ)) with g8 | g8
  · obtain ⟨-, hpw, hbeh, hwin⟩ := cutKA P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataKA P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g7
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (63 / 100 : ℝ)) with g9 | g9
  · obtain ⟨-, hpw, hbeh, hwin⟩ := cutKB P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataKB P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g8
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (14 / 25 : ℝ)) with g10 | g10
  · obtain ⟨-, hpw, hbeh, hwin⟩ := cutKC P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataKC P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g9
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (49 / 100 : ℝ)) with g11 | g11
  · obtain ⟨-, hpw, hbeh, hwin⟩ := cutKD P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataKD P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g10
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (21 / 50 : ℝ)) with g12 | g12
  · obtain ⟨-, hpw, hbeh, hwin⟩ := cutKE P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataKE P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g11
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (17 / 50 : ℝ)) with g13 | g13
  · obtain ⟨-, hpw, hbeh, hwin⟩ := cutKF P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataKF P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g12
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (121 / 500 : ℝ)) with g14 | g14
  · obtain ⟨-, hpw, hbeh, hwin⟩ := cutKG P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataKG P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g13
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (21 / 500 : ℝ)) with g15 | g15
  · obtain ⟨-, hpw, hbeh, hwin⟩ := slopeR30 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataR30 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g14
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi - (1 / 25 : ℝ)) with g16 | g16
  · obtain ⟨-, hpw, hbeh, hwin⟩ := slopeRB P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataRB P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g15
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (3 / 50 : ℝ)) with g17 | g17
  · obtain ⟨-, hpw, hbeh, hwin⟩ := slopeRC P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataRC P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g16
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (1 / 10 : ℝ)) with g18 | g18
  · obtain ⟨-, hpw, hbeh, hwin⟩ := slopeRD P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataRD P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g17
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (3 / 25 : ℝ)) with g19 | g19
  · obtain ⟨-, hpw, hbeh, hwin⟩ := slopeRE P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataRE P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g18
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (13 / 100 : ℝ)) with g20 | g20
  · obtain ⟨-, hpw, hbeh, hwin⟩ := slopeRF P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataRF P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g19
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (69 / 500 : ℝ)) with g21 | g21
  · obtain ⟨-, hpw, hbeh, hwin⟩ := slopeRG P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    obtain ⟨a1, a2, -, -, -, -, a7⟩ := rootDataRG P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot
    exact finish P W h hd a1 (by norm_num) a2 (by norm_num) a7 (by norm_num) (by norm_num) (by norm_num) (by linarith) hpw hbeh hwin hηs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  clear g20
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (37 / 250 : ℝ)) with g22 | g22
  · exact (exclXU1 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g21
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (99 / 625 : ℝ)) with g23 | g23
  · exact (exclXU2 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g22
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (109 / 625 : ℝ)) with g24 | g24
  · exact (exclXU3 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g23
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (124 / 625 : ℝ)) with g25 | g25
  · exact (exclXU4 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g24
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (144 / 625 : ℝ)) with g26 | g26
  · exact (exclXU5 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g25
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (363 / 1250 : ℝ)) with g27 | g27
  · exact (exclXU6 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g26
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (463 / 1250 : ℝ)) with g28 | g28
  · exact (exclXU7 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g27
  rcases le_total (waveChi k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β - ξ₁ * (ηs + 1 / 2)) (Real.pi + (1201 / 2500 : ℝ)) with g29 | g29
  · exact (exclXU8 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim
  clear g28
  have g30 := hψ2
  exact (exclXU9 P W hσβ h hd hω0 hω hν hνb hS hdec (by linarith) (by linarith) hroot).elim

set_option maxHeartbeats 1600000 in
/-- **The supersonic crack on piece 9750**, given the kernel data. -/
theorem crack_of {m w k b' ξ₁ ζ₁ β σ d ω ν s Bt q0 : ℝ} {Lm Ls Ms : ℂ → ℂ}
    (P : PieceB k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β (3798601 / 4000000 : ℝ) (3806401 / 4000000 : ℝ))
    (W : WHData k (b' * k) (1 / 10 * k) ξ₁ ζ₁ σ (0.08 + mobB β) (LpS k (b' * k) (1 / 10 * k) ξ₁ ζ₁ β) Lm) (hσβ : σ ≤ β)
    (Ws : SupWH k (1 / 4 * k) (b' * k) (1 / 10 * k) ζ₁ s Bt q0 Ls Ms) (hσs : σ ≤ s / 4)
    (hd : 0 < d)
    (hω0 : 0 < ω) (hω : ω ^ 2 * (b' * k) = k) (hν : 0 < ν) (hνb : ν ^ 2 * (b' * k) = 2 * k)
    (hmw : b' * k = m * w ^ 2) :
    ∃ U U1 U2 : ℝ → ℝ, ∃ ηs : ℝ,
      SteadyNonlinearCrack (biharmonic k (1 / 4 * k) d hd.le) m (1 / 10 * k) w U U1 U2 ∧ ηs ≤ -2 ∧
      (∀ η, ηs ≤ η → U (η + 1) - U η ≤ d) ∧ (∀ η, η < ηs → d ≤ U (η + 1) - U η) ∧
      U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0 := by
  obtain ⟨ηs, U, U1, ε, c, M, γ, f, Mf, ⟨hf, hc, hself, hU⟩, hηs, hψ1, hψ2, hA, hS, hdec, hroot⟩ :=
    rootF P W hσβ Ws hσs hd hω0 hω hν hνb
  obtain ⟨⟨sa, sb⟩, hadm⟩ := signs P W hσβ hA hd hω0 hω hν hνb hS (fun η _ => hdec η) hψ1 hψ2 hroot hηs
  have hk := P.S.kd.hk
  subst hU
  simp only [hmw] at Ws hself sa sb hadm
  obtain ⟨U2, hcr⟩ := supersonic_crack_of_linear_force Ws (by linarith) hd.le hf
    (S := ({ηs, ηs + 1, -1, 0, 1} : Set ℝ)) (by simp) hc hself sa sb
  exact ⟨_, _, U2, ηs, hcr, hηs, sa, sb, hadm⟩

/-- **The supersonic crack on the first speed piece.**  For every `k > 0`, breaking stretch
`d > 0` and every speed with `0.94965025 k ≤ m w² ≤ 0.95160025 k` (speed between `0.9745` and
`0.9755` of the sound speed of the stiff branch; the soft branch has stiffness `k/4`, the
pinning springs `k/10`), the bilinear chain has a steady crack. -/
theorem crack {m w k d : ℝ} (hk : 0 < k) (hlo : (3798601 / 4000000 : ℝ) * k ≤ m * w ^ 2)
    (hhi : m * w ^ 2 ≤ (3806401 / 4000000 : ℝ) * k) (hd : 0 < d) :
    ∃ U U1 U2 : ℝ → ℝ, ∃ ηs : ℝ,
      SteadyNonlinearCrack (biharmonic k (1 / 4 * k) d hd.le) m (1 / 10 * k) w U U1 U2 ∧ ηs ≤ -2 ∧
      (∀ η, ηs ≤ η → U (η + 1) - U η ≤ d) ∧ (∀ η, η < ηs → d ≤ U (η + 1) - U η) ∧
      U 0 < 0 ∧ ∀ η, 0 < η → |U η| < -U 0 := by
  have hkp : 0 < 1 / 10 * k := by linarith
  have hhi' : m * w ^ 2 < k := by linarith
  have kd := kernelData_of_speed hk (by linarith : k / 4 ≤ m * w ^ 2) hhi' hkp
  obtain ⟨β, hβ, -, hroot⟩ := exists_beta hk hhi' hkp
  have S : SupKData k (m * w ^ 2) (1 / 10 * k) (freeWavenumber k m w)
      (bondedWavenumber k m (1 / 10 * k) w) β :=
    ⟨kd, hβ, hroot, by linarith, by linarith, by ring⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' * k = m * w ^ 2 := ⟨m * w ^ 2 / k, by field_simp⟩
  rw [← hb'] at S hlo hhi
  have P : PieceB k (b' * k) (1 / 10 * k) (freeWavenumber k m w)
      (bondedWavenumber k m (1 / 10 * k) w) β (3798601 / 4000000 : ℝ) (3806401 / 4000000 : ℝ) :=
    ⟨S, hlo, hhi⟩
  have bt := beta P
  obtain ⟨σ0, Lm, W0, hσ0⟩ := S.whData_sharp (by linarith [bt.1])
  obtain ⟨s, Bt, q0, Ls, Ms, Ws⟩ := S.kd.exists_supWH (k₁ := 1 / 4 * k) (by linarith) (by linarith)
  have hs := Ws.hs
  have W := W0.mono (σ' := min σ0 (s / 4)) (lt_min W0.hσ (by linarith)) (min_le_left _ _)
  have hb0 : 0 < b' * k := by linarith
  have hω : Real.sqrt (k / (b' * k)) ^ 2 * (b' * k) = k := by
    rw [Real.sq_sqrt (div_pos hk hb0).le]; exact div_mul_cancel₀ _ hb0.ne'
  have hν : Real.sqrt (2 * k / (b' * k)) ^ 2 * (b' * k) = 2 * k := by
    rw [Real.sq_sqrt (div_pos (by linarith) hb0).le]; exact div_mul_cancel₀ _ hb0.ne'
  exact crack_of P W ((min_le_left _ _).trans (hσ0.trans (by linarith))) Ws (min_le_right _ _) hd
    (Real.sqrt_pos.mpr (div_pos hk hb0)) hω (Real.sqrt_pos.mpr (div_pos (by linarith) hb0)) hν hb'

end LatticeFracture.P9750

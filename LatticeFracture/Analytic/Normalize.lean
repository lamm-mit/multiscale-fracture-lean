/-
# Normalization of the bound system

The relations of `BoundSys` are homogeneous in the stiffnesses `(k, k₁, kp, b)` and in the
strain scale `d`.  So a bound system with stiffness `k` and far strain `d` gives one with
stiffness `1` and far strain `1` for the unknowns divided by `d`; the generated numeric
passes are stated for the normalized system.
-/
import LatticeFracture.Analytic.BoundSys
import Mathlib.Tactic.FieldSimp

namespace LatticeFracture

open Filter Topology

variable {k d κ1 κp b' : ℝ} {WkL WkU WnL WnU : ℝ → Prop} {Rest : ℝ → ℝ → Prop}
  {r' p' e' u' : ℝ}
  {Ah Ch Gm rx sm smu Ev Mv rv am amu emn emx e1 rq w1 cc mF mC' H0p tF cF1 cF2 cC1 cC2n : ℝ}

theorem BoundSys.normalize
    (S : BoundSys k (κ1 * k) (κp * k) (b' * k) d WkL WkU WnL WnU Rest (r' * d) (p' * d)
      (e' * d) (u' * d) Ah Ch Gm rx sm smu Ev Mv rv am amu emn emx e1 rq w1 cc mF (mC' * k)
      H0p tF cF1 cF2 cC1 (cC2n / k)) (hk : 0 < k) (hd : 0 < d) :
    BoundSys 1 κ1 κp b' 1 (fun g => WkL (g * d)) (fun g => WkU (g * d))
      (fun g => WnL (g * d)) (fun g => WnU (g * d)) (fun F dc => Rest (F * d) (dc * d))
      r' p' e' u' Ah Ch Gm rx sm smu Ev Mv rv am amu emn emx e1 rq w1 cc mF mC'
      H0p tF cF1 cF2 cC1 cC2n := by
  have habs : ∀ x : ℝ, |x * d| = |x| * d := fun x => by rw [abs_mul, abs_of_pos hd]
  have hκ : κ1 * k / k = κ1 := by field_simp
  have up : ∀ {x y : ℝ}, x * d ≤ y * d → x ≤ y := fun h => le_of_mul_le_mul_right h hd
  have dn : ∀ {x y : ℝ}, x ≤ y → x * d ≤ y * d := fun h => mul_le_mul_of_nonneg_right h hd.le
  constructor
  · intro gL gU F dc h1 h2 h3
    obtain ⟨a1, a2⟩ := S.cross _ _ _ _ h1 h2 h3
    rw [habs] at a1 a2
    exact ⟨up (by linarith), up (by linarith)⟩
  · intro gL gU F dc h1 h2 h3
    obtain ⟨a1, a2⟩ := S.mult _ _ _ _ h1 h2 h3
    rw [habs, hκ] at a1 a2
    rw [div_one]
    exact ⟨up (by linarith), up (by linarith)⟩
  · intro gL F dc f1 qL ρ e1U M h1 h2 c1 c2 c3 c4 c5 c6 c7 c8 c9
    have c4' := mul_le_mul_of_nonneg_right (dn c4) hk.le
    refine S.winU (gL * d) (F * d) (dc * d) (f1 * d) (qL * d) (ρ * d) (e1U * d) (M * d) h1 h2
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := dn c1; linarith
    · rw [habs]; have := dn c2; linarith
    · rw [habs]; have := dn c3; linarith
    · linarith
    · rw [habs]; have := dn c5; linarith
    · exact dn c6
    · exact dn c7
    · have := dn c8; linarith
    · have := dn c9; linarith
  · intro gU F dc f1 qU ρ e1L m h1 h2 c1 c2 c3 c4 c5 c6 c7 c8 c9
    have c4' := mul_le_mul_of_nonneg_right (dn c4) hk.le
    refine S.winL (gU * d) (F * d) (dc * d) (f1 * d) (qU * d) (ρ * d) (e1L * d) (m * d) h1 h2
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := dn c1; linarith
    · rw [habs]; have := dn c2; linarith
    · rw [habs]; have := dn c3; linarith
    · linarith
    · rw [habs]; have := dn c5; linarith
    · exact dn c6
    · exact dn c7
    · have := dn c8; linarith
    · have := dn c9; linarith
  · intro hU g h1 c1 c2
    refine S.wakeU (hU * d) (g * d) h1 (by have := dn c1; linarith) ?_
    have e : ((b' * k - κ1 * k) * (e' * d) - (k - κ1 * k) * d / 2 + k * (hU * d + d) / 2)
        / (b' * k - κ1 * k / 2)
        = ((b' - κ1) * e' - (1 - κ1) * 1 / 2 + 1 * (hU + 1) / 2) / (b' - κ1 / 2) * d := by
      by_cases h0 : b' - κ1 / 2 = 0
      · have : b' * k - κ1 * k / 2 = 0 := by linear_combination k * h0
        rw [h0, this]; simp
      · have : b' * k - κ1 * k / 2 = k * (b' - κ1 / 2) := by ring
        rw [this]; field_simp
    rw [e]; have := dn c2; linarith
  · intro hL g h1 c1 c2
    refine S.wakeL (hL * d) (g * d) h1 (by have := dn c1; linarith) ?_
    have e : ((b' * k - κ1 * k) * (e' * d) - (k - κ1 * k) * d / 2 + k * (hL * d + d) / 2)
        / (b' * k - κ1 * k / 2)
        = ((b' - κ1) * e' - (1 - κ1) * 1 / 2 + 1 * (hL + 1) / 2) / (b' - κ1 / 2) * d := by
      by_cases h0 : b' - κ1 / 2 = 0
      · have : b' * k - κ1 * k / 2 = 0 := by linear_combination k * h0
        rw [h0, this]; simp
      · have : b' * k - κ1 * k / 2 = k * (b' - κ1 / 2) := by ring
        rw [this]; field_simp
    rw [e]; have := dn c2; linarith
  · intro F dc h1
    have a := S.mom _ _ h1
    have e : (b' * k - κ1 * k) * (e' * d) - (k - κ1 * k) * d + (k - b' * k) * (r' * d)
        = ((b' - κ1) * e' - (1 - κ1) * 1 + (1 - b') * r') * (k * d) := by ring
    rw [e, abs_mul, abs_of_pos (mul_pos hk hd)] at a
    exact le_of_mul_le_mul_right (by linarith) (mul_pos hk hd)
  · have a := S.ell
    have : ((b' - κ1) * e' ^ 2 - ((1 - κ1) * (1 ^ 2 - p' ^ 2) - κp * u' ^ 2)) * (k * d ^ 2) = 0 := by
      linear_combination a
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h (by positivity)
  · intro F dc h1
    have a := S.tip _ _ h1
    have e : u' * d + r' * d * H0p = (u' + r' * H0p) * d := by ring
    rw [e, habs] at a
    exact up (by linarith)
  · intro gL gU hL hU Δ G h1 h2 h3 h4 c1 c2 c3 c4 c5
    have a := S.rest (gL * d) (gU * d) (hL * d) (hU * d) (Δ * k * d) (G * d) h1 h2 h3 h4
      (by have := mul_le_mul_of_nonneg_right (dn c1) hk.le; linarith)
      (by have := mul_le_mul_of_nonneg_right (dn c2) hk.le; linarith)
      (by have := mul_le_mul_of_nonneg_right (dn c3) hk.le; linarith)
      (dn c4) (by have := dn c5; linarith)
    rw [habs] at a
    have e1 : cF1 * (G * d) + cF2 * (gU * d - gL * d) = (cF1 * G + cF2 * (gU - gL)) * d := by
      ring
    have e2 : cC1 * (|p'| * d) + cC2n / k * (Δ * k * d) = (cC1 * |p'| + cC2n * Δ) * d := by
      field_simp
    rw [e1, e2] at a
    exact a
  · intro F dc F' dc' h1 c1 c2
    exact S.restMono _ _ _ _ h1 (dn c1) (dn c2)
  · obtain ⟨G, h, a1, a2, a3, a4⟩ := S.apriori
    have e1 : ∀ x : ℝ, -(x / d) * d = -x := fun x => by field_simp
    have e2 : ∀ x : ℝ, x / d * d = x := fun x => by field_simp
    exact ⟨G / d, h / d, by rw [e1]; exact a1, by rw [e2]; exact a2, by rw [e1]; exact a3,
      by rw [e2]; exact a4⟩
  · exact fun g g' h c => S.wkLmono _ _ h (dn c)
  · exact fun g g' h c => S.wkUmono _ _ h (dn c)
  · exact fun g g' h c => S.wnLmono _ _ h (dn c)
  · exact fun g g' h c => S.wnUmono _ _ h (dn c)
  · exact fun u L hu h => S.wkLclosed _ _ (hu.mul_const d) h
  · exact fun u L hu h => S.wkUclosed _ _ (hu.mul_const d) h
  · exact fun u L hu h => S.wnLclosed _ _ (hu.mul_const d) h
  · exact fun u L hu h => S.wnUclosed _ _ (hu.mul_const d) h

end LatticeFracture

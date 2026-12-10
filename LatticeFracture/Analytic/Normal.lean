/-
# Normal form of the crossing-strain and multiple relations

Pure algebra: the two-sided bounds of `AffSol.crossing_bounds` and `AffSol.multiple_bounds_wt`,
with the strain integrals of the harmonic crack replaced by (multiple) × (explicit wave
coefficients) up to rests, divided by their positive prefactors.  `rh` is the unknown multiple
(times minus the drift), `E0`, `Ev`, `Es` the wave coefficients of the crossing bond and of
the two window kernels.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic

namespace LatticeFracture

theorem crossing_normal_lo {b k k₁ κ1 ω s N d φ rh glo : ℝ}
    {c eH Jv Js E0 Ev Es e0 ev es Mv Ms Wv Ws Gw GR : ℝ}
    (hb : 0 < b) (hN : 0 < N) (hω : 0 < ω) (hs : 0 ≤ s) (hk : ω ^ 2 * b = k)
    (hκ : κ1 * k = k₁)
    (h0 : |c * eH - rh * E0| ≤ e0) (hv : |c * Jv - rh * Ev| ≤ ev) (hs' : |c * Js - rh * Es| ≤ es)
    (hlo : b * N * ω * (c * eH - d) - Gw
        - k * s * (k * c * Jv - k * d * Mv - k₁ * glo * Mv + k * Wv) - b * s * GR
        - N * (k * c * Js - k * d * Ms - k₁ * glo * Ms + k * Ws) ≤ b * N * ω * φ) :
    rh * (E0 - ω * s * k / N * Ev - ω * Es) - d * (1 - ω * Ms - ω * s * k / N * Mv)
        + glo * κ1 * (ω * s * k / N * Mv + ω * Ms)
        - (e0 + ω * s * k / N * ev + ω * es + Gw / (b * N * ω) + ω * s * k / N * Wv
            + s * GR / (N * ω) + ω * Ws) ≤ φ := by
  have hpos : 0 < b * N * ω := by positivity
  have h0' := (abs_le.mp h0).1
  have hv' := (abs_le.mp hv).2
  have hs'' := (abs_le.mp hs').2
  have hkpos : 0 < k := by rw [← hk]; positivity
  refine le_of_mul_le_mul_left ?_ hpos
  refine le_trans ?_ hlo
  have e : b * N * ω * (rh * (E0 - ω * s * k / N * Ev - ω * Es)
        - d * (1 - ω * Ms - ω * s * k / N * Mv)
        + glo * κ1 * (ω * s * k / N * Mv + ω * Ms)
        - (e0 + ω * s * k / N * ev + ω * es + Gw / (b * N * ω) + ω * s * k / N * Wv
            + s * GR / (N * ω) + ω * Ws))
      = b * N * ω * (c * eH - d) - Gw
        - k * s * (k * c * Jv - k * d * Mv - k₁ * glo * Mv + k * Wv) - b * s * GR
        - N * (k * c * Js - k * d * Ms - k₁ * glo * Ms + k * Ws)
        - (b * N * ω * (c * eH - rh * E0 + e0) + k * k * s * (ev - (c * Jv - rh * Ev))
            + N * k * (es - (c * Js - rh * Es))) := by
    subst hk hκ
    field_simp
    ring
  rw [e]
  have t1 : 0 ≤ b * N * ω * (c * eH - rh * E0 + e0) := mul_nonneg hpos.le (by linarith)
  have t2 : 0 ≤ k * k * s * (ev - (c * Jv - rh * Ev)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hkpos.le hkpos.le) hs) (by linarith)
  have t3 : 0 ≤ N * k * (es - (c * Js - rh * Es)) :=
    mul_nonneg (mul_nonneg hN.le hkpos.le) (by linarith)
  linarith

theorem crossing_normal_hi {b k k₁ κ1 ω s N d φ rh ghi : ℝ}
    {c eH Jv Js E0 Ev Es e0 ev es Mv Ms Wv Ws Gw GR : ℝ}
    (hb : 0 < b) (hN : 0 < N) (hω : 0 < ω) (hs : 0 ≤ s) (hk : ω ^ 2 * b = k)
    (hκ : κ1 * k = k₁)
    (h0 : |c * eH - rh * E0| ≤ e0) (hv : |c * Jv - rh * Ev| ≤ ev) (hs' : |c * Js - rh * Es| ≤ es)
    (hhi : b * N * ω * φ ≤ b * N * ω * (c * eH - d) + Gw
        - k * s * (k * c * Jv - k * d * Mv - k₁ * ghi * Mv - k * Wv) + b * s * GR
        - N * (k * c * Js - k * d * Ms - k₁ * ghi * Ms - k * Ws)) :
    φ ≤ rh * (E0 - ω * s * k / N * Ev - ω * Es) - d * (1 - ω * Ms - ω * s * k / N * Mv)
        + ghi * κ1 * (ω * s * k / N * Mv + ω * Ms)
        + (e0 + ω * s * k / N * ev + ω * es + Gw / (b * N * ω) + ω * s * k / N * Wv
            + s * GR / (N * ω) + ω * Ws) := by
  have hpos : 0 < b * N * ω := by positivity
  have h0' := (abs_le.mp h0).2
  have hv' := (abs_le.mp hv).1
  have hs'' := (abs_le.mp hs').1
  have hkpos : 0 < k := by rw [← hk]; positivity
  refine le_of_mul_le_mul_left ?_ hpos
  refine le_trans hhi ?_
  have e : b * N * ω * (rh * (E0 - ω * s * k / N * Ev - ω * Es)
        - d * (1 - ω * Ms - ω * s * k / N * Mv)
        + ghi * κ1 * (ω * s * k / N * Mv + ω * Ms)
        + (e0 + ω * s * k / N * ev + ω * es + Gw / (b * N * ω) + ω * s * k / N * Wv
            + s * GR / (N * ω) + ω * Ws))
      = b * N * ω * (c * eH - d) + Gw
        - k * s * (k * c * Jv - k * d * Mv - k₁ * ghi * Mv - k * Wv) + b * s * GR
        - N * (k * c * Js - k * d * Ms - k₁ * ghi * Ms - k * Ws)
        + (b * N * ω * (e0 - (c * eH - rh * E0)) + k * k * s * (ev + (c * Jv - rh * Ev))
            + N * k * (es + (c * Js - rh * Es))) := by
    subst hk hκ
    field_simp
    ring
  rw [e]
  have t1 : 0 ≤ b * N * ω * (e0 - (c * eH - rh * E0)) := mul_nonneg hpos.le (by linarith)
  have t2 : 0 ≤ k * k * s * (ev + (c * Jv - rh * Ev)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hkpos.le hkpos.le) hs) (by linarith)
  have t3 : 0 ≤ N * k * (es + (c * Js - rh * Es)) :=
    mul_nonneg (mul_nonneg hN.le hkpos.le) (by linarith)
  linarith

/-- Normal form of the multiple relation (matched kernel). -/
theorem multiple_normal {b k k₁ κ1 d rh glo ghi c Jv Ev ev Mv Wv Gw GR : ℝ}
    (hk : 0 < k) (hκ : κ1 * k = k₁) (hv : |c * Jv - rh * Ev| ≤ ev)
    (hhi : k * (k * c * Jv - k * d * Mv - k₁ * ghi * Mv - k * Wv) ≤ b * Gw + b * GR)
    (hlo : -(b * Gw + b * GR) ≤ k * (k * c * Jv - k * d * Mv - k₁ * glo * Mv + k * Wv)) :
    rh * Ev ≤ (d + κ1 * ghi) * Mv + (ev + Wv + b * (Gw + GR) / k ^ 2)
    ∧ (d + κ1 * glo) * Mv - (ev + Wv + b * (Gw + GR) / k ^ 2) ≤ rh * Ev := by
  have h1 := (abs_le.mp hv).1
  have h2 := (abs_le.mp hv).2
  have hk2 : 0 < k ^ 2 := by positivity
  subst hκ
  constructor
  · refine le_of_mul_le_mul_left ?_ hk2
    have e : k ^ 2 * ((d + κ1 * ghi) * Mv + (ev + Wv + b * (Gw + GR) / k ^ 2))
        = k ^ 2 * ((d + κ1 * ghi) * Mv + ev + Wv) + (b * Gw + b * GR) := by
      field_simp
      ring
    rw [e]
    nlinarith
  · refine le_of_mul_le_mul_left ?_ hk2
    have e : k ^ 2 * ((d + κ1 * glo) * Mv - (ev + Wv + b * (Gw + GR) / k ^ 2))
        = k ^ 2 * ((d + κ1 * glo) * Mv - ev - Wv) - (b * Gw + b * GR) := by
      field_simp
      ring
    rw [e]
    nlinarith

end LatticeFracture

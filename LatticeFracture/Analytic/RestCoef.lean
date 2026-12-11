/-
# The rest coefficients of the bound system in terms of bounded quantities

`sysSm`, `sysSmu` (crossing relation) and `sysAm`, `sysAmu` (multiple relation) are bounded by
products of upper bounds of their constituents; the boundary term of the crossing relation is
written with the normalized quantity `sysGamN`.
-/
import LatticeFracture.Analytic.GreenBounds

namespace LatticeFracture

open Set Real

variable {k kp b b₀ ω ω₀ ηs L α β' : ℝ}

/-- Transfer of the end slope of the window companion. -/
theorem winV1_transfer' (hk : k ≠ 0) (hω : 0 < ω) (hωπ : ω ≤ π) (hω₀ : 0 < ω₀) (hω₀π : ω₀ ≤ π)
    (hωb : ω ^ 2 * b = k) (hωb₀ : ω₀ ^ 2 * b₀ = k) (hL : 1 ≤ L) (hab : |α| + |β'| = 1)
    {D ou : ℝ} (hD : |ω₀ ^ 2 - ω ^ 2| ≤ D) (hou : ω ≤ ou) :
    |winV1 k b ω ηs L α β' (ηs + 1) - winV1 k b₀ ω₀ ηs L α β' (ηs + 1)|
      ≤ D / 2 * (1 + ou ^ 2 / 2) := by
  have hΨ : ∀ t, ηs ≤ t → t ≤ ηs + 1 → |cubT L α β' (ηs + 1) (t + 1)| ≤ |α| + |β'| :=
    fun t h1 h2 => cubT_window_abs_le hL h1 h2
  have h := compV1_diff_end (a := ηs) hk hω hωπ hω₀ hω₀π hωb hωb₀ cubT_hasDerivAt
    cubT1_hasDerivAt cubT2_hasDerivAt cubT3_hasDerivAt hΨ
  rw [hab] at h
  unfold winV1
  refine h.trans ?_
  have h2 : ω ^ 2 ≤ ou ^ 2 := pow_le_pow_left₀ hω.le hou 2
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  calc |ω₀ ^ 2 - ω ^ 2| * (1 / 2) * (1 + ω ^ 2 / 2)
      ≤ D * (1 / 2) * (1 + ou ^ 2 / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hD (by norm_num)) (by linarith)
          (by positivity) (by positivity)
    _ = _ := by ring

/-- The normalized boundary coefficient of the crossing relation. -/
noncomputable def sysGamN (k b ω ηs L α β' : ℝ) : ℝ :=
  ω * (1 - cos ω)
    - (winV1 k b ω ηs L α β' (ηs + 1) - b / k * (β' - 2 * α / L)) * sin ω
      * (1 / (b / k * α - winV k b ω ηs L α β' (ηs + 1)))

theorem sysGam_div (hk : 0 < k) (hb : 0 < b) (hω : 0 < ω) (hN : 0 < sysN k b ω ηs L α β') :
    |sysGam k b ω ηs L α β'| / (b * sysN k b ω ηs L α β' * ω)
      = |sysGamN k b ω ηs L α β'| / ω := by
  have hNk := sysN_div (b := b) (ω := ω) (ηs := ηs) (L := L) (α := α) (β' := β') hk.ne'
  have e : sysGam k b ω ηs L α β' = b * sysN k b ω ηs L α β' * sysGamN k b ω ηs L α β' := by
    unfold sysGamN sysGam
    rw [← hNk]
    field_simp
  rw [e, abs_mul, abs_of_pos (mul_pos hb hN)]
  field_simp

theorem sysGamM_abs (hk : 0 < k) :
    |sysGamM k b ω ηs L α β'|
      = k * |b / k * (β' - 2 * α / L) - winV1 k b ω ηs L α β' (ηs + 1)| := by
  have e : sysGamM k b ω ηs L α β'
      = k * (b / k * (β' - 2 * α / L) - winV1 k b ω ηs L α β' (ηs + 1)) := by
    unfold sysGamM; field_simp
  rw [e, abs_mul, abs_of_pos hk]

/-- **Upper bound of the rest coefficient of the crossing relation** (weight `Wv`, `GR`, `Ws`
generic: used for both the exponential and the constant part). -/
theorem cross_rest_le {G A Wv s N GR Ws ol ou Au We su iu gE Wsu Gu : ℝ} (hol : 0 < ol)
    (hω1 : ol ≤ ω) (hω2 : ω ≤ ou) (hG : |G| ≤ Gu) (hA0 : 0 ≤ A) (hA : A ≤ Au) (hWv : Wv ≤ We)
    (hWe : 0 ≤ We) (hs0 : 0 ≤ s) (hs : s ≤ su) (hN : 0 < N) (hk : 0 < k) (hI : 1 / (N / k) ≤ iu)
    (hGR : GR / k ≤ gE) (hgE : 0 ≤ gE) (hWs : Ws ≤ Wsu) (hWsu : 0 ≤ Wsu) :
    |G| / ω + A * Wv + s * GR / (N * ω) + ω * Ws
      ≤ Gu / ol + Au * We + su * iu * gE / ol + ou * Wsu := by
  have hω : 0 < ω := lt_of_lt_of_le hol hω1
  have hGu : 0 ≤ Gu := (abs_nonneg _).trans hG
  have t1 : |G| / ω ≤ Gu / ol := div_le_div₀ hGu hG hol hω1
  have t2 : A * Wv ≤ Au * We := (mul_le_mul_of_nonneg_left hWv hA0).trans
    (mul_le_mul_of_nonneg_right hA hWe)
  have hNk : 0 < N / k := div_pos hN hk
  have hi0 : 0 ≤ 1 / (N / k) := by positivity
  have t3 : s * GR / (N * ω) ≤ su * iu * gE / ol := by
    have e : s * GR / (N * ω) = s * (1 / (N / k)) * (GR / k) / ω := by field_simp
    rw [e]
    have a1 : s * (1 / (N / k)) ≤ su * iu := mul_le_mul hs hI hi0 (hs0.trans hs)
    have a0 : 0 ≤ s * (1 / (N / k)) := mul_nonneg hs0 hi0
    have a2 : s * (1 / (N / k)) * (GR / k) ≤ su * iu * gE :=
      (mul_le_mul_of_nonneg_left hGR a0).trans (mul_le_mul_of_nonneg_right a1 hgE)
    have a3 : 0 ≤ su * iu * gE := mul_nonneg (a0.trans a1) hgE
    calc s * (1 / (N / k)) * (GR / k) / ω ≤ su * iu * gE / ω :=
          div_le_div_of_nonneg_right a2 hω.le
      _ ≤ su * iu * gE / ol := div_le_div_of_nonneg_left a3 hol hω1
  have t4 : ω * Ws ≤ ou * Wsu := (mul_le_mul_of_nonneg_left hWs hω.le).trans
    (mul_le_mul_of_nonneg_right hω2 hWsu)
  linarith

/-- **Upper bound of the rest coefficient of the multiple relation.** -/
theorem mult_rest_le {Wv GM GR We Bu Gu gE : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hB : b / k ≤ Bu)
    (hWv : Wv ≤ We) (hGM : |GM| ≤ k * Gu) (hGR : GR / k ≤ gE) (hgE : 0 ≤ gE) :
    Wv + b * (|GM| + GR) / k ^ 2 ≤ We + Bu * (Gu + gE) := by
  have e : b * (|GM| + GR) / k ^ 2 = b / k * (|GM| / k + GR / k) := by field_simp
  rw [e]
  have hGu : 0 ≤ Gu := by
    have := (abs_nonneg GM).trans hGM
    exact nonneg_of_mul_nonneg_right this hk
  have h1 : |GM| / k ≤ Gu := by rw [div_le_iff₀ hk]; linarith
  have hbk : 0 ≤ b / k := div_nonneg hb hk.le
  have h2 : b / k * (|GM| / k + GR / k) ≤ b / k * (Gu + gE) :=
    mul_le_mul_of_nonneg_left (by linarith) hbk
  have h3 : b / k * (Gu + gE) ≤ Bu * (Gu + gE) :=
    mul_le_mul_of_nonneg_right hB (by linarith)
  linarith

theorem sMs_le {ω ol cl : ℝ} (hol : 0 < ol) (hω : ol ≤ ω) (hc : cl ≤ cos ω) (hcl : cl ≤ 1)
    (ηs : ℝ) : sMs ω ηs ≤ (1 - cl) / ol := by
  have hω0 : 0 < ω := lt_of_lt_of_le hol hω
  have h := sMs_eq (ηs := ηs) hω0.ne'
  have e : sMs ω ηs = (1 - cos ω) / ω := by field_simp; linarith
  rw [e]
  exact div_le_div₀ (by linarith) (by linarith) hol hω

theorem abs_le_of_enc {x c r G : ℝ} (h : |x - c| ≤ r) (hG : |c| + r ≤ G) : |x| ≤ G := by
  have h1 : |x| ≤ |c| + |x - c| := by
    have := abs_add_le c (x - c)
    rwa [add_sub_cancel] at this
  linarith

end LatticeFracture

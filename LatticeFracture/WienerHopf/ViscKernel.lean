/-
# The Wiener–Hopf kernel of the chain with bond viscosity

With bond viscosity (`c = ν w > 0`) the symbol of the free chain is

  `hV ξ = 2 (k + i c ξ)(1 - cos ξ) - b ξ² = ξ² qV ξ`,

and `gV = k_p + hV` for the bonded chain.  For `c > 0` neither has a real zero except the
double zero of `hV` at the origin: the lattice waves are damped.  The kernel

  `MV = gV / (qV (ξ² + 1))`

avoids the negative real axis on the real line (its imaginary part has the sign of `-ξ`,
and where it is real it is positive), so its logarithm is defined on a strip and bounded
by `K / (1 + (Re ξ)²)` (`ViscData.kernel_strip`).  No real roots have to be divided out.
-/
import LatticeFracture.WienerHopf.Kernel
import Mathlib.Analysis.Real.Pi.Bounds

namespace LatticeFracture

open Complex Set Filter Topology Metric

/-- Parameters of the viscous chain: `b = m w²`, `c = ν w`. -/
structure ViscData (k b kp c : ℝ) : Prop where
  hk : 0 < k
  hb : 0 < b
  hbk : b < k
  hkp : 0 < kp
  hkpb : kp < 36 * b
  hc : 0 < c

/-- Symbol of the free viscous chain. -/
noncomputable def hV (k b c : ℝ) (ξ : ℂ) : ℂ :=
  2 * ((k : ℂ) + I * c * ξ) * (1 - Complex.cos ξ) - b * ξ ^ 2

/-- Symbol of the bonded viscous chain. -/
noncomputable def gV (k b kp c : ℝ) (ξ : ℂ) : ℂ := kp + hV k b c ξ

/-- `hV ξ = ξ² qV ξ`. -/
noncomputable def qV (k b c : ℝ) (ξ : ℂ) : ℂ := ((k : ℂ) + I * c * ξ) * sF ξ ^ 2 - b

/-- The kernel, normalised to tend to `1` at infinity and to be finite at the origin. -/
noncomputable def MV (k b kp c : ℝ) (ξ : ℂ) : ℂ := gV k b kp c ξ / (qV k b c ξ * (ξ ^ 2 + 1))

theorem two_one_sub_cos (ξ : ℂ) : 2 * (1 - Complex.cos ξ) = ξ ^ 2 * sF ξ ^ 2 := by
  have h := hC_eq 1 0 ξ
  unfold hC qF at h
  simp only [ofReal_one, ofReal_zero, mul_one, zero_mul, sub_zero, one_mul] at h
  exact h

theorem hV_eq (k b c : ℝ) (ξ : ℂ) : hV k b c ξ = ξ ^ 2 * qV k b c ξ := by
  unfold hV qV
  linear_combination ((k : ℂ) + I * c * ξ) * two_one_sub_cos ξ

theorem qV_differentiable (k b c : ℝ) : Differentiable ℂ (qV k b c) := by
  unfold qV
  have := sF_differentiable
  fun_prop

theorem hV_differentiable (k b c : ℝ) : Differentiable ℂ (hV k b c) := by unfold hV; fun_prop

theorem gV_differentiable (k b kp c : ℝ) : Differentiable ℂ (gV k b kp c) :=
  (differentiable_const _).add (hV_differentiable k b c)

theorem qV_zero (k b c : ℝ) : qV k b c 0 = k - b := by
  unfold qV; rw [sF_zero]; simp

theorem hV_ofReal (k b c x : ℝ) :
    hV k b c (x : ℂ) = ((2 * k * (1 - Real.cos x) - b * x ^ 2 : ℝ) : ℂ)
      + ((2 * c * x * (1 - Real.cos x) : ℝ) : ℂ) * I := by
  unfold hV
  rw [← Complex.ofReal_cos]
  push_cast
  ring

section data

variable {k b kp c : ℝ} (h : ViscData k b kp c)
include h

/-- For real `x ≠ 0`: if the damping term vanishes then `x² ≥ 36`. -/
theorem ViscData.sq_ge_of_cos_eq_one {x : ℝ} (hx : x ≠ 0) (hcos : Real.cos x = 1) :
    36 ≤ x ^ 2 := by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff x).mp hcos
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hx; rw [← hn]; simp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ n ^ 2 := by
      have := sq_nonneg n
      have h2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn0
      omega
    exact_mod_cast this
  have hπ := Real.pi_gt_three
  rw [← hn]
  have : (n * (2 * Real.pi)) ^ 2 = (n : ℝ) ^ 2 * (4 * Real.pi ^ 2) := by ring
  rw [this]
  nlinarith [sq_nonneg (Real.pi - 3)]

/-- On the real axis away from the origin the free symbol does not vanish. -/
theorem ViscData.hV_real_ne {x : ℝ} (hx : x ≠ 0) : hV k b c (x : ℂ) ≠ 0 := by
  intro h0
  rw [hV_ofReal] at h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add, zero_im, add_re, mul_re, sub_zero, zero_re] at him hre
  have hcos : Real.cos x = 1 := by
    have h1 : c * x * (1 - Real.cos x) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (mul_ne_zero h.hc.ne' hx)
    · linarith
  rw [hcos] at hre
  have : b * x ^ 2 = 0 := by linarith
  have hx2 : 0 < x ^ 2 := by positivity
  nlinarith [h.hb]

/-- On the real axis away from the origin, `1 + k_p / hV` avoids the negative real axis. -/
theorem ViscData.ratio_real_slit {x : ℝ} (hx : x ≠ 0) :
    1 + (kp : ℂ) / hV k b c (x : ℂ) ∈ slitPlane := by
  have hne := h.hV_real_ne hx
  set z : ℂ := hV k b c (x : ℂ) with hz
  have hzre : z.re = 2 * k * (1 - Real.cos x) - b * x ^ 2 := by
    rw [hz, hV_ofReal, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
  have hzim : z.im = 2 * c * x * (1 - Real.cos x) := by
    rw [hz, hV_ofReal, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
      mul_one, zero_add]
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hne
  have hdre : ((kp : ℂ) / z).re = kp * z.re / Complex.normSq z := by
    rw [Complex.div_re]; simp
  have hdim : ((kp : ℂ) / z).im = -(kp * z.im) / Complex.normSq z := by
    rw [Complex.div_im]; simp; ring
  rw [Complex.mem_slitPlane_iff]
  by_cases hcos : Real.cos x = 1
  · left
    have hx2 := h.sq_ge_of_cos_eq_one hx hcos
    have hre' : z.re = -(b * x ^ 2) := by rw [hzre, hcos]; ring
    have him' : z.im = 0 := by rw [hzim, hcos]; ring
    have hnsq : Complex.normSq z = (b * x ^ 2) ^ 2 := by
      rw [Complex.normSq_apply, hre', him']; ring
    rw [Complex.add_re, Complex.one_re, hdre, hre', hnsq]
    have hbx : 0 < b * x ^ 2 := mul_pos h.hb (by positivity)
    have e : kp * -(b * x ^ 2) / (b * x ^ 2) ^ 2 = -(kp / (b * x ^ 2)) := by
      field_simp
    rw [e]
    have : kp / (b * x ^ 2) < 1 := by
      rw [div_lt_one hbx]
      have := mul_le_mul_of_nonneg_left hx2 h.hb.le
      linarith [h.hkpb]
    linarith
  · right
    rw [Complex.add_im, Complex.one_im, zero_add, hdim]
    have h1 : 1 - Real.cos x ≠ 0 := fun h0 => hcos (by linarith)
    have hzim0 : z.im ≠ 0 := by
      rw [hzim]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h.hc.ne') hx) h1
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h.hkp.ne' hzim0)) hns.ne'

/-- `qV` has no zero on the real axis. -/
theorem ViscData.qV_real_ne (x : ℝ) : qV k b c (x : ℂ) ≠ 0 := by
  by_cases hx : x = 0
  · rw [hx, Complex.ofReal_zero, qV_zero]
    have : ((k : ℂ) - b) = ((k - b : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_ne_zero]
    linarith [h.hbk]
  · intro h0
    have := hV_eq k b c (x : ℂ)
    rw [h0, mul_zero] at this
    exact h.hV_real_ne hx this

/-- The kernel avoids the negative real axis on the real line. -/
theorem ViscData.MV_real_slit (x : ℝ) : MV k b kp c (x : ℂ) ∈ slitPlane := by
  by_cases hx : x = 0
  · unfold MV gV
    rw [hx, Complex.ofReal_zero, hV_eq, qV_zero]
    have e : ((kp : ℂ) + 0 ^ 2 * ((k : ℂ) - b)) / (((k : ℂ) - b) * (0 ^ 2 + 1))
        = ((kp / (k - b) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]
    exact ofReal_mem_slitPlane.mpr (div_pos h.hkp (by linarith [h.hbk]))
  · have hq := h.qV_real_ne x
    have hne := h.hV_real_ne hx
    have hs := h.ratio_real_slit hx
    have hx2 : (0 : ℝ) < x ^ 2 / (x ^ 2 + 1) := by positivity
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
    have hx1 : (x : ℂ) ^ 2 + 1 ≠ 0 := by
      have : ((x : ℂ) ^ 2 + 1) = ((x ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_ne_zero]; positivity
    have e : MV k b kp c (x : ℂ)
        = ((x ^ 2 / (x ^ 2 + 1) : ℝ) : ℂ) * (1 + (kp : ℂ) / hV k b c (x : ℂ)) := by
      unfold MV gV
      rw [hV_eq] at hne ⊢
      push_cast
      field_simp
      ring
    rw [e, Complex.mem_slitPlane_iff]
    rw [Complex.mem_slitPlane_iff] at hs
    rcases hs with hs | hs
    · left
      rw [Complex.re_ofReal_mul]
      exact mul_pos hx2 hs
    · right
      rw [Complex.im_ofReal_mul]
      exact mul_ne_zero hx2.ne' hs

/-- Far from the origin, in the strip `|Im ξ| ≤ 1/2`, the kernel is close to `1`. -/
theorem ViscData.far : ∃ X K₁ : ℝ, 1 ≤ X ∧ 0 ≤ K₁ ∧ ∀ ξ : ℂ, |ξ.im| ≤ 1 / 2 → X ≤ |ξ.re| →
    qV k b c ξ ≠ 0 ∧ ‖MV k b kp c ξ - 1‖ ≤ K₁ / ξ.re ^ 2 ∧ ‖MV k b kp c ξ - 1‖ ≤ 1 / 2 := by
  have hk := h.hk
  have hb := h.hb
  have hkp := h.hkp
  have hc := h.hc
  set Kn : ℝ := 4 * (kp + 2 * b) / b with hKn
  have hKn0 : 0 ≤ Kn := by positivity
  set X : ℝ := 2 + 32 * k / b + 32 * c / b + 2 * Kn with hX
  have hkb : 0 ≤ 32 * k / b := by positivity
  have hcb : 0 ≤ 32 * c / b := by positivity
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  refine ⟨X, Kn, hX1, hKn0, fun ξ him hre => ?_⟩
  set n : ℝ := ‖ξ‖ with hn
  have hren : |ξ.re| ≤ n := Complex.abs_re_le_norm ξ
  have hXn : X ≤ n := hre.trans hren
  have hn2' : 2 ≤ n := by rw [hX] at hXn; linarith
  have hn0 : 0 < n := by linarith
  have hnn : n ≤ n ^ 2 := by nlinarith
  have hre2 : 0 < ξ.re ^ 2 := by
    have : 0 < |ξ.re| := by linarith
    have := abs_pos.mp this
    positivity
  have hre2n : ξ.re ^ 2 ≤ n ^ 2 := by
    rw [← sq_abs ξ.re]
    exact pow_le_pow_left₀ (abs_nonneg _) hren 2
  have hN1 : 32 * k ≤ b * n ^ 2 := by
    have : 32 * k / b ≤ n ^ 2 := by rw [hX] at hXn; linarith
    rw [div_le_iff₀ hb] at this; linarith
  have hN2 : 32 * c * n ≤ b * n ^ 2 := by
    have : 32 * c / b ≤ n := by rw [hX] at hXn; linarith
    rw [div_le_iff₀ hb] at this
    nlinarith
  have hN3 : 2 * Kn ≤ n ^ 2 := by rw [hX] at hXn; linarith
  have hn2 : 0 < n ^ 2 := by positivity
  have nsq : ‖ξ ^ 2‖ = n ^ 2 := by rw [norm_pow]
  have hcosb : ‖2 * ((k : ℂ) + I * c * ξ) * (1 - Complex.cos ξ)‖ ≤ 8 * k + 8 * c * n := by
    rw [norm_mul, norm_mul]
    have h1 : ‖(2 : ℂ)‖ = 2 := by simp
    have h2 : ‖(k : ℂ) + I * c * ξ‖ ≤ k + c * n := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hk.le,
        Complex.norm_of_nonneg hc.le]
    have h3 : ‖1 - Complex.cos ξ‖ ≤ 4 := by
      have := norm_sub_le (1 : ℂ) (Complex.cos ξ)
      have := norm_cos_le_three him
      simp only [norm_one] at *
      linarith
    rw [h1]
    have h4 : 0 ≤ k + c * n := by positivity
    nlinarith [norm_nonneg ((k : ℂ) + I * c * ξ), norm_nonneg (1 - Complex.cos ξ),
      mul_le_mul h2 h3 (norm_nonneg _) h4]
  have hbξ : ‖(b : ℂ) * ξ ^ 2‖ = b * n ^ 2 := by
    rw [norm_mul, nsq, Complex.norm_of_nonneg hb.le]
  have hV_lo : b / 2 * n ^ 2 ≤ ‖hV k b c ξ‖ := by
    have : ‖(b : ℂ) * ξ ^ 2‖ - ‖2 * ((k : ℂ) + I * c * ξ) * (1 - Complex.cos ξ)‖
        ≤ ‖hV k b c ξ‖ := by
      unfold hV
      have := norm_sub_norm_le ((b : ℂ) * ξ ^ 2) (2 * ((k : ℂ) + I * c * ξ) * (1 - Complex.cos ξ))
      rw [← norm_neg (2 * ((k : ℂ) + I * c * ξ) * (1 - Complex.cos ξ) - (b : ℂ) * ξ ^ 2), neg_sub]
      exact this
    rw [hbξ] at this
    nlinarith
  have hV_hi : ‖hV k b c ξ‖ ≤ 2 * b * n ^ 2 := by
    have : ‖hV k b c ξ‖ ≤ ‖2 * ((k : ℂ) + I * c * ξ) * (1 - Complex.cos ξ)‖ + ‖(b : ℂ) * ξ ^ 2‖ := by
      unfold hV; exact norm_sub_le _ _
    rw [hbξ] at this
    nlinarith
  have hq_norm : ‖hV k b c ξ‖ = n ^ 2 * ‖qV k b c ξ‖ := by
    rw [hV_eq, norm_mul, nsq]
  have hq_lo : b / 2 ≤ ‖qV k b c ξ‖ := by
    have : b / 2 * n ^ 2 ≤ n ^ 2 * ‖qV k b c ξ‖ := by rw [← hq_norm]; exact hV_lo
    by_contra hcon
    push Not at hcon
    nlinarith
  have hq_hi : ‖qV k b c ξ‖ ≤ 2 * b := by
    have : n ^ 2 * ‖qV k b c ξ‖ ≤ 2 * b * n ^ 2 := by rw [← hq_norm]; exact hV_hi
    by_contra hcon
    push Not at hcon
    nlinarith
  have hq0 : qV k b c ξ ≠ 0 := by
    rw [← norm_pos_iff]; linarith
  have hE_lo : n ^ 2 / 2 ≤ ‖ξ ^ 2 + 1‖ := by
    have := norm_sub_norm_le (ξ ^ 2) (-1 : ℂ)
    rw [nsq, norm_neg, norm_one, sub_neg_eq_add] at this
    nlinarith
  have hE : ξ ^ 2 + 1 ≠ 0 := by
    rw [← norm_pos_iff]; linarith
  refine ⟨hq0, ?_⟩
  have hM : MV k b kp c ξ - 1 = ((kp : ℂ) - qV k b c ξ) / (qV k b c ξ * (ξ ^ 2 + 1)) := by
    unfold MV gV
    rw [div_sub_one (mul_ne_zero hq0 hE), hV_eq]
    congr 1; ring
  have hnum : ‖(kp : ℂ) - qV k b c ξ‖ ≤ kp + 2 * b := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_of_nonneg hkp.le]; linarith
  have hden : b / 2 * (n ^ 2 / 2) ≤ ‖qV k b c ξ * (ξ ^ 2 + 1)‖ := by
    rw [norm_mul]
    exact mul_le_mul hq_lo hE_lo (by positivity) (norm_nonneg _)
  have hbound : ‖MV k b kp c ξ - 1‖ ≤ Kn / n ^ 2 := by
    rw [hM, norm_div]
    have hd0 : 0 < b / 2 * (n ^ 2 / 2) := by positivity
    calc ‖(kp : ℂ) - qV k b c ξ‖ / ‖qV k b c ξ * (ξ ^ 2 + 1)‖
        ≤ (kp + 2 * b) / (b / 2 * (n ^ 2 / 2)) := div_le_div₀ (by positivity) hnum hd0 hden
      _ = Kn / n ^ 2 := by rw [hKn]; field_simp; ring
  constructor
  · exact hbound.trans (div_le_div_of_nonneg_left hKn0 hre2 hre2n)
  · refine hbound.trans ?_
    rw [div_le_iff₀ hn2]
    linarith

/-- **The viscous kernel on a strip.**  There is a strip `|Im ξ| ≤ σ` on which `qV` does not
vanish and the logarithm of the kernel is defined and bounded by `K / (1 + (Re ξ)²)`. -/
theorem ViscData.kernel_strip : ∃ σ K : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ ∀ ξ : ℂ, |ξ.im| ≤ σ →
    qV k b c ξ ≠ 0 ∧ MV k b kp c ξ ∈ slitPlane ∧
      ‖Complex.log (MV k b kp c ξ)‖ ≤ K / (1 + ξ.re ^ 2) := by
  obtain ⟨X, K₁, hX1, hK₁, hfar⟩ := h.far
  set U₀ : Set ℂ := {ξ : ℂ | qV k b c ξ * (ξ ^ 2 + 1) ≠ 0} with hU₀
  have hden_cont : Continuous fun ξ : ℂ => qV k b c ξ * (ξ ^ 2 + 1) :=
    (qV_differentiable k b c).continuous.mul (by fun_prop)
  have hU₀open : IsOpen U₀ := isOpen_ne_fun hden_cont continuous_const
  have hMcont : ContinuousOn (MV k b kp c) U₀ := by
    unfold MV
    exact (gV_differentiable k b kp c).continuous.continuousOn.div hden_cont.continuousOn
      fun ξ hξ => hξ
  set O : Set ℂ := U₀ ∩ MV k b kp c ⁻¹' slitPlane with hO
  have hOopen : IsOpen O := hMcont.isOpen_inter_preimage hU₀open isOpen_slitPlane
  set Kset : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (-X) X with hKset
  have hKc : IsCompact Kset := isCompact_Icc.image continuous_ofReal
  have hKO : Kset ⊆ O := by
    rintro _ ⟨x, -, rfl⟩
    refine ⟨?_, h.MV_real_slit x⟩
    show qV k b c (x : ℂ) * ((x : ℂ) ^ 2 + 1) ≠ 0
    refine mul_ne_zero (h.qV_real_ne x) ?_
    have : ((x : ℂ) ^ 2 + 1) = ((x ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_ne_zero]; positivity
  obtain ⟨δ, hδ, hδO⟩ := hKc.exists_cthickening_subset_open hOopen hKO
  set σ : ℝ := min δ (1 / 2) with hσ
  have hσ0 : 0 < σ := lt_min hδ (by norm_num)
  have hσδ : σ ≤ δ := min_le_left _ _
  have hσh : σ ≤ 1 / 2 := min_le_right _ _
  set R : Set ℂ := Icc (-X) X ×ℂ Icc (-σ) σ with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRO : R ⊆ O := by
    intro ξ hξ
    apply hδO
    have hre : ξ.re ∈ Icc (-X) X := hξ.1
    have him : ξ.im ∈ Icc (-σ) σ := hξ.2
    refine mem_cthickening_of_dist_le ξ (ξ.re : ℂ) δ Kset ⟨ξ.re, hre, rfl⟩ ?_
    rw [Complex.dist_eq]
    have e : ξ - (ξ.re : ℂ) = (ξ.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨him.1, him.2⟩).trans hσδ
  have hlogc : ContinuousOn (fun ξ => Complex.log (MV k b kp c ξ)) R :=
    (hMcont.mono fun ξ hξ => (hRO hξ).1).clog fun ξ hξ => (hRO hξ).2
  obtain ⟨B, hB⟩ := hRc.exists_bound_of_continuousOn hlogc
  have hB0 : 0 ≤ B := by
    have h0 : (0 : ℂ) ∈ R := by
      refine ⟨?_, ?_⟩
      · show (0 : ℂ).re ∈ Icc (-X) X
        simp; linarith
      · show (0 : ℂ).im ∈ Icc (-σ) σ
        simp; linarith
    exact (norm_nonneg _).trans (hB 0 h0)
  refine ⟨σ, max (B * (1 + X ^ 2)) (3 * K₁), hσ0, hσh, fun ξ him => ?_⟩
  by_cases hre : X ≤ |ξ.re|
  · obtain ⟨hH, hb1, hb2⟩ := hfar ξ (him.trans hσh) hre
    refine ⟨hH, ?_, ?_⟩
    · have : MV k b kp c ξ = 1 + (MV k b kp c ξ - 1) := by ring
      rw [this]
      exact mem_slitPlane_of_norm_lt_one (by linarith)
    · have hlog := Complex.norm_log_one_add_half_le_self hb2
      have e : (1 : ℂ) + (MV k b kp c ξ - 1) = MV k b kp c ξ := by ring
      rw [e] at hlog
      have hx2 : 1 ≤ ξ.re ^ 2 := by
        have : 1 ≤ |ξ.re| := hX1.trans hre
        rw [← sq_abs]; nlinarith
      have h1 : K₁ / ξ.re ^ 2 ≤ 2 * K₁ / (1 + ξ.re ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc ‖Complex.log (MV k b kp c ξ)‖ ≤ 3 / 2 * ‖MV k b kp c ξ - 1‖ := hlog
        _ ≤ 3 / 2 * (2 * K₁ / (1 + ξ.re ^ 2)) := by
            gcongr; exact hb1.trans h1
        _ = 3 * K₁ / (1 + ξ.re ^ 2) := by ring
        _ ≤ max (B * (1 + X ^ 2)) (3 * K₁) / (1 + ξ.re ^ 2) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hre' : |ξ.re| < X := not_le.mp hre
    have hξR : ξ ∈ R :=
      ⟨⟨(abs_lt.mp hre').1.le, (abs_lt.mp hre').2.le⟩, ⟨(abs_le.mp him).1, (abs_le.mp him).2⟩⟩
    have hξO := hRO hξR
    refine ⟨fun h0 => hξO.1 (by rw [h0, zero_mul]), hξO.2, ?_⟩
    have hx2 : ξ.re ^ 2 ≤ X ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre'.le 2
    calc ‖Complex.log (MV k b kp c ξ)‖ ≤ B := hB ξ hξR
      _ ≤ B * (1 + X ^ 2) / (1 + ξ.re ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ max (B * (1 + X ^ 2)) (3 * K₁) / (1 + ξ.re ^ 2) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

end data

end LatticeFracture

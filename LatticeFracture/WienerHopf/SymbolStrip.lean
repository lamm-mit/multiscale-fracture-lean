/-
# The free-chain symbol off the real axis

`hC k b ξ = 2k(1 - cos ξ) - b ξ²`.  With `z = ξ/2` a zero satisfies `sin² z = (b/k) z²`, hence
`sin z = c z` with `c` real, and real and imaginary part give
`v sin u cosh v = u cos u sinh v` (`z = u + i v`).  For `0 < |u| < π`, `v ≠ 0` this is
impossible (`u cos u < sin u`, `sinh v < v cosh v`): the symbol has no zero with
`|Re ξ| < 2π` off the real axis.  For `0.81 k ≤ b < k` it has no zero at all in
`0 < |Im ξ| ≤ 3`, and on the line `Im ξ = 3`

  `|hC k b (x + 3 i)| ≥ k (6 + 0.28 x²)`.
-/
import LatticeFracture.WienerHopf.Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace LatticeFracture

open Complex

/-! ### Elementary inequalities -/

theorem sinh_lt_mul_cosh {v : ℝ} (hv : 0 < v) : Real.sinh v < v * Real.cosh v := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * Real.cosh x - Real.sinh x)
      (x * Real.sinh x) x := by
    intro x
    have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    refine h.congr_deriv ?_
    simp
  have hmono : StrictMonoOn (fun x : ℝ => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
  have := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hv.le) hv
  simp at this
  linarith

theorem mul_cos_lt_sin {u : ℝ} (h0 : 0 < u) (hπ : u < Real.pi) :
    u * Real.cos u < Real.sin u := by
  rcases lt_or_ge u (Real.pi / 2) with h | h
  · have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have := Real.lt_tan h0 h
    rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
  · have hc : Real.cos u ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    nlinarith [mul_nonneg h0.le (neg_nonneg.mpr hc)]

/-- The phase relation of a zero cannot hold for `0 < u < π`, `0 < v`. -/
theorem phase_ne {u v : ℝ} (h0 : 0 < u) (hπ : u < Real.pi) (hv : 0 < v) :
    u * Real.cos u * Real.sinh v < v * Real.sin u * Real.cosh v := by
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hsh : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv
  have h1 := mul_lt_mul_of_pos_right (mul_cos_lt_sin h0 hπ) hsh
  have h2 := mul_lt_mul_of_pos_left (sinh_lt_mul_cosh hv) hs
  nlinarith

theorem phase_ne' {u v : ℝ} (hu : u ≠ 0) (hπ : |u| < Real.pi) (hv : v ≠ 0) :
    u * Real.cos u * Real.sinh v ≠ v * Real.sin u * Real.cosh v := by
  have key := phase_ne (abs_pos.mpr hu) hπ (abs_pos.mpr hv)
  intro h
  rcases abs_cases u with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases v with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
    rw [e1, e2] at key <;>
    (try simp only [Real.cos_neg, Real.sin_neg, Real.sinh_neg, Real.cosh_neg] at key) <;>
    nlinarith

theorem exp_three_bounds : 20.0855 < Real.exp 3 ∧ Real.exp 3 < 20.0856 := by
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have a1 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
  have a2 : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h2.le 3
  rw [h3]
  constructor
  · refine lt_of_lt_of_le ?_ a1; norm_num
  · refine lt_of_le_of_lt a2 ?_; norm_num

theorem sinh_cosh_three : 10.017 ≤ Real.sinh 3 ∧ Real.cosh 3 ≤ 10.068 := by
  obtain ⟨h1, h2⟩ := exp_three_bounds
  have hn : Real.exp (-3) ≤ 0.04979 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
    refine le_trans ?_ h1.le
    norm_num
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith

/-! ### The symbol on a horizontal line -/

theorem hC_scale {k : ℝ} (hk : k ≠ 0) (b : ℝ) (ξ : ℂ) : hC k b ξ = k * hC 1 (b / k) ξ := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  unfold hC
  push_cast
  field_simp

theorem hC_line (b x y : ℝ) : hC 1 b (x + y * I)
    = ((2 - 2 * Real.cos x * Real.cosh y - b * (x ^ 2 - y ^ 2) : ℝ) : ℂ)
      + ((2 * Real.sin x * Real.sinh y - 2 * b * x * y : ℝ) : ℂ) * I := by
  unfold hC
  rw [Complex.cos_add_mul_I]
  push_cast
  linear_combination (-(b : ℂ) * y ^ 2) * Complex.I_sq

theorem norm_cos_line (x y : ℝ) :
    ‖Complex.cos (x + y * I)‖ ^ 2 = Real.cos x ^ 2 + Real.sinh y ^ 2 := by
  rw [Complex.cos_add_mul_I]
  have e : Complex.cos x * Complex.cosh y - Complex.sin x * Complex.sinh y * I
      = ((Real.cos x * Real.cosh y : ℝ) : ℂ) + ((-(Real.sin x * Real.sinh y) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h1 := Real.cosh_sq y
  have h2 := Real.sin_sq_add_cos_sq x
  linear_combination Real.cos x ^ 2 * h1 + Real.sinh y ^ 2 * h2

theorem sinh_le_norm_cos (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Real.sinh y ≤ ‖Complex.cos (x + y * I)‖ := by
  rw [← sq_le_sq₀ (Real.sinh_nonneg_iff.mpr hy) (norm_nonneg _), norm_cos_line]
  nlinarith [sq_nonneg (Real.cos x)]

theorem norm_cos_le_cosh (x y : ℝ) : ‖Complex.cos (x + y * I)‖ ≤ Real.cosh y := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos y).le, norm_cos_line, Real.cosh_sq]
  nlinarith [Real.cos_sq_le_one x]

/-! ### No zeros off the real axis -/

/-- No zero with `|Re ξ| < 2π` off the real axis (`0 < b < k`, here `k = 1`). -/
theorem hC_one_ne_zero_of_re_lt {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {ξ : ℂ} (him : ξ.im ≠ 0)
    (hre : |ξ.re| < 2 * Real.pi) : hC 1 b ξ ≠ 0 := by
  intro h
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ξ.re / 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ξ.im / 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (u : ℂ) + (v : ℂ) * I := ⟨_, rfl⟩
  have hξ : ξ = 2 * z := by
    rw [hz, hu, hv]
    apply Complex.ext <;> simp <;> ring
  have hv0 : v ≠ 0 := by rw [hv]; exact div_ne_zero him two_ne_zero
  have huπ : |u| < Real.pi := by
    rw [hu, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt b := ⟨_, rfl⟩
  have hc2 : c ^ 2 = b := by rw [hc]; exact Real.sq_sqrt hb.le
  have hc1 : c < 1 := by
    rw [hc]; exact (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.sqrt_nonneg b
  -- factorization
  have hfac : (Complex.sin z - c * z) * (Complex.sin z + c * z) = 0 := by
    have h' := h
    unfold hC at h'
    rw [hξ, Complex.cos_two_mul] at h'
    have hs := Complex.sin_sq_add_cos_sq z
    have hcc : ((c : ℂ)) ^ 2 = (b : ℂ) := by rw [← ofReal_pow, hc2]
    push_cast at h'
    linear_combination (1 / 4 : ℂ) * h' + hs - z ^ 2 * hcc
  -- `sin z = s z` with `s` real, `|s| < 1`
  obtain ⟨s, hs1, hsz⟩ : ∃ s : ℝ, |s| < 1 ∧ Complex.sin z = s * z := by
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact ⟨c, by rw [abs_of_nonneg hc0]; exact hc1, sub_eq_zero.mp h1⟩
    · refine ⟨-c, by rw [abs_neg, abs_of_nonneg hc0]; exact hc1, ?_⟩
      push_cast
      linear_combination h1
  rw [hz, Complex.sin_add_mul_I] at hsz
  have e1 : Complex.sin u * Complex.cosh v + Complex.cos u * Complex.sinh v * I
      = ((Real.sin u * Real.cosh v : ℝ) : ℂ) + ((Real.cos u * Real.sinh v : ℝ) : ℂ) * I := by
    push_cast; ring
  have e2 : (s : ℂ) * ((u : ℂ) + (v : ℂ) * I) = ((s * u : ℝ) : ℂ) + ((s * v : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e1, e2] at hsz
  have hre' := congrArg Complex.re hsz
  have him' := congrArg Complex.im hsz
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add] at hre' him'
  by_cases hu0 : u = 0
  · -- on the imaginary axis `sinh v = s v`
    rw [hu0, Real.cos_zero, one_mul] at him'
    rcases lt_or_gt_of_ne hv0 with hneg | hpos
    · have := Real.sinh_lt_self_iff.mpr hneg
      nlinarith [abs_lt.mp hs1]
    · have := Real.self_lt_sinh_iff.mpr hpos
      nlinarith [abs_lt.mp hs1]
  · refine phase_ne' hu0 huπ hv0 ?_
    linear_combination (u : ℝ) * him' - v * hre'

/-- **Zero-free strip**: for `0.81 ≤ b < 1` the free-chain symbol has no zero with
`0 < |Im ξ| ≤ 3`. -/
theorem hC_one_ne_zero_strip {b : ℝ} (hb : 81 / 100 ≤ b) (hb1 : b < 1) {ξ : ℂ} (him : ξ.im ≠ 0)
    (h3 : |ξ.im| ≤ 3) : hC 1 b ξ ≠ 0 := by
  rcases lt_or_ge |ξ.re| (2 * Real.pi) with hre | hre
  · exact hC_one_ne_zero_of_re_lt (by linarith) hb1 him hre
  intro h
  unfold hC at h
  have hcos : ‖Complex.cos ξ‖ ≤ 10.068 := by
    have e : ξ = (ξ.re : ℂ) + (ξ.im : ℂ) * I := (Complex.re_add_im ξ).symm
    rw [e]
    refine (norm_cos_le_cosh _ _).trans (le_trans ?_ sinh_cosh_three.2)
    rw [Real.cosh_le_cosh]
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hξ2 : (b : ℂ) * ξ ^ 2 = 2 - 2 * Complex.cos ξ := by
    push_cast at h
    linear_combination -h
  have hn := congrArg norm hξ2
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ b)] at hn
  have hle : ‖(2 : ℂ) - 2 * Complex.cos ξ‖ ≤ 2 + 2 * ‖Complex.cos ξ‖ := by
    calc ‖(2 : ℂ) - 2 * Complex.cos ξ‖ ≤ ‖(2 : ℂ)‖ + ‖2 * Complex.cos ξ‖ := norm_sub_le _ _
      _ = 2 + 2 * ‖Complex.cos ξ‖ := by rw [norm_mul]; norm_num
  have hre2 : (2 * Real.pi) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have h1 : |ξ.re| ≤ ‖ξ‖ := Complex.abs_re_le_norm ξ
    exact pow_le_pow_left₀ (by positivity) (hre.trans h1) 2
  have hπ := Real.pi_gt_d4
  nlinarith [sq_nonneg (Real.pi - 3.1415), norm_nonneg ξ]

/-! ### Lower bound on the line `Im ξ = 3` -/

set_option maxHeartbeats 1000000 in
/-- **Lower bound on the line** `Im ξ = 3`, for `0.81 ≤ b ≤ 0.98`. -/
theorem hC_one_line3_lower {b : ℝ} (hb : 81 / 100 ≤ b) (hb2 : b ≤ 49 / 50) (x : ℝ) :
    6 + 0.28 * x ^ 2 ≤ ‖hC 1 b ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖ := by
  obtain ⟨hS, hC3⟩ := sinh_cosh_three
  have hSC : Real.sinh 3 < Real.cosh 3 := Real.sinh_lt_cosh 3
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = |x| := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact abs_nonneg x
  have hXsq : X ^ 2 = x ^ 2 := by rw [hX, sq_abs]
  have hline := hC_line b x 3
  have hre : (hC 1 b ((x : ℂ) + ((3 : ℝ) : ℂ) * I)).re
      = 2 - 2 * Real.cos X * Real.cosh 3 - b * (X ^ 2 - 3 ^ 2) := by
    rw [hline, hXsq, hX, Real.cos_abs]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
      add_zero, mul_one]
  have him : |(hC 1 b ((x : ℂ) + ((3 : ℝ) : ℂ) * I)).im|
      = |2 * Real.sin X * Real.sinh 3 - 2 * b * X * 3| := by
    rw [hline]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
      add_zero]
    rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩
    · rw [hX, e]
    · rw [hX, e, Real.sin_neg, ← abs_neg]
      congr 1; ring
  have hnre := Complex.abs_re_le_norm (hC 1 b ((x : ℂ) + ((3 : ℝ) : ℂ) * I))
  have hnim := Complex.abs_im_le_norm (hC 1 b ((x : ℂ) + ((3 : ℝ) : ℂ) * I))
  rw [← hXsq]
  rcases le_total X (Real.pi / 2) with hA | hA
  · -- triangle inequality with the polynomial part
    have hP : ‖(2 : ℂ) - (b : ℂ) * ((x : ℂ) + ((3 : ℝ) : ℂ) * I) ^ 2‖
        ≤ 2 * Real.sinh 3 - (6 + 0.28 * X ^ 2) := by
      have e : (2 : ℂ) - (b : ℂ) * ((x : ℂ) + ((3 : ℝ) : ℂ) * I) ^ 2
          = ((2 + 9 * b - b * x ^ 2 : ℝ) : ℂ) + ((-(6 * b * x) : ℝ) : ℂ) * I := by
        push_cast
        linear_combination (-(9 * b : ℂ)) * Complex.I_sq
      have hX2 : X ^ 2 ≤ 2.4675 := by nlinarith
      have hr : 0 ≤ 2 * Real.sinh 3 - (6 + 0.28 * X ^ 2) := by nlinarith
      rw [← sq_le_sq₀ (norm_nonneg _) hr, e, Complex.sq_norm, Complex.normSq_add_mul_I, ← hXsq]
      have ht0 : 0 ≤ X ^ 2 := sq_nonneg X
      have hs' : 14.034 - 0.28 * X ^ 2 ≤ 2 * Real.sinh 3 - (6 + 0.28 * X ^ 2) := by linarith
      have hs0 : 0 ≤ 14.034 - 0.28 * X ^ 2 := by nlinarith
      have hsq : (14.034 - 0.28 * X ^ 2) ^ 2 ≤ (2 * Real.sinh 3 - (6 + 0.28 * X ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hs0 hs' 2
      refine le_trans ?_ hsq
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hX2), mul_nonneg (sub_nonneg.mpr hb) ht0,
        mul_nonneg (sub_nonneg.mpr hb2) ht0, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb2),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) ht0) (sub_nonneg.mpr hX2),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hb2) ht0) (sub_nonneg.mpr hX2),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb2)) ht0]
    have hcos := sinh_le_norm_cos x (by norm_num : (0 : ℝ) ≤ 3)
    have e : hC 1 b ((x : ℂ) + ((3 : ℝ) : ℂ) * I)
        = ((2 : ℂ) - (b : ℂ) * ((x : ℂ) + ((3 : ℝ) : ℂ) * I) ^ 2)
          - 2 * Complex.cos ((x : ℂ) + ((3 : ℝ) : ℂ) * I) := by
      unfold hC; push_cast; ring
    have htri : ‖2 * Complex.cos ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖
        - ‖(2 : ℂ) - (b : ℂ) * ((x : ℂ) + ((3 : ℝ) : ℂ) * I) ^ 2‖
        ≤ ‖hC 1 b ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖ := by
      rw [e, norm_sub_rev (2 - _) _]
      exact norm_sub_norm_le _ _
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [norm_mul, h2] at htri
    linarith
  rcases le_total X Real.pi with hB | hB
  · -- real part
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 / Real.pi * (X - Real.pi / 2) := ⟨_, rfl⟩
    have hπ0 : 0 < Real.pi := Real.pi_pos
    have hs0 : 0 ≤ s := by rw [hs]; exact mul_nonneg (by positivity) (by linarith)
    have hs1 : s ≤ 1 := by
      rw [hs, div_mul_eq_mul_div, div_le_one hπ0]; linarith
    have hXs : X = Real.pi * (1 + s) / 2 := by rw [hs]; field_simp; ring
    have hsin := Real.mul_le_sin (x := X - Real.pi / 2) (by linarith) (by linarith)
    rw [Real.sin_sub_pi_div_two, ← hs] at hsin
    have hX2 : X ^ 2 ≤ 2.4675 * (1 + s) ^ 2 := by
      rw [hXs]
      have hp2 : Real.pi ^ 2 ≤ 9.87 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hp2 (sq_nonneg (1 + s))]
    have hX2' : X ^ 2 ≤ 9.87 := by nlinarith
    have hbX : (b - 81 / 100) * (9 - X ^ 2) ≥ -0.148 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : (0 : ℝ) ≤ 9.87 - X ^ 2)]
    have hcosS : -(2 * Real.cos X * Real.cosh 3) ≥ 20.034 * s := by
      have h1 : 0 ≤ -Real.cos X := by linarith
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : (10.017 : ℝ) ≤ Real.cosh 3) h1]
    have hR : 6 + 0.28 * X ^ 2 ≤ (hC 1 b ((x : ℂ) + ((3 : ℝ) : ℂ) * I)).re := by
      rw [hre]
      nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
    exact hR.trans ((le_abs_self _).trans hnre)
  rcases le_total X (2 * Real.pi) with hD | hD
  · -- imaginary part
    have hsin : Real.sin X ≤ 0 := by
      have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := X - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h1
      linarith
    have hp1 : 0 ≤ -Real.sin X * Real.sinh 3 :=
      mul_nonneg (neg_nonneg.mpr hsin) (by linarith : (0 : ℝ) ≤ Real.sinh 3)
    have hp2 : 0 ≤ b * X := mul_nonneg (by linarith : (0 : ℝ) ≤ b) hX0
    have hp3 : 0 ≤ (b - 81 / 100) * X := mul_nonneg (sub_nonneg.mpr hb) hX0
    have hp4 : 0 ≤ (X - 3.1) * (6.3 - X) := mul_nonneg (by linarith) (by linarith)
    have hJ : 6 + 0.28 * X ^ 2 ≤ |2 * Real.sin X * Real.sinh 3 - 2 * b * X * 3| := by
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith
    rw [← him] at hJ
    exact hJ.trans hnim
  · -- far part
    have e : hC 1 b ((x : ℂ) + ((3 : ℝ) : ℂ) * I)
        = 2 - 2 * Complex.cos ((x : ℂ) + ((3 : ℝ) : ℂ) * I)
          - (b : ℂ) * ((x : ℂ) + ((3 : ℝ) : ℂ) * I) ^ 2 := by
      unfold hC; push_cast; ring
    have hcos := norm_cos_le_cosh x 3
    have hsq : ‖(b : ℂ) * ((x : ℂ) + ((3 : ℝ) : ℂ) * I) ^ 2‖ = b * (X ^ 2 + 9) := by
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ b),
        Complex.sq_norm, Complex.normSq_add_mul_I, hXsq]
      norm_num
    have htri : ‖(b : ℂ) * ((x : ℂ) + ((3 : ℝ) : ℂ) * I) ^ 2‖
        - ‖(2 : ℂ) - 2 * Complex.cos ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖
        ≤ ‖hC 1 b ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖ := by
      rw [e, norm_sub_rev (2 - _) _]
      exact norm_sub_norm_le _ _
    have hle : ‖(2 : ℂ) - 2 * Complex.cos ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖
        ≤ 2 + 2 * ‖Complex.cos ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖ := by
      calc ‖(2 : ℂ) - 2 * Complex.cos ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖
          ≤ ‖(2 : ℂ)‖ + ‖2 * Complex.cos ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
        _ = 2 + 2 * ‖Complex.cos ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖ := by rw [norm_mul]; norm_num
    rw [hsq] at htri
    have hX2 : 39.476 ≤ X ^ 2 := by nlinarith
    nlinarith

/-! ### General stiffness -/

variable {k b : ℝ}

/-- No zero of the free-chain symbol with `0 < |Im ξ| ≤ 3` (`0.81 k ≤ b < k`). -/
theorem hC_ne_zero_strip (hk : 0 < k) (hb : 81 / 100 * k ≤ b) (hb1 : b < k) {ξ : ℂ}
    (him : ξ.im ≠ 0) (h3 : |ξ.im| ≤ 3) : hC k b ξ ≠ 0 := by
  rw [hC_scale hk.ne']
  refine mul_ne_zero (ofReal_ne_zero.mpr hk.ne') (hC_one_ne_zero_strip ?_ ?_ him h3)
  · rw [le_div_iff₀ hk]; linarith
  · rw [div_lt_one hk]; exact hb1

/-- Lower bound of the free-chain symbol on the line `Im ξ = 3` (`0.81 k ≤ b ≤ 0.98 k`). -/
theorem hC_line3_lower (hk : 0 < k) (hb : 81 / 100 * k ≤ b) (hb2 : b ≤ 49 / 50 * k) (x : ℝ) :
    k * (6 + 0.28 * x ^ 2) ≤ ‖hC k b ((x : ℂ) + ((3 : ℝ) : ℂ) * I)‖ := by
  rw [hC_scale hk.ne', norm_mul, Complex.norm_of_nonneg hk.le]
  refine mul_le_mul_of_nonneg_left (hC_one_line3_lower ?_ ?_ x) hk.le
  · rw [le_div_iff₀ hk]; linarith
  · rw [div_le_iff₀ hk]; linarith

end LatticeFracture

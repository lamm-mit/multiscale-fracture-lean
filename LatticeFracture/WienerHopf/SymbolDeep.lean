/-
# The free-chain symbol on the line `Im ξ = 7/2`

The first zeros of `hC k b ξ = 2k(1 - cos ξ) - b ξ²` off the real axis lie near
`ξ = ±8.45 ± 4.3 i` (for `0.81 k ≤ b ≤ 0.98 k`).  Here: no zero with `0 < |Im ξ| ≤ 7/2`, and
lower bounds of the symbol on the line `Im ξ = 7/2` by four elementary devices (triangle
inequality with the polynomial part, real part, imaginary part, triangle inequality with the
cosine), each good on its own range of `|Re ξ|`.
-/
import LatticeFracture.WienerHopf.SymbolStrip

namespace LatticeFracture

open Complex

theorem exp_half_bounds : 1.6487 < Real.exp (1 / 2) ∧ Real.exp (1 / 2) < 1.6488 := by
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h3 := Real.exp_one_lt_d9
  have hp := Real.exp_pos (1 / 2)
  constructor
  · by_contra hcon
    push Not at hcon
    nlinarith
  · by_contra hcon
    push Not at hcon
    nlinarith

theorem exp_seven_half_bounds : 33.1149 < Real.exp (7 / 2) ∧ Real.exp (7 / 2) < 33.1172 := by
  have e : Real.exp (7 / 2) = Real.exp 3 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  obtain ⟨a1, a2⟩ := exp_three_bounds
  obtain ⟨b1, b2⟩ := exp_half_bounds
  rw [e]
  constructor <;> nlinarith [Real.exp_pos 3, Real.exp_pos (1 / 2)]

theorem sinh_cosh_seven_half : 16.542 ≤ Real.sinh (7 / 2) ∧ Real.cosh (7 / 2) ≤ 16.574 := by
  obtain ⟨h1, h2⟩ := exp_seven_half_bounds
  have hn : Real.exp (-(7 / 2)) ≤ 0.0302 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans ?_ h1.le
    norm_num
  have hn0 := Real.exp_pos (-(7 / 2))
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith

/-- **Zero-free strip**: for `0.81 ≤ b < 1` no zero with `0 < |Im ξ| ≤ 7/2`. -/
theorem hC_one_ne_zero_strip35 {b : ℝ} (hb : 81 / 100 ≤ b) (hb1 : b < 1) {ξ : ℂ}
    (him : ξ.im ≠ 0) (h3 : |ξ.im| ≤ 7 / 2) : hC 1 b ξ ≠ 0 := by
  rcases le_or_gt |ξ.im| 3 with h | h
  · exact hC_one_ne_zero_strip hb hb1 him h
  rcases lt_or_ge |ξ.re| (2 * Real.pi) with hre | hre
  · exact hC_one_ne_zero_of_re_lt (by linarith) hb1 him hre
  intro h0
  unfold hC at h0
  have hcos : ‖Complex.cos ξ‖ ≤ 16.574 := by
    have e : ξ = (ξ.re : ℂ) + (ξ.im : ℂ) * I := (Complex.re_add_im ξ).symm
    rw [e]
    refine (norm_cos_le_cosh _ _).trans (le_trans ?_ sinh_cosh_seven_half.2)
    rw [Real.cosh_le_cosh]
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2)]
  have hξ2 : (b : ℂ) * ξ ^ 2 = 2 - 2 * Complex.cos ξ := by
    push_cast at h0
    linear_combination -h0
  have hn := congrArg norm hξ2
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ b)] at hn
  have hle : ‖(2 : ℂ) - 2 * Complex.cos ξ‖ ≤ 2 + 2 * ‖Complex.cos ξ‖ := by
    calc ‖(2 : ℂ) - 2 * Complex.cos ξ‖ ≤ ‖(2 : ℂ)‖ + ‖2 * Complex.cos ξ‖ := norm_sub_le _ _
      _ = 2 + 2 * ‖Complex.cos ξ‖ := by rw [norm_mul]; norm_num
  have hsq : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre2 : (2 * Real.pi) ^ 2 ≤ ξ.re ^ 2 := by
    rw [← sq_abs ξ.re]
    exact pow_le_pow_left₀ (by positivity) hre 2
  have him2 : (9 : ℝ) ≤ ξ.im ^ 2 := by
    rw [← sq_abs ξ.im]
    nlinarith
  have hπ := Real.pi_gt_d4
  nlinarith [sq_nonneg (Real.pi - 3.1415)]

/-! ### The symbol on the line -/

/-- Real part and size of the imaginary part on the line, in terms of `X = |x|`. -/
theorem hC35_parts (b x : ℝ) :
    (hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)).re
        = 2 - 2 * Real.cos (abs x) * Real.cosh (7 / 2) - b * ((abs x) ^ 2 - (7 / 2) ^ 2)
      ∧ abs (hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)).im
        = abs (2 * Real.sin (abs x) * Real.sinh (7 / 2) - 7 * b * abs x) := by
  have hline := hC_line b x (7 / 2)
  constructor
  · rw [hline, sq_abs, Real.cos_abs]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
      add_zero, mul_one]
  · rw [hline]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
      add_zero]
    rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; congr 1; ring
    · rw [e, Real.sin_neg, ← abs_neg]
      congr 1; ring

/-- Device 1: triangle inequality with the polynomial part (good for small `|x|`). -/
theorem hC35_tri {b x c : ℝ} (hc : c ≤ 33.084)
    (h : (2 + b * ((7 / 2) ^ 2 - x ^ 2)) ^ 2 + (7 * b * x) ^ 2 ≤ (33.084 - c) ^ 2) :
    c ≤ ‖hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖ := by
  have hS := sinh_cosh_seven_half.1
  have hP : ‖(2 : ℂ) - (b : ℂ) * ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I) ^ 2‖ ≤ 33.084 - c := by
    have e : (2 : ℂ) - (b : ℂ) * ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I) ^ 2
        = ((2 + b * ((7 / 2) ^ 2 - x ^ 2) : ℝ) : ℂ) + ((-(7 * b * x) : ℝ) : ℂ) * I := by
      push_cast
      linear_combination (-((7 / 2) ^ 2 * b : ℂ)) * Complex.I_sq
    rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), e, Complex.sq_norm,
      Complex.normSq_add_mul_I]
    nlinarith
  have hcos := sinh_le_norm_cos x (by norm_num : (0 : ℝ) ≤ 7 / 2)
  have e : hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)
      = ((2 : ℂ) - (b : ℂ) * ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I) ^ 2)
        - 2 * Complex.cos ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I) := by
    unfold hC; push_cast; ring
  have htri : ‖2 * Complex.cos ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖
      - ‖(2 : ℂ) - (b : ℂ) * ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I) ^ 2‖
      ≤ ‖hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖ := by
    rw [e, norm_sub_rev (2 - _) _]
    exact norm_sub_norm_le _ _
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_mul, h2] at htri
  linarith

/-- Device 4: triangle inequality with the cosine (good for large `|x|`). -/
theorem hC35_far {b : ℝ} (hb : 81 / 100 ≤ b) (x : ℝ) :
    0.81 * x ^ 2 - 25.2255 ≤ ‖hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖ := by
  have hC3 := sinh_cosh_seven_half.2
  have e : hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)
      = 2 - 2 * Complex.cos ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)
        - (b : ℂ) * ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I) ^ 2 := by
    unfold hC; push_cast; ring
  have hcos := norm_cos_le_cosh x (7 / 2)
  have hsq : ‖(b : ℂ) * ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I) ^ 2‖ = b * (x ^ 2 + (7 / 2) ^ 2) := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ b),
      Complex.sq_norm, Complex.normSq_add_mul_I]
  have htri : ‖(b : ℂ) * ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I) ^ 2‖
      - ‖(2 : ℂ) - 2 * Complex.cos ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖
      ≤ ‖hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖ := by
    rw [e, norm_sub_rev (2 - _) _]
    exact norm_sub_norm_le _ _
  have hle : ‖(2 : ℂ) - 2 * Complex.cos ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖
      ≤ 2 + 2 * ‖Complex.cos ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖ := by
    calc ‖(2 : ℂ) - 2 * Complex.cos ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖
        ≤ ‖(2 : ℂ)‖ + ‖2 * Complex.cos ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
      _ = 2 + 2 * ‖Complex.cos ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖ := by rw [norm_mul]; norm_num
  rw [hsq] at htri
  nlinarith [sq_nonneg x]

/-- Device 2: the real part near `|x| = π`, where `cos |x|` is close to `-1`. -/
theorem hC35_re_pi (b x : ℝ) (ht : (Real.pi - abs x) ^ 2 ≤ 2) :
    2 + 33.084 * (1 - (Real.pi - abs x) ^ 2 / 2) - b * ((abs x) ^ 2 - (7 / 2) ^ 2)
      ≤ ‖hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖ := by
  obtain ⟨hS, hC3⟩ := sinh_cosh_seven_half
  have hSC : Real.sinh (7 / 2) < Real.cosh (7 / 2) := Real.sinh_lt_cosh _
  have hre := (hC35_parts b x).1
  have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi - abs x)
  rw [Real.cos_pi_sub] at hcos
  have h0 : 0 ≤ 1 - (Real.pi - abs x) ^ 2 / 2 := by linarith
  have h1 : 33.084 * (1 - (Real.pi - abs x) ^ 2 / 2)
      ≤ -(2 * Real.cos (abs x) * Real.cosh (7 / 2)) := by
    have a1 : 16.542 * (1 - (Real.pi - abs x) ^ 2 / 2)
        ≤ Real.cosh (7 / 2) * (1 - (Real.pi - abs x) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    have a2 : Real.cosh (7 / 2) * (1 - (Real.pi - abs x) ^ 2 / 2)
        ≤ Real.cosh (7 / 2) * (-Real.cos (abs x)) :=
      mul_le_mul_of_nonneg_left hcos (Real.cosh_pos _).le
    linarith
  have hn := Complex.abs_re_le_norm (hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I))
  have := le_abs_self (hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)).re
  linarith

/-- Device 2': the real part where `cos |x| ≥ 0` and `|x| ≥ 7/2`. -/
theorem hC35_re_neg {b : ℝ} (hb : 0 ≤ b) (x : ℝ) (hc : 0 ≤ Real.cos (abs x)) :
    b * ((abs x) ^ 2 - (7 / 2) ^ 2) - 2 ≤ ‖hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖ := by
  have hre := (hC35_parts b x).1
  have hn := Complex.abs_re_le_norm (hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I))
  have := neg_abs_le (hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)).re
  have hp : 0 ≤ 2 * Real.cos (abs x) * Real.cosh (7 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hc) (Real.cosh_pos _).le
  linarith

/-- Jordan's inequality on both halves of `[π, 2π]`. -/
theorem neg_sin_ge_min {X : ℝ} (h1 : Real.pi ≤ X) (h2 : X ≤ 2 * Real.pi) :
    2 / Real.pi * min (X - Real.pi) (2 * Real.pi - X) ≤ -Real.sin X := by
  have hπ := Real.pi_pos
  rcases le_total (X - Real.pi) (Real.pi / 2) with h | h
  · have := Real.mul_le_sin (x := X - Real.pi) (by linarith) h
    rw [Real.sin_sub_pi] at this
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) this
  · have := Real.mul_le_sin (x := 2 * Real.pi - X) (by linarith) (by linarith)
    rw [Real.sin_two_pi_sub] at this
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) this

/-- Device 3: the imaginary part on `π ≤ |x| ≤ 2π`, where `sin |x| ≤ 0`. -/
theorem hC35_im {b : ℝ} (hb : 0 ≤ b) (x : ℝ) (h1 : Real.pi ≤ abs x)
    (h2 : abs x ≤ 2 * Real.pi) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ abs x - Real.pi)
    (hm2 : m ≤ 2 * Real.pi - abs x) :
    7 * b * abs x + 21.061 * m ≤ ‖hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I)‖ := by
  have hS := sinh_cosh_seven_half.1
  have hπ := Real.pi_pos
  have hπ2 := Real.pi_lt_d4
  have him := (hC35_parts b x).2
  have hj := neg_sin_ge_min h1 h2
  have hmin : m ≤ min (abs x - Real.pi) (2 * Real.pi - abs x) := le_min hm1 hm2
  have h2π : (0.63661 : ℝ) ≤ 2 / Real.pi := by
    rw [le_div_iff₀ hπ]; nlinarith
  have hs : 0.63661 * m ≤ -Real.sin (abs x) := by
    refine le_trans ?_ hj
    calc 0.63661 * m ≤ 2 / Real.pi * m := mul_le_mul_of_nonneg_right h2π hm0
      _ ≤ 2 / Real.pi * min (abs x - Real.pi) (2 * Real.pi - abs x) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
    
  have hs0 : 0 ≤ -Real.sin (abs x) := le_trans (by positivity) hs
  have hn := Complex.abs_im_le_norm (hC 1 b ((x : ℂ) + ((7 / 2 : ℝ) : ℂ) * I))
  rw [him] at hn
  have hneg := neg_abs_le (2 * Real.sin (abs x) * Real.sinh (7 / 2) - 7 * b * abs x)
  have hprod : 16.542 * (-Real.sin (abs x)) ≤ Real.sinh (7 / 2) * (-Real.sin (abs x)) :=
    mul_le_mul_of_nonneg_right hS hs0
  nlinarith [mul_nonneg hb (abs_nonneg x)]

end LatticeFracture

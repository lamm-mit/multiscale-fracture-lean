/-
# Centre–radius arithmetic

Small lemmas for explicit enclosures `|x - c| ≤ r` under sums, products and quotients, in the
form used by the generated speed pieces: the side conditions are inequalities between
rational numbers.
-/
import LatticeFracture.Analytic.RefTools

namespace LatticeFracture

theorem enc_recentre {x c c' r r' : ℝ} (hx : |x - c| ≤ r) (h : r + |c - c'| ≤ r') :
    |x - c'| ≤ r' := by
  have := abs_sub_le x c c'
  linarith

theorem enc_add {x y cx cy rx ry c r : ℝ} (hx : |x - cx| ≤ rx) (hy : |y - cy| ≤ ry)
    (h : rx + ry + |cx + cy - c| ≤ r) : |x + y - c| ≤ r := by
  have e : x + y - c = (x - cx) + (y - cy) + (cx + cy - c) := by ring
  rw [e]
  have h1 := abs_add_le ((x - cx) + (y - cy)) (cx + cy - c)
  have h2 := abs_add_le (x - cx) (y - cy)
  linarith

theorem enc_sub {x y cx cy rx ry c r : ℝ} (hx : |x - cx| ≤ rx) (hy : |y - cy| ≤ ry)
    (h : rx + ry + |cx - cy - c| ≤ r) : |x - y - c| ≤ r := by
  have e : x - y - c = (x - cx) - (y - cy) + (cx - cy - c) := by ring
  rw [e]
  have h1 := abs_add_le ((x - cx) - (y - cy)) (cx - cy - c)
  have h2 := abs_sub (x - cx) (y - cy)
  linarith

theorem enc_smul {x cx rx q c r : ℝ} (hx : |x - cx| ≤ rx) (h : |q| * rx + |q * cx - c| ≤ r) :
    |q * x - c| ≤ r := by
  have e : q * x - c = q * (x - cx) + (q * cx - c) := by ring
  rw [e]
  have h1 := abs_add_le (q * (x - cx)) (q * cx - c)
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hx (abs_nonneg q)
  linarith

theorem enc_mul {x y cx cy rx ry c r : ℝ} (hx : |x - cx| ≤ rx) (hy : |y - cy| ≤ ry)
    (h : |cx| * ry + |cy| * rx + rx * ry + |cx * cy - c| ≤ r) : |x * y - c| ≤ r := by
  have h1 := mul_enclosure hx hy
  have h2 := abs_sub_le (x * y) (cx * cy) c
  linarith

/-- Reciprocal: `x` within `rx` of `cx > rx`. -/
theorem enc_inv {x cx rx c r : ℝ} (hx : |x - cx| ≤ rx) (hpos : rx < cx)
    (h : rx / (cx * (cx - rx)) + |1 / cx - c| ≤ r) : |1 / x - c| ≤ r := by
  have hx1 := (abs_le.mp hx).1
  have hx0 : 0 < x := by linarith
  have hcx : 0 < cx := by linarith [abs_nonneg (x - cx)]
  have hd : 0 < cx - rx := by linarith
  have e : 1 / x - 1 / cx = (cx - x) / (x * cx) := by field_simp
  have h1 : |1 / x - 1 / cx| ≤ rx / (cx * (cx - rx)) := by
    rw [e, abs_div, abs_of_pos (mul_pos hx0 hcx), abs_sub_comm]
    rw [div_le_div_iff₀ (mul_pos hx0 hcx) (mul_pos hcx hd)]
    have hr : 0 ≤ rx := (abs_nonneg _).trans hx
    have h3 : |x - cx| * (cx * (cx - rx)) ≤ rx * (cx * (cx - rx)) :=
      mul_le_mul_of_nonneg_right hx (mul_pos hcx hd).le
    have h4 : rx * (cx * (cx - rx)) ≤ rx * (x * cx) := by
      apply mul_le_mul_of_nonneg_left _ hr
      nlinarith
    linarith
  have h2 := abs_sub_le (1 / x) (1 / cx) c
  linarith

theorem enc_pos {x cx rx : ℝ} (hx : |x - cx| ≤ rx) (h : rx < cx) : 0 < x := by
  linarith [(abs_le.mp hx).1]

theorem enc_lo {x cx rx : ℝ} (hx : |x - cx| ≤ rx) : cx - rx ≤ x := by
  linarith [(abs_le.mp hx).1]

theorem enc_hi {x cx rx : ℝ} (hx : |x - cx| ≤ rx) : x ≤ cx + rx := by
  linarith [(abs_le.mp hx).2]

theorem enc_of_between {x lo hi c r : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) (hl : c - r ≤ lo)
    (hh : hi ≤ c + r) : |x - c| ≤ r := by
  rw [abs_le]; constructor <;> linarith

end LatticeFracture

/-
Functions of a parameter `u ∈ [-3, 3]` that are cubic polynomials up to a small error.
The bounds for the coefficients and for the error are rational numbers that are propagated
through linear maps, Horner steps and exponentials `exp (u • Z)`; a function of this kind that
is small at the four nodes `-3, -1, 1, 3` is small on the whole interval.  This is the tool
for certificates that hold on a whole interval of crack speeds.
-/
import LatticeFracture.Period.LocSound
import Mathlib.Tactic.Module

namespace LatticeFracture.Cert

/-- Bounds for the four coefficients and for the error. -/
structure CB where
  b0 : ℚ
  b1 : ℚ
  b2 : ℚ
  b3 : ℚ
  r : ℚ

namespace CB

/-- Bound for the values on `[-3, 3]`. -/
def sup (B : CB) : ℚ := B.b0 + 3 * B.b1 + 9 * B.b2 + 27 * B.b3 + B.r

/-- Bound for the variation of the cubic part per unit of `u`. -/
def lip (B : CB) : ℚ := B.b1 + 6 * B.b2 + 27 * B.b3

def map (N : ℚ) (B : CB) : CB := ⟨N * B.b0, N * B.b1, N * B.b2, N * B.b3, N * B.r⟩

def sub (B G : CB) : CB := ⟨B.b0 + G.b0, B.b1 + G.b1, B.b2 + G.b2, B.b3 + G.b3, B.r + G.r⟩

/-- Bounds for `f + (u / j) Z g`. -/
def step (ζ j : ℚ) (B G : CB) : CB :=
  ⟨B.b0, B.b1 + ζ / j * G.b0, B.b2 + ζ / j * G.b1, B.b3 + ζ / j * G.b2,
    B.r + ζ / j * (3 * G.r + 81 * G.b3)⟩

def horner (ζ : ℚ) (B : CB) : CB := step ζ 1 B (step ζ 2 B (step ζ 3 B B))

/-- Bounds for `exp (u Z) f`. -/
def exp (ζ : ℚ) (B : CB) : CB :=
  ⟨(horner ζ B).b0, (horner ζ B).b1, (horner ζ B).b2, (horner ζ B).b3,
    (horner ζ B).r + 27 / 4 * ζ ^ 4 * B.sup⟩

end CB

end LatticeFracture.Cert

namespace LatticeFracture.Period

open LatticeFracture.Cert

section generic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- A cubic polynomial with vector coefficients. -/
def cubic (c0 c1 c2 c3 : F) (u : ℝ) : F := c0 + u • c1 + u ^ 2 • c2 + u ^ 3 • c3

/-- `f` is a cubic polynomial with coefficients bounded by `B`, up to the error `B.r`, on
`[-3, 3]`. -/
def Cub (f : ℝ → F) (B : CB) : Prop :=
  ∃ c0 c1 c2 c3 : F, ‖c0‖ ≤ (B.b0 : ℝ) ∧ ‖c1‖ ≤ (B.b1 : ℝ) ∧ ‖c2‖ ≤ (B.b2 : ℝ)
    ∧ ‖c3‖ ≤ (B.b3 : ℝ) ∧ ∀ u : ℝ, |u| ≤ 3 → ‖f u - cubic c0 c1 c2 c3 u‖ ≤ (B.r : ℝ)

theorem norm_cubic_le (c0 c1 c2 c3 : F) (b0 b1 b2 b3 : ℝ) (h0 : ‖c0‖ ≤ b0) (h1 : ‖c1‖ ≤ b1)
    (h2 : ‖c2‖ ≤ b2) (h3 : ‖c3‖ ≤ b3) (u : ℝ) (hu : |u| ≤ 3) :
    ‖cubic c0 c1 c2 c3 u‖ ≤ b0 + 3 * b1 + 9 * b2 + 27 * b3 := by
  have a0 := abs_nonneg u
  have n1 := norm_nonneg c1
  have n2 := norm_nonneg c2
  have n3 := norm_nonneg c3
  have u2 : |u| ^ 2 ≤ 9 := by nlinarith
  have u3 : |u| ^ 3 ≤ 27 := by nlinarith
  unfold cubic
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl))
    le_rfl) ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_pow, abs_pow]
  have t1 : |u| * ‖c1‖ ≤ 3 * b1 := mul_le_mul hu h1 n1 (by norm_num)
  have t2 : |u| ^ 2 * ‖c2‖ ≤ 9 * b2 := mul_le_mul u2 h2 n2 (by norm_num)
  have t3 : |u| ^ 3 * ‖c3‖ ≤ 27 * b3 := mul_le_mul u3 h3 n3 (by norm_num)
  linarith

theorem cubic_lip (c0 c1 c2 c3 : F) (b1 b2 b3 : ℝ) (h1 : ‖c1‖ ≤ b1)
    (h2 : ‖c2‖ ≤ b2) (h3 : ‖c3‖ ≤ b3) (u v : ℝ) (hu : |u| ≤ 3) (hv : |v| ≤ 3) :
    ‖cubic c0 c1 c2 c3 u - cubic c0 c1 c2 c3 v‖ ≤ |u - v| * (b1 + 6 * b2 + 27 * b3) := by
  have e : cubic c0 c1 c2 c3 u - cubic c0 c1 c2 c3 v
      = (u - v) • c1 + ((u - v) * (u + v)) • c2 + ((u - v) * (u ^ 2 + u * v + v ^ 2)) • c3 := by
    unfold cubic; module
  rw [e]
  have n1 := norm_nonneg c1
  have n2 := norm_nonneg c2
  have n3 := norm_nonneg c3
  have d0 := abs_nonneg (u - v)
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  obtain ⟨v1, v2⟩ := abs_le.mp hv
  have s1 : |u + v| ≤ 6 := by rw [abs_le]; constructor <;> linarith
  have s2 : |u ^ 2 + u * v + v ^ 2| ≤ 27 := by rw [abs_le]; constructor <;> nlinarith
  refine le_trans (norm_add_le _ _) ?_
  refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul]
  have t1 : |u - v| * ‖c1‖ ≤ |u - v| * b1 := mul_le_mul_of_nonneg_left h1 d0
  have t2 : |u - v| * |u + v| * ‖c2‖ ≤ |u - v| * (6 * b2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul s1 h2 n2 (by norm_num)) d0
  have t3 : |u - v| * |u ^ 2 + u * v + v ^ 2| * ‖c3‖ ≤ |u - v| * (27 * b3) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul s2 h3 n3 (by norm_num)) d0
  linarith

theorem Cub.of_cubic (c0 c1 c2 c3 : F) (b0 b1 b2 b3 : ℚ) (h0 : ‖c0‖ ≤ (b0 : ℝ))
    (h1 : ‖c1‖ ≤ (b1 : ℝ)) (h2 : ‖c2‖ ≤ (b2 : ℝ)) (h3 : ‖c3‖ ≤ (b3 : ℝ)) :
    Cub (cubic c0 c1 c2 c3) ⟨b0, b1, b2, b3, 0⟩ :=
  ⟨c0, c1, c2, c3, h0, h1, h2, h3, fun u _ => by simp⟩

theorem Cub.norm_le {f : ℝ → F} {B : CB} (h : Cub f B) (u : ℝ) (hu : |u| ≤ 3) :
    ‖f u‖ ≤ (B.sup : ℝ) := by
  obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, he⟩ := h
  have e : f u = (f u - cubic c0 c1 c2 c3 u) + cubic c0 c1 c2 c3 u := by abel
  rw [e]
  refine le_trans (norm_add_le _ _) ?_
  have := norm_cubic_le c0 c1 c2 c3 _ _ _ _ h0 h1 h2 h3 u hu
  have := he u hu
  unfold CB.sup; push_cast; linarith

theorem Cub.map {f : ℝ → F} {B : CB} (h : Cub f B) (L : F →L[ℝ] F') (N : ℚ)
    (hN : ‖L‖ ≤ (N : ℝ)) : Cub (fun u => L (f u)) (B.map N) := by
  obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, he⟩ := h
  have hN0 : (0 : ℝ) ≤ N := le_trans (norm_nonneg _) hN
  have key : ∀ (c : F) (b : ℝ), ‖c‖ ≤ b → ‖L c‖ ≤ (N : ℝ) * b := fun c b hc =>
    le_trans (L.le_opNorm c) (mul_le_mul hN hc (norm_nonneg _) hN0)
  refine ⟨L c0, L c1, L c2, L c3, ?_, ?_, ?_, ?_, fun u hu => ?_⟩
  · show _ ≤ ((N * B.b0 : ℚ) : ℝ); push_cast; exact key _ _ h0
  · show _ ≤ ((N * B.b1 : ℚ) : ℝ); push_cast; exact key _ _ h1
  · show _ ≤ ((N * B.b2 : ℚ) : ℝ); push_cast; exact key _ _ h2
  · show _ ≤ ((N * B.b3 : ℚ) : ℝ); push_cast; exact key _ _ h3
  · have e : L (f u) - cubic (L c0) (L c1) (L c2) (L c3) u = L (f u - cubic c0 c1 c2 c3 u) := by
      unfold cubic; simp only [map_sub, map_add, map_smul]
    show _ ≤ ((N * B.r : ℚ) : ℝ)
    push_cast
    rw [e]
    exact key _ _ (he u hu)

theorem Cub.sub {f g : ℝ → F} {B G : CB} (hf : Cub f B) (hg : Cub g G) :
    Cub (fun u => f u - g u) (B.sub G) := by
  obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, he⟩ := hf
  obtain ⟨d0, d1, d2, d3, k0, k1, k2, k3, ke⟩ := hg
  have key : ∀ (c d : F) (b b' : ℝ), ‖c‖ ≤ b → ‖d‖ ≤ b' → ‖c - d‖ ≤ b + b' := fun c d b b' hc hd =>
    le_trans (norm_sub_le _ _) (add_le_add hc hd)
  refine ⟨c0 - d0, c1 - d1, c2 - d2, c3 - d3, ?_, ?_, ?_, ?_, fun u hu => ?_⟩
  · show _ ≤ ((B.b0 + G.b0 : ℚ) : ℝ); push_cast; exact key _ _ _ _ h0 k0
  · show _ ≤ ((B.b1 + G.b1 : ℚ) : ℝ); push_cast; exact key _ _ _ _ h1 k1
  · show _ ≤ ((B.b2 + G.b2 : ℚ) : ℝ); push_cast; exact key _ _ _ _ h2 k2
  · show _ ≤ ((B.b3 + G.b3 : ℚ) : ℝ); push_cast; exact key _ _ _ _ h3 k3
  · have e : f u - g u - cubic (c0 - d0) (c1 - d1) (c2 - d2) (c3 - d3) u
        = (f u - cubic c0 c1 c2 c3 u) - (g u - cubic d0 d1 d2 d3 u) := by
      unfold cubic; module
    show _ ≤ ((B.r + G.r : ℚ) : ℝ)
    push_cast
    rw [e]
    exact key _ _ _ _ (he u hu) (ke u hu)

theorem Cub.step {f g : ℝ → F} {B G : CB} (hf : Cub f B) (hg : Cub g G) (Z : F →L[ℝ] F)
    (ζ j : ℚ) (hZ : ‖Z‖ ≤ (ζ : ℝ)) (hj : 0 < j) :
    Cub (fun u => f u + (u / (j : ℝ)) • Z (g u)) (CB.step ζ j B G) := by
  obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, he⟩ := hf
  obtain ⟨d0, d1, d2, d3, k0, k1, k2, k3, ke⟩ := hg
  have hζ : (0 : ℝ) ≤ ζ := le_trans (norm_nonneg _) hZ
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hq : (0 : ℝ) ≤ (ζ : ℝ) / j := div_nonneg hζ hjr.le
  have key : ∀ (c d : F) (b b' : ℝ), ‖c‖ ≤ b → ‖d‖ ≤ b' →
      ‖c + ((j : ℝ)⁻¹) • Z d‖ ≤ b + (ζ : ℝ) / j * b' := by
    intro c d b b' hc hd
    refine le_trans (norm_add_le _ _) (add_le_add hc ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hjr)]
    have := le_trans (Z.le_opNorm d) (mul_le_mul hZ hd (norm_nonneg _) hζ)
    calc (j : ℝ)⁻¹ * ‖Z d‖ ≤ (j : ℝ)⁻¹ * ((ζ : ℝ) * b') :=
          mul_le_mul_of_nonneg_left this (inv_pos.mpr hjr).le
      _ = (ζ : ℝ) / j * b' := by field_simp
  refine ⟨c0, c1 + ((j : ℝ)⁻¹) • Z d0, c2 + ((j : ℝ)⁻¹) • Z d1, c3 + ((j : ℝ)⁻¹) • Z d2,
    h0, ?_, ?_, ?_, fun u hu => ?_⟩
  · show _ ≤ ((B.b1 + ζ / j * G.b0 : ℚ) : ℝ); push_cast; exact key _ _ _ _ h1 k0
  · show _ ≤ ((B.b2 + ζ / j * G.b1 : ℚ) : ℝ); push_cast; exact key _ _ _ _ h2 k1
  · show _ ≤ ((B.b3 + ζ / j * G.b2 : ℚ) : ℝ); push_cast; exact key _ _ _ _ h3 k2
  · have e : f u + (u / (j : ℝ)) • Z (g u)
          - cubic c0 (c1 + ((j : ℝ)⁻¹) • Z d0) (c2 + ((j : ℝ)⁻¹) • Z d1)
            (c3 + ((j : ℝ)⁻¹) • Z d2) u
        = (f u - cubic c0 c1 c2 c3 u) + (u / (j : ℝ)) • Z (g u - cubic d0 d1 d2 d3 u)
          + (u ^ 4 / (j : ℝ)) • Z d3 := by
      unfold cubic
      simp only [map_sub, map_add, map_smul]
      module
    show _ ≤ ((B.r + ζ / j * (3 * G.r + 81 * G.b3) : ℚ) : ℝ)
    push_cast
    rw [e]
    have a0 := abs_nonneg u
    have u4 : |u| ^ 4 ≤ 81 := by nlinarith [pow_le_pow_left₀ a0 hu 2]
    have t1 := he u hu
    have t2 : ‖(u / (j : ℝ)) • Z (g u - cubic d0 d1 d2 d3 u)‖ ≤ (ζ : ℝ) / j * (3 * (G.r : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hjr]
      have := le_trans (Z.le_opNorm _) (mul_le_mul hZ (ke u hu) (norm_nonneg _) hζ)
      calc |u| / (j : ℝ) * ‖Z (g u - cubic d0 d1 d2 d3 u)‖
          ≤ 3 / (j : ℝ) * ((ζ : ℝ) * (G.r : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hu hjr.le) this (norm_nonneg _)
              (by positivity)
        _ = (ζ : ℝ) / j * (3 * (G.r : ℝ)) := by field_simp
    have t3 : ‖(u ^ 4 / (j : ℝ)) • Z d3‖ ≤ (ζ : ℝ) / j * (81 * (G.b3 : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hjr, abs_pow]
      have := le_trans (Z.le_opNorm d3) (mul_le_mul hZ k3 (norm_nonneg _) hζ)
      calc |u| ^ 4 / (j : ℝ) * ‖Z d3‖ ≤ 81 / (j : ℝ) * ((ζ : ℝ) * (G.b3 : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right u4 hjr.le) this (norm_nonneg _)
              (by positivity)
        _ = (ζ : ℝ) / j * (81 * (G.b3 : ℝ)) := by field_simp
    refine le_trans (norm_add_le _ _) ?_
    refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
    linarith

/-- **Interpolation**: a function that is cubic up to `B.r` and bounded by `res` at the four
nodes is bounded by `22 (res + B.r) + B.r` on `[-3, 3]`. -/
theorem Cub.interp {f : ℝ → F} {B : CB} (hf : Cub f B) (res : ℝ) (m0 : ‖f (-3)‖ ≤ res)
    (m1 : ‖f (-1)‖ ≤ res) (m2 : ‖f 1‖ ≤ res) (m3 : ‖f 3‖ ≤ res) (u : ℝ) (hu : |u| ≤ 3) :
    ‖f u‖ ≤ 22 * (res + (B.r : ℝ)) + (B.r : ℝ) := by
  obtain ⟨c0, c1, c2, c3, -, -, -, -, he⟩ := hf
  set P := cubic c0 c1 c2 c3 with hP
  have node : ∀ v : ℝ, |v| ≤ 3 → ‖f v‖ ≤ res → ‖P v‖ ≤ res + (B.r : ℝ) := by
    intro v hv hfv
    have e : P v = f v - (f v - P v) := by abel
    rw [e]
    exact le_trans (norm_sub_le _ _) (add_le_add hfv (he v hv))
  have p0 := node (-3) (by norm_num) m0
  have p1 := node (-1) (by norm_num) m1
  have p2 := node 1 (by norm_num) m2
  have p3 := node 3 (by norm_num) m3
  have hr0 : 0 ≤ res + (B.r : ℝ) := le_trans (norm_nonneg _) p0
  have e : P u = (-(u + 1) * (u - 1) * (u - 3) / 48) • P (-3)
      + ((u + 3) * (u - 1) * (u - 3) / 16) • P (-1)
      + (-(u + 3) * (u + 1) * (u - 3) / 16) • P 1
      + ((u + 3) * (u + 1) * (u - 1) / 48) • P 3 := by
    rw [hP]; unfold cubic; module
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have a1 : |u + 1| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  have a2 : |u - 1| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  have a3 : |u - 3| ≤ 6 := by rw [abs_le]; constructor <;> linarith
  have a4 : |u + 3| ≤ 6 := by rw [abs_le]; constructor <;> linarith
  have l0 : |(-(u + 1) * (u - 1) * (u - 3) / 48)| ≤ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_neg]
    have := mul_le_mul (mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)) a3 (abs_nonneg _)
      (by norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 48), div_le_iff₀ (by norm_num)]
    linarith
  have l1 : |((u + 3) * (u - 1) * (u - 3) / 16)| ≤ 9 := by
    rw [abs_div, abs_mul, abs_mul]
    have := mul_le_mul (mul_le_mul a4 a2 (abs_nonneg _) (by norm_num)) a3 (abs_nonneg _)
      (by norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 16), div_le_iff₀ (by norm_num)]
    linarith
  have l2 : |(-(u + 3) * (u + 1) * (u - 3) / 16)| ≤ 9 := by
    rw [abs_div, abs_mul, abs_mul, abs_neg]
    have := mul_le_mul (mul_le_mul a4 a1 (abs_nonneg _) (by norm_num)) a3 (abs_nonneg _)
      (by norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 16), div_le_iff₀ (by norm_num)]
    linarith
  have l3 : |((u + 3) * (u + 1) * (u - 1) / 48)| ≤ 2 := by
    rw [abs_div, abs_mul, abs_mul]
    have := mul_le_mul (mul_le_mul a4 a1 (abs_nonneg _) (by norm_num)) a2 (abs_nonneg _)
      (by norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 48), div_le_iff₀ (by norm_num)]
    linarith
  have hPu : ‖P u‖ ≤ 22 * (res + (B.r : ℝ)) := by
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    refine le_trans (add_le_add (le_trans (norm_add_le _ _)
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl) ?_
    rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have t0 := mul_le_mul l0 p0 (norm_nonneg _) (by norm_num)
    have t1 := mul_le_mul l1 p1 (norm_nonneg _) (by norm_num)
    have t2 := mul_le_mul l2 p2 (norm_nonneg _) (by norm_num)
    have t3 := mul_le_mul l3 p3 (norm_nonneg _) (by norm_num)
    linarith
  have e2 : f u = (f u - P u) + P u := by abel
  rw [e2]
  refine le_trans (norm_add_le _ _) ?_
  linarith [he u hu]

end generic

/-! ### Horner steps and exponentials on `E` -/

theorem Cub.horner {f : ℝ → E} {B : CB} (hf : Cub f B) (Z : E →L[ℝ] E) (ζ : ℚ)
    (hZ : ‖Z‖ ≤ (ζ : ℝ)) : Cub (fun u => hpoly (u • Z) 3 3 (f u)) (B.horner ζ) := by
  have s1 := hf.step hf Z ζ 3 hZ (by norm_num)
  have s2 := hf.step s1 Z ζ 2 hZ (by norm_num)
  have s3 := hf.step s2 Z ζ 1 hZ (by norm_num)
  have e : (fun u => hpoly (u • Z) 3 3 (f u))
      = fun u => f u + (u / ((1 : ℚ) : ℝ)) • Z (f u + (u / ((2 : ℚ) : ℝ)) • Z
          (f u + (u / ((3 : ℚ) : ℝ)) • Z (f u))) := by
    funext u
    rw [hpoly_succ_apply, hpoly_succ_apply, hpoly_succ_apply]
    have h0 : hpoly (u • Z) 3 0 (f u) = f u := rfl
    rw [h0]
    norm_num
  rw [e]
  exact s3

theorem Cub.exp {f : ℝ → E} {B : CB} (hf : Cub f B) (Z : E →L[ℝ] E) (ζ : ℚ)
    (hZ : ‖Z‖ ≤ (ζ : ℝ)) (h6 : 6 * ζ ≤ 5) :
    Cub (fun u => NormedSpace.exp (u • Z) (f u)) (B.exp ζ) := by
  have hh := hf.horner Z ζ hZ
  obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, he⟩ := hh
  have hζ : (0 : ℝ) ≤ ζ := le_trans (norm_nonneg _) hZ
  have h6r : 6 * (ζ : ℝ) ≤ 5 := by exact_mod_cast h6
  refine ⟨c0, c1, c2, c3, h0, h1, h2, h3, fun u hu => ?_⟩
  have hx : ‖u • Z‖ ≤ 3 * (ζ : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hu hZ (norm_nonneg _) (by norm_num)
  have hrem := norm_exp_sub_partial_le (u • Z) (N := 4) (by norm_num) hx
    (by push_cast; linarith)
  rw [← hpoly_top (u • Z) 3] at hrem
  have e : NormedSpace.exp (u • Z) (f u) - cubic c0 c1 c2 c3 u
      = (NormedSpace.exp (u • Z) - hpoly (u • Z) 3 3) (f u)
        + (hpoly (u • Z) 3 3 (f u) - cubic c0 c1 c2 c3 u) := by
    simp only [ContinuousLinearMap.sub_apply]; abel
  show _ ≤ (((B.horner ζ).r + 27 / 4 * ζ ^ 4 * B.sup : ℚ) : ℝ)
  push_cast
  rw [e]
  refine le_trans (norm_add_le _ _) ?_
  have t1 := he u hu
  have t2 : ‖(NormedSpace.exp (u • Z) - hpoly (u • Z) 3 3) (f u)‖
      ≤ 27 / 4 * (ζ : ℝ) ^ 4 * (B.sup : ℝ) := by
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    have fn := hf.norm_le u hu
    have : 2 * (3 * (ζ : ℝ)) ^ 4 / (Nat.factorial 4 : ℝ) = 27 / 4 * (ζ : ℝ) ^ 4 := by
      norm_num [Nat.factorial]; ring
    rw [this] at hrem
    exact mul_le_mul hrem fn (norm_nonneg _) (by positivity)
  linarith

end LatticeFracture.Period

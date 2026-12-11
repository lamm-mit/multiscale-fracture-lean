/-
# Tools for coefficient enclosures on a phase interval

Sines of angles in `[0, 3.14]` by the half angle, products of boxes, and the enclosure of a
coefficient at an intermediate phase from its enclosures at two phases
(`sysAh_interp`, `sysEv_interp`).
-/
import LatticeFracture.Analytic.PhaseInterp
import LatticeFracture.Analytic.BoundSys
import LatticeFracture.Analytic.PieceGen

namespace LatticeFracture

open Real

/-- Sine between rational points of `[0, 3.14]`, by the half angle. -/
theorem sin_encl_half {x A B : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ x) (h2 : x ≤ B) (h3 : B ≤ 314 / 100)
    (hs : 0 ≤ sinL (A / 2)) (hc : 0 ≤ cosL (B / 2)) :
    2 * sinL (A / 2) * cosL (B / 2) ≤ sin x ∧ sin x ≤ 2 * sinU (B / 2) * cosU (A / 2) := by
  obtain ⟨t1, t2, t3, t4⟩ := trig_encl (x := x / 2) (A := A / 2) (B := B / 2) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have e : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  rw [e]
  have hs' : 0 ≤ sin (x / 2) := hs.trans t3
  have hc' : 0 ≤ cos (x / 2) := hc.trans t1
  constructor
  · have := mul_le_mul t3 t1 hc hs'
    linarith
  · have := mul_le_mul t4 t2 hc' (hs'.trans t4)
    linarith

/-- Cosine of an angle with `π − θ ∈ [A, B] ⊂ [0, 3.14]`, by the half angle. -/
theorem cos_pi_sub_wide {θ A B : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ π - θ) (h2 : π - θ ≤ B)
    (h3 : B ≤ 314 / 100) (hs : 0 ≤ sinL (A / 2)) :
    -1 + 2 * sinL (A / 2) ^ 2 ≤ cos θ ∧ cos θ ≤ -1 + 2 * sinU (B / 2) ^ 2 := by
  obtain ⟨-, -, t3, t4⟩ := trig_encl (x := (π - θ) / 2) (A := A / 2) (B := B / 2) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have e : cos θ = -1 + 2 * sin ((π - θ) / 2) ^ 2 := by
    have h := Real.cos_sq_add_sin_sq ((π - θ) / 2)
    have c2 := Real.cos_two_mul ((π - θ) / 2)
    have e1 : cos θ = -cos (2 * ((π - θ) / 2)) := by
      rw [show 2 * ((π - θ) / 2) = π - θ by ring, Real.cos_pi_sub]; ring
    rw [e1, c2]; linarith
  rw [e]
  have hs' : 0 ≤ sin ((π - θ) / 2) := hs.trans t3
  constructor
  · have := pow_le_pow_left₀ hs t3 2
    linarith
  · have := pow_le_pow_left₀ hs' t4 2
    linarith

/-- Product of two boxes, lower bound. -/
theorem mul_box4_lo {x y a b c d m : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d)
    (m1 : m ≤ a * c) (m2 : m ≤ a * d) (m3 : m ≤ b * c) (m4 : m ≤ b * d) : m ≤ x * y := by
  have u1 : m ≤ a * y := lin_between_lo hy1 hy2 m1 m2
  have u2 : m ≤ b * y := lin_between_lo hy1 hy2 m3 m4
  have := lin_between_lo (c := y) hx1 hx2 (by linarith) (by linarith)
  linarith

/-- Product of two boxes, upper bound. -/
theorem mul_box4_hi {x y a b c d m : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d)
    (m1 : a * c ≤ m) (m2 : a * d ≤ m) (m3 : b * c ≤ m) (m4 : b * d ≤ m) : x * y ≤ m := by
  have u1 : a * y ≤ m := lin_between_hi hy1 hy2 m1 m2
  have u2 : b * y ≤ m := lin_between_hi hy1 hy2 m3 m4
  have := lin_between_hi (c := y) hx1 hx2 (by linarith) (by linarith)
  linarith

/-- **Enclosure at an intermediate phase** from the interpolation identity
`(X − C) S = (X₁ − C) t₁ + (X₂ − C) t₂` and boxes of `C`, `X₁`, `X₂`, `t₁`, `t₂`, `S`. -/
theorem interp_encl {X C X1 X2 S t1 t2 cL cU x1L x1U x2L x2U SL SU t1L t1U t2L t2U
    d1L d1U d2L d2U m1L m1U m2L m2U qL qU : ℝ}
    (h : (X - C) * S = (X1 - C) * t1 + (X2 - C) * t2)
    (hC1 : cL ≤ C) (hC2 : C ≤ cU) (hX1 : x1L ≤ X1) (hX1' : X1 ≤ x1U) (hX2 : x2L ≤ X2)
    (hX2' : X2 ≤ x2U) (hS0 : 0 < SL) (hS1 : SL ≤ S) (hS2 : S ≤ SU)
    (ht1 : t1L ≤ t1) (ht1' : t1 ≤ t1U) (ht2 : t2L ≤ t2) (ht2' : t2 ≤ t2U)
    (a1 : d1L ≤ x1L - cU) (a2 : x1U - cL ≤ d1U) (a3 : d2L ≤ x2L - cU) (a4 : x2U - cL ≤ d2U)
    (b1 : m1L ≤ d1L * t1L) (b2 : m1L ≤ d1L * t1U) (b3 : m1L ≤ d1U * t1L) (b4 : m1L ≤ d1U * t1U)
    (b5 : d1L * t1L ≤ m1U) (b6 : d1L * t1U ≤ m1U) (b7 : d1U * t1L ≤ m1U) (b8 : d1U * t1U ≤ m1U)
    (c1 : m2L ≤ d2L * t2L) (c2 : m2L ≤ d2L * t2U) (c3 : m2L ≤ d2U * t2L) (c4 : m2L ≤ d2U * t2U)
    (c5 : d2L * t2L ≤ m2U) (c6 : d2L * t2U ≤ m2U) (c7 : d2U * t2L ≤ m2U) (c8 : d2U * t2U ≤ m2U)
    (e1 : qL * SL ≤ m1L + m2L) (e2 : qL * SU ≤ m1L + m2L)
    (e3 : m1U + m2U ≤ qU * SL) (e4 : m1U + m2U ≤ qU * SU) :
    cL + qL ≤ X ∧ X ≤ cU + qU := by
  have p1 := mul_box4_lo (x := X1 - C) (y := t1) (by linarith) (by linarith) ht1 ht1' b1 b2 b3 b4
  have p2 := mul_box4_hi (x := X1 - C) (y := t1) (by linarith) (by linarith) ht1 ht1' b5 b6 b7 b8
  have p3 := mul_box4_lo (x := X2 - C) (y := t2) (by linarith) (by linarith) ht2 ht2' c1 c2 c3 c4
  have p4 := mul_box4_hi (x := X2 - C) (y := t2) (by linarith) (by linarith) ht2 ht2' c5 c6 c7 c8
  have hS : 0 < S := hS0.trans_le hS1
  have q1 : qL * S ≤ m1L + m2L := by
    have := lin_between_hi (c := qL) hS1 hS2 e1 e2
    linarith
  have q2 : m1U + m2U ≤ qU * S := by
    have := lin_between_lo (c := qU) hS1 hS2 e3 e4
    linarith
  have r1 : qL * S ≤ (X - C) * S := by linarith
  have r2 : (X - C) * S ≤ qU * S := by linarith
  have s1 := le_of_mul_le_mul_right r1 hS
  have s2 := le_of_mul_le_mul_right r2 hS
  constructor <;> linarith

/-- Sum of two sines whose angles add up to `2h`: `sin y + sin z = 2 sin h cos ((y − z)/2)`. -/
theorem sin_add_sin_encl {y z h wA wB : ℝ} (hh : y + z = 2 * h) (h0 : 0 ≤ h) (h1 : h ≤ 157 / 100)
    (w0 : 0 ≤ wA) (w1 : wA ≤ |(y - z) / 2|) (w2 : |(y - z) / 2| ≤ wB) (w3 : wB ≤ 157 / 100)
    (hs : 0 ≤ sinL h) (hc : 0 ≤ cosL wB) :
    2 * sinL h * cosL wB ≤ sin y + sin z ∧ sin y + sin z ≤ 2 * sinU h * cosU wA := by
  obtain ⟨-, -, t3, t4⟩ := trig_encl (x := h) (A := h) (B := h) h0 le_rfl le_rfl h1
  obtain ⟨c1, c2, -, -⟩ := trig_encl (x := |(y - z) / 2|) w0 w1 w2 w3
  rw [Real.cos_abs] at c1 c2
  have e : sin y + sin z = 2 * sin h * cos ((y - z) / 2) := by
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (y - z) / 2 := ⟨_, rfl⟩
    have ey : y = h + w := by linarith
    have ez : z = h - w := by linarith
    rw [← hw, ey, ez, Real.sin_add, Real.sin_sub]; ring
  rw [e]
  have hs' : 0 ≤ sin h := hs.trans t3
  have hc' : 0 ≤ cos ((y - z) / 2) := hc.trans c1
  constructor
  · have := mul_le_mul t3 c1 hc hs'
    linarith
  · have := mul_le_mul t4 c2 hc' (hs'.trans t4)
    linarith

/-- **Enclosure at an intermediate phase**, correlated form: with `u = t₁ + t₂` the right side
is `(X₁ − C) u + (X₂ − X₁) t₂`. -/
theorem interp_encl2 {X C X1 X2 S t1 t2 cL cU x1L x1U x2L x2U SL SU uL uU t2L t2U
    d1L d1U eL eU m1L m1U m2L m2U qL qU : ℝ}
    (h : (X - C) * S = (X1 - C) * t1 + (X2 - C) * t2)
    (hC1 : cL ≤ C) (hC2 : C ≤ cU) (hX1 : x1L ≤ X1) (hX1' : X1 ≤ x1U) (hX2 : x2L ≤ X2)
    (hX2' : X2 ≤ x2U) (hS0 : 0 < SL) (hS1 : SL ≤ S) (hS2 : S ≤ SU)
    (hu : uL ≤ t1 + t2) (hu' : t1 + t2 ≤ uU) (ht2 : t2L ≤ t2) (ht2' : t2 ≤ t2U)
    (a1 : d1L ≤ x1L - cU) (a2 : x1U - cL ≤ d1U) (a3 : eL ≤ x2L - x1U) (a4 : x2U - x1L ≤ eU)
    (b1 : m1L ≤ d1L * uL) (b2 : m1L ≤ d1L * uU) (b3 : m1L ≤ d1U * uL) (b4 : m1L ≤ d1U * uU)
    (b5 : d1L * uL ≤ m1U) (b6 : d1L * uU ≤ m1U) (b7 : d1U * uL ≤ m1U) (b8 : d1U * uU ≤ m1U)
    (c1 : m2L ≤ eL * t2L) (c2 : m2L ≤ eL * t2U) (c3 : m2L ≤ eU * t2L) (c4 : m2L ≤ eU * t2U)
    (c5 : eL * t2L ≤ m2U) (c6 : eL * t2U ≤ m2U) (c7 : eU * t2L ≤ m2U) (c8 : eU * t2U ≤ m2U)
    (e1 : qL * SL ≤ m1L + m2L) (e2 : qL * SU ≤ m1L + m2L)
    (e3 : m1U + m2U ≤ qU * SL) (e4 : m1U + m2U ≤ qU * SU) :
    cL + qL ≤ X ∧ X ≤ cU + qU := by
  have h' : (X - C) * S = (X1 - C) * (t1 + t2) + (X2 - X1) * t2 := by rw [h]; ring
  have p1 := mul_box4_lo (x := X1 - C) (y := t1 + t2) (by linarith) (by linarith) hu hu' b1 b2 b3 b4
  have p2 := mul_box4_hi (x := X1 - C) (y := t1 + t2) (by linarith) (by linarith) hu hu' b5 b6 b7 b8
  have p3 := mul_box4_lo (x := X2 - X1) (y := t2) (by linarith) (by linarith) ht2 ht2' c1 c2 c3 c4
  have p4 := mul_box4_hi (x := X2 - X1) (y := t2) (by linarith) (by linarith) ht2 ht2' c5 c6 c7 c8
  have hS : 0 < S := hS0.trans_le hS1
  have q1 : qL * S ≤ m1L + m2L := by
    have := lin_between_hi (c := qL) hS1 hS2 e1 e2
    linarith
  have q2 : m1U + m2U ≤ qU * S := by
    have := lin_between_lo (c := qU) hS1 hS2 e3 e4
    linarith
  have r1 : qL * S ≤ (X - C) * S := by linarith
  have r2 : (X - C) * S ≤ qU * S := by linarith
  have s1 := le_of_mul_le_mul_right r1 hS
  have s2 := le_of_mul_le_mul_right r2 hS
  constructor <;> linarith

/-- A product of a fixed number with a number of an interval. -/
theorem mul_between {a x l u lo hi : ℝ} (h1 : l ≤ x) (h2 : x ≤ u) (c1 : lo ≤ a * l)
    (c2 : lo ≤ a * u) (c3 : a * l ≤ hi) (c4 : a * u ≤ hi) : lo ≤ a * x ∧ a * x ≤ hi := by
  rcases le_total 0 a with ha | ha
  · have m1 := mul_le_mul_of_nonneg_left h1 ha
    have m2 := mul_le_mul_of_nonneg_left h2 ha
    exact ⟨by linarith, by linarith⟩
  · have m1 := mul_le_mul_of_nonpos_left h1 ha
    have m2 := mul_le_mul_of_nonpos_left h2 ha
    exact ⟨by linarith, by linarith⟩

/-- **Two-phase interpolation, centre and radius form**: the radii of the three enclosures enter
with the interpolation weights only (no double counting), the centres with the correlated form. -/
theorem interp_encl3 {X C X1 X2 S t1 t2 Cc X1c X2c rC r1 r2 SL SU uL uU t2L t2U
    aL aU bL bU qL qU eu er : ℝ}
    (h : (X - C) * S = (X1 - C) * t1 + (X2 - C) * t2)
    (hC : |C - Cc| ≤ rC) (hX1 : |X1 - X1c| ≤ r1) (hX2 : |X2 - X2c| ≤ r2)
    (hS0 : 0 < SL) (hS1 : SL ≤ S) (hS2 : S ≤ SU)
    (hu : uL ≤ t1 + t2) (hu' : t1 + t2 ≤ uU) (ht2 : t2L ≤ t2) (ht2' : t2 ≤ t2U)
    (ht1 : 0 ≤ t1) (ht2L : 0 ≤ t2L)
    (a1 : aL ≤ (X1c - Cc) * uL) (a2 : aL ≤ (X1c - Cc) * uU)
    (a3 : (X1c - Cc) * uL ≤ aU) (a4 : (X1c - Cc) * uU ≤ aU)
    (b1 : bL ≤ (X2c - X1c) * t2L) (b2 : bL ≤ (X2c - X1c) * t2U)
    (b3 : (X2c - X1c) * t2L ≤ bU) (b4 : (X2c - X1c) * t2U ≤ bU)
    (e1 : qL * SL ≤ aL + bL) (e2 : qL * SU ≤ aL + bL)
    (e3 : aU + bU ≤ qU * SL) (e4 : aU + bU ≤ qU * SU)
    (f1 : uU - SL ≤ eu) (f2 : SU - uL ≤ eu)
    (f3 : rC * eu + r1 * (uU - t2L) + r2 * t2U ≤ er * SL) :
    Cc + qL - er ≤ X ∧ X ≤ Cc + qU + er := by
  have hS : 0 < S := hS0.trans_le hS1
  have hrC : 0 ≤ rC := (abs_nonneg _).trans hC
  have hr1 : 0 ≤ r1 := (abs_nonneg _).trans hX1
  have hr2 : 0 ≤ r2 := (abs_nonneg _).trans hX2
  have ht2n : 0 ≤ t2 := ht2L.trans ht2
  obtain ⟨pa1, pa2⟩ := mul_between (a := X1c - Cc) hu hu' a1 a2 a3 a4
  obtain ⟨pb1, pb2⟩ := mul_between (a := X2c - X1c) ht2 ht2' b1 b2 b3 b4
  have q1 : qL * S ≤ aL + bL := by
    rcases le_total 0 qL with c | c
    · linarith [mul_le_mul_of_nonneg_left hS2 c]
    · linarith [mul_le_mul_of_nonpos_left hS1 c]
  have q2 : aU + bU ≤ qU * S := by
    rcases le_total 0 qU with c | c
    · linarith [mul_le_mul_of_nonneg_left hS1 c]
    · linarith [mul_le_mul_of_nonpos_left hS2 c]
  -- the error part
  have hSu : |S - (t1 + t2)| ≤ eu := abs_le.mpr ⟨by linarith, by linarith⟩
  have E1 : |(C - Cc) * (S - (t1 + t2))| ≤ rC * eu := by
    rw [abs_mul]; exact mul_le_mul hC hSu (abs_nonneg _) hrC
  have E2 : |(X1 - X1c) * t1| ≤ r1 * (uU - t2L) := by
    rw [abs_mul, abs_of_nonneg ht1]
    exact mul_le_mul hX1 (by linarith) ht1 hr1
  have E3 : |(X2 - X2c) * t2| ≤ r2 * t2U := by
    rw [abs_mul, abs_of_nonneg ht2n]
    exact mul_le_mul hX2 ht2' ht2n hr2
  have her : 0 ≤ er * SL := by
    have := mul_nonneg hrC ((abs_nonneg _).trans hSu)
    have := mul_nonneg hr1 (show 0 ≤ uU - t2L by linarith)
    have := mul_nonneg hr2 (ht2n.trans ht2')
    linarith
  have her0 : 0 ≤ er := nonneg_of_mul_nonneg_left her hS0
  have herS : er * SL ≤ er * S := mul_le_mul_of_nonneg_left hS1 her0
  have key : (X - Cc) * S = (X1c - Cc) * (t1 + t2) + (X2c - X1c) * t2
      + ((C - Cc) * (S - (t1 + t2)) + (X1 - X1c) * t1 + (X2 - X2c) * t2) := by
    linear_combination h
  rw [abs_le] at E1 E2 E3
  constructor
  · have : (qL - er) * S ≤ (X - Cc) * S := by rw [key]; linarith [E1.1, E2.1, E3.1]
    have := le_of_mul_le_mul_right this hS
    linarith
  · have : (X - Cc) * S ≤ (qU + er) * S := by rw [key]; linarith [E1.2, E2.2, E3.2]
    have := le_of_mul_le_mul_right this hS
    linarith

end LatticeFracture

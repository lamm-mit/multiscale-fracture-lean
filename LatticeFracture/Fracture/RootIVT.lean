/-
# A root of the crossing strain between two trial positions

For a family of solutions of the affine problem, one for every crossing position `x ∈ [p, q]`,
with common bounds of the slope and of the strain near the crossing bond, the crossing strain
`x ↦ U_x(x + 1) - U_x(x)` is continuous (Hölder `1/2`, by `AffSol.crossing_close`).  With
opposite signs of `crossing strain − d` at the two ends there is a position where the crossing
strain equals `d`.
-/
import LatticeFracture.Fracture.EnergyForced

namespace LatticeFracture

open Set Filter Topology MeasureTheory

variable {k k₁ kp b d : ℝ}

/-- Hölder bound of the crossing strain between two crossing positions `x ≤ y`. -/
theorem crossing_modulus {p q M N : ℝ} {U U1 : ℝ → ℝ → ℝ} {ε : ℝ → ℝ} {E : ℝ → Set ℝ}
    (hsol : ∀ x ∈ Icc p q, AffSol k k₁ kp b x d (ε x) (E x) (U x) (U1 x))
    (hk : k₁ < k) (hb : k₁ < b) (hkp : 0 ≤ kp) (hb0 : b ≠ 0)
    (hM : ∀ x ∈ Icc p q, ∀ t, p ≤ t → t ≤ q + 1 → |U1 x t| ≤ M)
    (hN : ∀ x ∈ Icc p q, ∀ t, p ≤ t → t ≤ q → |U x (t + 1) - U x t - d| ≤ N)
    {x y : ℝ} (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) (hxy : x ≤ y) :
    |(U x (x + 1) - U x x) - (U y (y + 1) - U y y)|
      ≤ Real.sqrt (8 * N * M * (y - x)) + 2 * M * (y - x) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx x hx.1 (by linarith [hx.2]))
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN x hx x hx.1 hx.2)
  have key := (hsol x hx).crossing_close (hsol y hy) hxy hk hb hkp hb0 (M := 2 * M) (N := N)
    (fun t h1 h2 => by
      have a1 := hM x hx t (by linarith [hx.1]) (by linarith [hy.2])
      have a2 := hM y hy t (by linarith [hx.1]) (by linarith [hy.2])
      have := abs_sub (U1 x t) (U1 y t)
      linarith)
    (fun t h1 h2 => hN y hy t (by linarith [hx.1]) (by linarith [hy.2]))
  have h1 : |(U x (x + 1) - U x x) - (U y (x + 1) - U y x)|
      ≤ Real.sqrt (8 * N * M * (y - x)) := by
    apply Real.abs_le_sqrt
    refine key.trans (le_of_eq ?_)
    ring
  -- the second solution between the two bonds
  have hconv : Convex ℝ (Icc p (q + 1)) := convex_Icc _ _
  have hd : ∀ t ∈ Icc p (q + 1), HasDerivWithinAt (U y) (U1 y t) (Icc p (q + 1)) t :=
    fun t _ => ((hsol y hy).deriv t).hasDerivWithinAt
  have hbd : ∀ t ∈ Icc p (q + 1), ‖U1 y t‖ ≤ M := fun t ht => by
    rw [Real.norm_eq_abs]; exact hM y hy t ht.1 ht.2
  have m1 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (x := x) (y := y) ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩
  have m2 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (x := x + 1) (y := y + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ y - x)] at m1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show y + 1 - (x + 1) = y - x by ring, abs_of_nonneg (by linarith : 0 ≤ y - x)] at m2
  have h2 : |(U y (x + 1) - U y x) - (U y (y + 1) - U y y)| ≤ 2 * M * (y - x) := by
    have e : (U y (x + 1) - U y x) - (U y (y + 1) - U y y)
        = -(U y (y + 1) - U y (x + 1)) + (U y y - U y x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  have e : (U x (x + 1) - U x x) - (U y (y + 1) - U y y)
      = ((U x (x + 1) - U x x) - (U y (x + 1) - U y x))
        + ((U y (x + 1) - U y x) - (U y (y + 1) - U y y)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **A root of the crossing strain.** -/
theorem crossing_root {p q M N : ℝ} {U U1 : ℝ → ℝ → ℝ} {ε : ℝ → ℝ} {E : ℝ → Set ℝ}
    (hpq : p ≤ q)
    (hsol : ∀ x ∈ Icc p q, AffSol k k₁ kp b x d (ε x) (E x) (U x) (U1 x))
    (hk : k₁ < k) (hb : k₁ < b) (hkp : 0 ≤ kp) (hb0 : b ≠ 0)
    (hM : ∀ x ∈ Icc p q, ∀ t, p ≤ t → t ≤ q + 1 → |U1 x t| ≤ M)
    (hN : ∀ x ∈ Icc p q, ∀ t, p ≤ t → t ≤ q → |U x (t + 1) - U x t - d| ≤ N)
    (hp : d ≤ U p (p + 1) - U p p) (hq : U q (q + 1) - U q q ≤ d) :
    ∃ x ∈ Icc p q, U x (x + 1) - U x x = d := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => U x (x + 1) - U x x := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ → ℝ, ω = fun t => Real.sqrt (8 * N * M * t) + 2 * M * t := ⟨_, rfl⟩
  have hωc : Continuous ω := by rw [hω]; fun_prop
  have hω0 : ω 0 = 0 := by rw [hω]; simp
  have hmod : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |g x - g y| ≤ ω |x - y| := by
    intro x hx y hy
    rw [hg, hω]
    rcases le_total x y with h | h
    · have := crossing_modulus hsol hk hb hkp hb0 hM hN hx hy h
      rw [abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x)]
      exact this
    · have := crossing_modulus hsol hk hb hkp hb0 hM hN hy hx h
      rw [abs_of_nonneg (by linarith : 0 ≤ x - y), abs_sub_comm]
      exact this
  have hcont : ContinuousOn g (Icc p q) := by
    intro x hx
    have ht : Tendsto (fun y => ω |y - x|) (𝓝[Icc p q] x) (𝓝 0) := by
      have hc : Continuous fun y : ℝ => ω |y - x| := hωc.comp (by fun_prop)
      have := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Icc p q))
      simpa [hω0] using this
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' ?_ ?_ ht)
    · exact Eventually.of_forall fun _ => dist_nonneg
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Real.dist_eq]
      exact hmod y hy x hx
  have hmem : d ∈ Icc (g q) (g p) := by rw [hg]; exact ⟨hq, hp⟩
  obtain ⟨x, hx, hxd⟩ := intermediate_value_Icc' hpq hcont hmem
  exact ⟨x, hx, by rw [hg] at hxd; exact hxd⟩

end LatticeFracture

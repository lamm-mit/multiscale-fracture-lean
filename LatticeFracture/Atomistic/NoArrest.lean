/-
# The snapping chain cannot arrest above the static threshold

Transient problem, finite chain, constant external forces, no damping.  Suppose that at
some time `T` the static equilibrium of the chain *with the springs that are intact at
time `T`* stretches one of those intact springs beyond the snapping stretch `r`.  Then
another spring snaps after `T`: the crack cannot stop there.

The chain is conservative, so it does not settle to the static state.  The proof uses the
time average instead: if no spring snapped after `T`, the motion would be a linear
oscillation about the static state, the time integral of the deviation from the static
state would stay bounded (`LinearChain.integral_bdd`), so the time average of the stretch
of the overstretched spring would tend to its static value, which exceeds `r`, while the
spring being intact means its stretch stays below `r`.

* `LinearChain.energy_const`: energy conservation of the linear chain.
* `LinearChain.integral_bdd`: the time integral of the displacement of a pinned atom is
  bounded uniformly in time.
* `SnappingChain.snap_within`: the same with an explicit bound on the waiting time.
* `SnappingChain.no_arrest`: the statement above.
-/
import LatticeFracture.Atomistic.SnappingChain
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace LatticeFracture

open Set Filter Topology

/-- Summation by parts for the nearest-neighbour bond forces of a chain with free ends. -/
theorem chain_sum_by_parts (N : ℕ) (k : ℝ) (x y : ℕ → ℝ) :
    ∑ i ∈ Finset.range (N + 1), y i * ((if i < N then k * (x (i + 1) - x i) else 0)
        - (if 0 < i then k * (x i - x (i - 1)) else 0))
      = -∑ i ∈ Finset.range N, k * (x (i + 1) - x i) * (y (i + 1) - y i) := by
  have hA : ∑ i ∈ Finset.range (N + 1), y i * (if i < N then k * (x (i + 1) - x i) else 0)
      = ∑ i ∈ Finset.range N, y i * (k * (x (i + 1) - x i)) := by
    rw [Finset.sum_range_succ, if_neg (lt_irrefl N), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos (Finset.mem_range.mp hi)]
  have hB : ∑ i ∈ Finset.range (N + 1), y i * (if 0 < i then k * (x i - x (i - 1)) else 0)
      = ∑ i ∈ Finset.range N, y (i + 1) * (k * (x (i + 1) - x i)) := by
    rw [Finset.sum_range_succ', if_neg (lt_irrefl 0), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos (Nat.succ_pos i), Nat.add_sub_cancel]
  have hC : ∑ i ∈ Finset.range N, k * (x (i + 1) - x i) * (y (i + 1) - y i)
      = ∑ i ∈ Finset.range N, y (i + 1) * (k * (x (i + 1) - x i))
        - ∑ i ∈ Finset.range N, y i * (k * (x (i + 1) - x i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsplit : ∑ i ∈ Finset.range (N + 1), y i * ((if i < N then k * (x (i + 1) - x i) else 0)
        - (if 0 < i then k * (x i - x (i - 1)) else 0))
      = ∑ i ∈ Finset.range (N + 1), y i * (if i < N then k * (x (i + 1) - x i) else 0)
        - ∑ i ∈ Finset.range (N + 1), y i * (if 0 < i then k * (x i - x (i - 1)) else 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
  rw [hsplit, hA, hB, hC]
  ring

/-- Telescoping bound along the chain. -/
theorem abs_sub_le_sum_abs (N : ℕ) (x : ℕ → ℝ) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    |x i - x j| ≤ ∑ l ∈ Finset.range N, |x (l + 1) - x l| := by
  have key : ∀ a b : ℕ, a ≤ b → b ≤ N →
      |x b - x a| ≤ ∑ l ∈ Finset.range N, |x (l + 1) - x l| := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
      intro _
      rw [sub_self, abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    | succ b hab ih =>
      intro hb
      have hbN : b < N := hb
      have h1 : |x b - x a| ≤ ∑ l ∈ Finset.range b, |x (l + 1) - x l| := by
        clear ih
        induction b, hab using Nat.le_induction with
        | base =>
          rw [sub_self, abs_zero]
          exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        | succ c hac ih2 =>
          rw [Finset.sum_range_succ]
          have := ih2 (Nat.le_of_succ_le hb) (Nat.lt_of_succ_lt hbN)
          calc |x (c + 1) - x a| = |(x c - x a) + (x (c + 1) - x c)| := by ring_nf
            _ ≤ |x c - x a| + |x (c + 1) - x c| := abs_add_le _ _
            _ ≤ _ := by linarith
      have h2 : ∑ l ∈ Finset.range (b + 1), |x (l + 1) - x l|
          ≤ ∑ l ∈ Finset.range N, |x (l + 1) - x l| :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr hb) fun _ _ _ => abs_nonneg _
      rw [Finset.sum_range_succ] at h2
      calc |x (b + 1) - x a| = |(x b - x a) + (x (b + 1) - x b)| := by ring_nf
        _ ≤ |x b - x a| + |x (b + 1) - x b| := abs_add_le _ _
        _ ≤ _ := by linarith
  rcases le_total j i with h | h
  · exact key j i h hi
  · rw [abs_sub_comm]; exact key i j h hj

/-- A linear chain on atoms `0, …, N` for times `T ≤ t < T'`: bonds of stiffness `k`, atom `i`
tied to the substrate by a spring of stiffness `c i` (zero if there is none), no forces. -/
structure LinearChain (N : ℕ) (k m T T' : ℝ) (c : ℕ → ℝ) (d v a : ℕ → ℝ → ℝ) : Prop where
  du : ∀ i t, HasDerivAt (d i) (v i t) t
  dv : ∀ i t, T ≤ t → HasDerivWithinAt (v i) (a i t) (Ici t) t
  cv : ∀ i, Continuous (v i)
  newton : ∀ i, i ≤ N → ∀ t, T ≤ t → t < T' → m * a i t
    = (if i < N then k * (d (i + 1) t - d i t) else 0)
      - (if 0 < i then k * (d i t - d (i - 1) t) else 0) - c i * d i t

/-- Energy of the linear chain. -/
noncomputable def linEnergy (N : ℕ) (k m : ℝ) (c : ℕ → ℝ) (d v : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), (m / 2 * v i t ^ 2 + c i / 2 * d i t ^ 2)
    + ∑ i ∈ Finset.range N, k / 2 * (d (i + 1) t - d i t) ^ 2

section

variable {N : ℕ} {k m T T' : ℝ} {c : ℕ → ℝ} {d v a : ℕ → ℝ → ℝ}

theorem LinearChain.cd (h : LinearChain N k m T T' c d v a) (i : ℕ) : Continuous (d i) :=
  continuous_iff_continuousAt.mpr fun t => (h.du i t).continuousAt

theorem LinearChain.energy_hasDerivWithinAt (h : LinearChain N k m T T' c d v a) {t : ℝ}
    (ht : T ≤ t) (ht' : t < T') : HasDerivWithinAt (linEnergy N k m c d v) 0 (Ici t) t := by
  have h1 : ∀ i ∈ Finset.range (N + 1), HasDerivWithinAt
      (fun t => m / 2 * v i t ^ 2 + c i / 2 * d i t ^ 2)
      (m * v i t * a i t + c i * d i t * v i t) (Ici t) t := by
    intro i _
    have hk := ((h.dv i t ht).pow 2).const_mul (m / 2)
    have hs := (((h.du i t).pow 2).const_mul (c i / 2)).hasDerivWithinAt (s := Ici t)
    refine (hk.add hs).congr_deriv ?_
    simp; ring
  have h2 : ∀ i ∈ Finset.range N, HasDerivWithinAt
      (fun t => k / 2 * (d (i + 1) t - d i t) ^ 2)
      (k * (d (i + 1) t - d i t) * (v (i + 1) t - v i t)) (Ici t) t := by
    intro i _
    have := ((((h.du (i + 1) t).sub (h.du i t)).pow 2).const_mul (k / 2)).hasDerivWithinAt
      (s := Ici t)
    refine this.congr_deriv ?_
    simp; ring
  have hsum := (HasDerivWithinAt.fun_sum h1).add (HasDerivWithinAt.fun_sum h2)
  unfold linEnergy
  refine hsum.congr_deriv ?_
  have e1 : ∀ i ∈ Finset.range (N + 1),
      m * v i t * a i t + c i * d i t * v i t
        = v i t * ((if i < N then k * (d (i + 1) t - d i t) else 0)
          - (if 0 < i then k * (d i t - d (i - 1) t) else 0)) := by
    intro i hi
    have := h.newton i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) t ht ht'
    linear_combination (v i t) * this
  have hparts := chain_sum_by_parts N k (fun i => d i t) (fun i => v i t)
  beta_reduce at hparts
  rw [Finset.sum_congr rfl e1, hparts]
  ring

theorem LinearChain.energy_continuous (h : LinearChain N k m T T' c d v a) :
    Continuous (linEnergy N k m c d v) := by
  unfold linEnergy
  have h1 : Continuous (fun t => ∑ i ∈ Finset.range (N + 1),
      (m / 2 * v i t ^ 2 + c i / 2 * d i t ^ 2)) :=
    continuous_finsetSum (Finset.range (N + 1)) fun i _ =>
      (continuous_const.mul ((h.cv i).pow 2)).add (continuous_const.mul ((h.cd i).pow 2))
  have h2 : Continuous (fun t => ∑ i ∈ Finset.range N, k / 2 * (d (i + 1) t - d i t) ^ 2) :=
    continuous_finsetSum (Finset.range N) fun i _ =>
      continuous_const.mul (((h.cd (i + 1)).sub (h.cd i)).pow 2)
  exact h1.add h2

/-- Energy conservation of the linear chain. -/
theorem LinearChain.energy_const (h : LinearChain N k m T T' c d v a) {t : ℝ} (ht : T ≤ t)
    (ht' : t ≤ T') : linEnergy N k m c d v t = linEnergy N k m c d v T :=
  constant_of_has_deriv_right_zero (a := T) (b := t) h.energy_continuous.continuousOn
    (fun x hx => h.energy_hasDerivWithinAt hx.1 (hx.2.trans_le ht')) t ⟨ht, le_rfl⟩

theorem linEnergy_nonneg (hk : 0 ≤ k) (hm : 0 ≤ m) (hc : ∀ i, 0 ≤ c i) (t : ℝ) :
    0 ≤ linEnergy N k m c d v t := by
  unfold linEnergy
  refine add_nonneg (Finset.sum_nonneg fun i _ => ?_) (Finset.sum_nonneg fun i _ => ?_)
  · have := hc i; positivity
  · positivity

/-- Velocities stay bounded, by the initial energy. -/
theorem LinearChain.velocity_bdd (h : LinearChain N k m T T' c d v a) (hk : 0 ≤ k) (hm : 0 < m)
    (hc : ∀ i, 0 ≤ c i) :
    0 ≤ 1 + 2 * linEnergy N k m c d v T / m ∧ ∀ i, i ≤ N → ∀ t, T ≤ t → t ≤ T' →
      |v i t| ≤ 1 + 2 * linEnergy N k m c d v T / m := by
  have hE0 : 0 ≤ linEnergy N k m c d v T := linEnergy_nonneg hk hm.le hc T
  refine ⟨by positivity, fun i hi t ht ht' => ?_⟩
  have hE := h.energy_const ht ht'
  have h1 : m / 2 * v i t ^ 2 ≤ linEnergy N k m c d v t := by
    unfold linEnergy
    have hb : (0 : ℝ) ≤ ∑ i ∈ Finset.range N, k / 2 * (d (i + 1) t - d i t) ^ 2 :=
      Finset.sum_nonneg fun i _ => by positivity
    have hs : m / 2 * v i t ^ 2 + c i / 2 * d i t ^ 2
        ≤ ∑ i ∈ Finset.range (N + 1), (m / 2 * v i t ^ 2 + c i / 2 * d i t ^ 2) :=
      Finset.single_le_sum (f := fun i => m / 2 * v i t ^ 2 + c i / 2 * d i t ^ 2)
        (fun i _ => by have := hc i; positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have : 0 ≤ c i / 2 * d i t ^ 2 := by have := hc i; positivity
    linarith
  have h2 : v i t ^ 2 ≤ 2 * linEnergy N k m c d v T / m := by
    rw [le_div_iff₀ hm]
    linarith
  have h3 : |v i t| ≤ 1 + |v i t| ^ 2 := by nlinarith [sq_nonneg (|v i t| - 1), abs_nonneg (v i t)]
  rw [sq_abs] at h3
  linarith

/-- The integrated equation of motion: the momentum change of atom `i` over `[T, t]` is the
chain operator applied to the time integrals of the displacements. -/
theorem LinearChain.integrated (h : LinearChain N k m T T' c d v a) {i : ℕ} (hi : i ≤ N) {t : ℝ}
    (ht : T ≤ t) (ht' : t ≤ T') :
    m * (v i t - v i T)
      = (if i < N then k * ((∫ s in T..t, d (i + 1) s) - ∫ s in T..t, d i s) else 0)
        - (if 0 < i then k * ((∫ s in T..t, d i s) - ∫ s in T..t, d (i - 1) s) else 0)
        - c i * ∫ s in T..t, d i s := by
  have hD : ∀ l x, HasDerivAt (fun u => ∫ s in T..u, d l s) (d l x) x := fun l x =>
    intervalIntegral.integral_hasDerivAt_right ((h.cd l).intervalIntegrable _ _)
      ((h.cd l).stronglyMeasurableAtFilter _ _) (h.cd l).continuousAt
  have hDc : ∀ l, Continuous (fun u => ∫ s in T..u, d l s) := fun l =>
    continuous_iff_continuousAt.mpr fun x => (hD l x).continuousAt
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : ℝ, κ₁ = if i < N then k else 0 := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : ℝ, κ₂ = if 0 < i then k else 0 := ⟨_, rfl⟩
  have ite1 : ∀ z : ℝ, (if i < N then k * z else 0) = κ₁ * z := by
    intro z; rw [hκ₁]; split_ifs <;> simp
  have ite2 : ∀ z : ℝ, (if 0 < i then k * z else 0) = κ₂ * z := by
    intro z; rw [hκ₂]; split_ifs <;> simp
  rw [ite1, ite2]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => m * (v i t - v i T)
      - (κ₁ * ((∫ s in T..t, d (i + 1) s) - ∫ s in T..t, d i s)
        - κ₂ * ((∫ s in T..t, d i s) - ∫ s in T..t, d (i - 1) s)
        - c i * ∫ s in T..t, d i s) := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]
    exact (continuous_const.mul ((h.cv i).sub continuous_const)).sub
      (((continuous_const.mul ((hDc (i + 1)).sub (hDc i))).sub
        (continuous_const.mul ((hDc i).sub (hDc (i - 1))))).sub (continuous_const.mul (hDc i)))
  have hgd : ∀ x, T ≤ x → x < T' → HasDerivWithinAt g 0 (Ici x) x := by
    intro x hx hx'
    have hv := ((h.dv i x hx).sub_const (v i T)).const_mul m
    have hN := h.newton i hi x hx hx'
    rw [ite1, ite2] at hN
    have hw : HasDerivAt (fun t =>
        κ₁ * ((∫ s in T..t, d (i + 1) s) - ∫ s in T..t, d i s)
        - κ₂ * ((∫ s in T..t, d i s) - ∫ s in T..t, d (i - 1) s)
        - c i * ∫ s in T..t, d i s)
        (κ₁ * (d (i + 1) x - d i x) - κ₂ * (d i x - d (i - 1) x) - c i * d i x) x :=
      ((((hD (i + 1) x).fun_sub (hD i x)).const_mul κ₁).fun_sub
        (((hD i x).fun_sub (hD (i - 1) x)).const_mul κ₂)).fun_sub ((hD i x).const_mul (c i))
    rw [hg]
    refine (hv.fun_sub hw.hasDerivWithinAt).congr_deriv ?_
    linarith
  have hconst := constant_of_has_deriv_right_zero (a := T) (b := t) hgc.continuousOn
    (fun x hx => hgd x hx.1 (hx.2.trans_le ht')) t ⟨ht, le_rfl⟩
  have hgT : g T = 0 := by
    rw [hg]
    simp
  rw [hgT, hg] at hconst
  linarith

/-- The constant in the waiting-time bound: chain `0, …, N`, bond stiffness `k`, mass `m`,
substrate stiffness `cj` of the overstretched spring, energy `E` of the deviation from the
static state. -/
noncomputable def waitConst (N : ℕ) (k m cj E : ℝ) : ℝ :=
  ((N : ℝ) + 1) ^ 2 * (m * (2 * (1 + 2 * E / m))) * (1 / cj + 1 / (2 * k))

theorem waitConst_nonneg {N : ℕ} {k m cj E : ℝ} (hk : 0 < k) (hm : 0 < m) (hcj : 0 < cj)
    (hE : 0 ≤ E) : 0 ≤ waitConst N k m cj E := by
  unfold waitConst; positivity

/-- **The time integral of the displacement of a pinned atom stays bounded.**  So the time
average of its displacement tends to zero: the linear chain oscillates about its rest
state. -/
theorem LinearChain.integral_bdd (h : LinearChain N k m T T' c d v a) (hk : 0 < k) (hm : 0 < m)
    (hc : ∀ i, 0 ≤ c i) {j : ℕ} (hj : j ≤ N) (hcj : 0 < c j) :
    ∀ t, T ≤ t → t ≤ T' →
      |∫ s in T..t, d j s| ≤ waitConst N k m (c j) (linEnergy N k m c d v T) := by
  intro t ht ht'
  obtain ⟨hV0, hV⟩ := h.velocity_bdd hk.le hm hc
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = 1 + 2 * linEnergy N k m c d v T / m := ⟨_, rfl⟩
  rw [← hVdef] at hV0 hV
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((N : ℝ) + 1) ^ 2 * (m * (2 * V)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hwc : waitConst N k m (c j) (linEnergy N k m c d v T) = A / c j + A / (2 * k) := by
    unfold waitConst; rw [hA, hVdef]; ring
  rw [hwc]
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, X = fun i => ∫ s in T..t, d i s := ⟨_, rfl⟩
  have hXj : (∫ s in T..t, d j s) = X j := by rw [hX]
  rw [hXj]
  -- the quadratic identity
  have hint : ∀ i ∈ Finset.range (N + 1), X i * (m * (v i t - v i T))
      = X i * ((if i < N then k * (X (i + 1) - X i) else 0)
          - (if 0 < i then k * (X i - X (i - 1)) else 0)) - c i * X i ^ 2 := by
    intro i hi
    have := h.integrated (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) ht ht'
    rw [hX]
    beta_reduce
    rw [this]
    ring
  have hQ : ∑ i ∈ Finset.range N, k * (X (i + 1) - X i) ^ 2
        + ∑ i ∈ Finset.range (N + 1), c i * X i ^ 2
      = -∑ i ∈ Finset.range (N + 1), X i * (m * (v i t - v i T)) := by
    rw [Finset.sum_congr rfl hint, Finset.sum_sub_distrib, chain_sum_by_parts]
    have : ∑ i ∈ Finset.range N, k * (X (i + 1) - X i) * (X (i + 1) - X i)
        = ∑ i ∈ Finset.range N, k * (X (i + 1) - X i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ l ∈ Finset.range N, |X (l + 1) - X l| := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = |X j| := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact abs_nonneg _
  -- upper bound of the right-hand side
  have hterm : ∀ i ∈ Finset.range (N + 1),
      -(X i * (m * (v i t - v i T))) ≤ (p + s) * (m * (2 * V)) := by
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : |X i| ≤ p + s := by
      have := abs_sub_le_sum_abs N X hiN hj
      have h2 : |X i| ≤ |X i - X j| + |X j| := by
        have := abs_add_le (X i - X j) (X j)
        simpa using this
      rw [hp, hs]; linarith
    have h3 : |v i t - v i T| ≤ 2 * V := by
      have := abs_sub (v i t) (v i T)
      have := hV i hiN t ht ht'
      have := hV i hiN T le_rfl (ht.trans ht')
      linarith
    have h4 : |X i * (m * (v i t - v i T))| ≤ (p + s) * (m * (2 * V)) := by
      rw [abs_mul, abs_mul, abs_of_pos hm]
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 hm.le) (by positivity) (by positivity)
    have := neg_abs_le (X i * (m * (v i t - v i T)))
    linarith
  have hup : -∑ i ∈ Finset.range (N + 1), X i * (m * (v i t - v i T))
      ≤ ((N : ℝ) + 1) * ((p + s) * (m * (2 * V))) := by
    rw [← Finset.sum_neg_distrib]
    have := Finset.sum_le_card_nsmul (Finset.range (N + 1))
      (fun i => -(X i * (m * (v i t - v i T)))) _ hterm
    simpa using this
  -- lower bound of the quadratic form
  have hsq : s ^ 2 ≤ (N : ℝ) * ∑ l ∈ Finset.range N, (X (l + 1) - X l) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun l => |X (l + 1) - X l|)
    simp only [sq_abs, Finset.card_range] at this
    rw [hs]; exact this
  have hpj : c j * p ^ 2 ≤ ∑ i ∈ Finset.range (N + 1), c i * X i ^ 2 := by
    have := Finset.single_le_sum (f := fun i => c i * X i ^ 2)
      (fun i _ => by have := hc i; positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    rw [hp, sq_abs]; exact this
  have hsumsq : (0 : ℝ) ≤ ∑ l ∈ Finset.range N, (X (l + 1) - X l) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hkey : c j * p ^ 2 + k * s ^ 2 ≤ A * (p + s) := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : ∑ i ∈ Finset.range N, k * (X (i + 1) - X i) ^ 2
        = k * ∑ l ∈ Finset.range N, (X (l + 1) - X l) ^ 2 := by rw [Finset.mul_sum]
    have hQle : k * ∑ l ∈ Finset.range N, (X (l + 1) - X l) ^ 2 + c j * p ^ 2
        ≤ ((N : ℝ) + 1) * ((p + s) * (m * (2 * V))) := by
      rw [← e1]; linarith
    have hQ0 : 0 ≤ k * ∑ l ∈ Finset.range N, (X (l + 1) - X l) ^ 2 + c j * p ^ 2 := by
      have := mul_nonneg hk.le hsumsq
      have := mul_nonneg hcj.le (sq_nonneg p)
      linarith
    have h5 : c j * p ^ 2 + k * s ^ 2
        ≤ ((N : ℝ) + 1) * (k * ∑ l ∈ Finset.range N, (X (l + 1) - X l) ^ 2 + c j * p ^ 2) := by
      have h6 : k * s ^ 2 ≤ k * ((N : ℝ) * ∑ l ∈ Finset.range N, (X (l + 1) - X l) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hk.le
      have h7 := mul_nonneg hN0 (mul_nonneg hcj.le (sq_nonneg p))
      have h8 := mul_nonneg hk.le hsumsq
      nlinarith
    calc c j * p ^ 2 + k * s ^ 2
        ≤ ((N : ℝ) + 1) * (k * ∑ l ∈ Finset.range N, (X (l + 1) - X l) ^ 2 + c j * p ^ 2) := h5
      _ ≤ ((N : ℝ) + 1) * (((N : ℝ) + 1) * ((p + s) * (m * (2 * V)))) :=
          mul_le_mul_of_nonneg_left hQle (by positivity)
      _ = A * (p + s) := by rw [hA]; ring
  -- solve the quadratic inequality
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = A / (2 * c j) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = A / (2 * k) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hα' : c j * α = A / 2 := by rw [hα]; field_simp
  have hβ' : k * β = A / 2 := by rw [hβ]; field_simp
  have e1 : c j * (p - α) ^ 2 + k * (s - β) ^ 2
      = (c j * p ^ 2 + k * s ^ 2) - A * (p + s) + (c j * α ^ 2 + k * β ^ 2) := by
    linear_combination (-2 * p) * hα' + (-2 * s) * hβ'
  have e2 : k * β ^ 2 = c j * (α * β) := by
    linear_combination β * hβ' - β * hα'
  have h9 : c j * (p - α) ^ 2 ≤ c j * (α + β) ^ 2 := by
    have := mul_nonneg hk.le (sq_nonneg (s - β))
    have : c j * (p - α) ^ 2 ≤ c j * α ^ 2 + c j * (α * β) := by rw [← e2]; linarith
    have h10 : 0 ≤ c j * (α * β + β ^ 2) := by positivity
    nlinarith
  have h11 : (p - α) ^ 2 ≤ (α + β) ^ 2 := le_of_mul_le_mul_left h9 hcj
  have h12 := (abs_le_of_sq_le_sq' h11 (by positivity)).2
  have : A / c j = 2 * α := by rw [hα]; field_simp
  rw [← hp, this, ← hβ]
  linarith

end

/-! ### The static equilibrium of the partly pinned chain exists and is unique -/

section

variable {N : ℕ} {k : ℝ} {c : ℕ → ℝ}

/-- The unloaded partly pinned chain has only the trivial equilibrium. -/
theorem chain_homogeneous_zero (hk : 0 < k) (hc : ∀ i, 0 ≤ c i) {j : ℕ} (hj : j ≤ N)
    (hcj : 0 < c j) {X : ℕ → ℝ}
    (hX : ∀ i, i ≤ N → 0 = (if i < N then k * (X (i + 1) - X i) else 0)
      - (if 0 < i then k * (X i - X (i - 1)) else 0) - c i * X i) :
    ∀ i, i ≤ N → X i = 0 := by
  have h1 : ∑ i ∈ Finset.range (N + 1), X i * ((if i < N then k * (X (i + 1) - X i) else 0)
        - (if 0 < i then k * (X i - X (i - 1)) else 0))
      = ∑ i ∈ Finset.range (N + 1), c i * X i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hX i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    linear_combination (-(X i)) * this
  rw [chain_sum_by_parts] at h1
  have h2 : ∀ i ∈ Finset.range N, 0 ≤ k * (X (i + 1) - X i) * (X (i + 1) - X i) := fun i _ => by
    have := mul_nonneg hk.le (mul_self_nonneg (X (i + 1) - X i))
    linarith
  have h3 : ∀ i ∈ Finset.range (N + 1), 0 ≤ c i * X i ^ 2 := fun i _ => by
    have := hc i; positivity
  have hs2 := Finset.sum_nonneg h2
  have hs3 := Finset.sum_nonneg h3
  have z2 : ∑ i ∈ Finset.range N, k * (X (i + 1) - X i) * (X (i + 1) - X i) = 0 := by linarith
  have z3 : ∑ i ∈ Finset.range (N + 1), c i * X i ^ 2 = 0 := by linarith
  have hXj : X j = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg h3).mp z3 j
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have h4 : X j ^ 2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hcj.ne'
      · exact h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h4
  have hdiff : ∀ l ∈ Finset.range N, |X (l + 1) - X l| = 0 := by
    intro l hl
    have := (Finset.sum_eq_zero_iff_of_nonneg h2).mp z2 l hl
    have h5 : (X (l + 1) - X l) * (X (l + 1) - X l) = 0 := by
      rcases mul_eq_zero.mp (by linarith : k * ((X (l + 1) - X l) * (X (l + 1) - X l)) = 0)
        with h | h
      · exact absurd h hk.ne'
      · exact h
    rw [abs_eq_zero]
    exact mul_self_eq_zero.mp h5
  intro i hi
  have h6 := abs_sub_le_sum_abs N X hi hj
  rw [Finset.sum_eq_zero hdiff, hXj, sub_zero] at h6
  exact abs_eq_zero.mp (le_antisymm h6 (abs_nonneg _))

/-- Extension of a vector on `0, …, N` by zero. -/
noncomputable def extFin (N : ℕ) (x : Fin (N + 1) → ℝ) (n : ℕ) : ℝ :=
  if h : n < N + 1 then x ⟨n, h⟩ else 0

theorem extFin_add (x y : Fin (N + 1) → ℝ) (n : ℕ) :
    extFin N (x + y) n = extFin N x n + extFin N y n := by
  unfold extFin; split_ifs <;> simp

theorem extFin_smul (a : ℝ) (x : Fin (N + 1) → ℝ) (n : ℕ) :
    extFin N (a • x) n = a * extFin N x n := by
  unfold extFin; split_ifs <;> simp

/-- The force operator of the partly pinned chain. -/
noncomputable def chainOp (N : ℕ) (k : ℝ) (c : ℕ → ℝ) :
    (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun x i := (if (i : ℕ) < N then k * (extFin N x (i + 1) - extFin N x i) else 0)
    - (if 0 < (i : ℕ) then k * (extFin N x i - extFin N x (i - 1)) else 0)
    - c i * extFin N x i
  map_add' x y := by
    funext i
    simp only [extFin_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    funext i
    simp only [extFin_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- **Existence of the static equilibrium** of the chain with at least one substrate spring,
under any forces. -/
theorem static_equilibrium_exists (hk : 0 < k) (hc : ∀ i, 0 ≤ c i) {j : ℕ} (hj : j ≤ N)
    (hcj : 0 < c j) (F : ℕ → ℝ) :
    ∃ w : ℕ → ℝ, ∀ i, i ≤ N → 0 = (if i < N then k * (w (i + 1) - w i) else 0)
      - (if 0 < i then k * (w i - w (i - 1)) else 0) - c i * w i + F i := by
  have hinj : Function.Injective (chainOp N k c) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hz := chain_homogeneous_zero (N := N) (X := extFin N x) hk hc hj hcj (fun i hi => by
      have := congrFun hx ⟨i, Nat.lt_succ_of_le hi⟩
      simp only [chainOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      exact this.symm)
    funext i
    have := hz i (Nat.lt_succ_iff.mp i.2)
    unfold extFin at this
    rw [dif_pos i.2] at this
    exact this
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fun i => -F i)
  refine ⟨extFin N x, fun i hi => ?_⟩
  have := congrFun hx ⟨i, Nat.lt_succ_of_le hi⟩
  simp only [chainOp, LinearMap.coe_mk, AddHom.coe_mk] at this
  linarith

/-- The static equilibrium is unique on the chain. -/
theorem static_equilibrium_unique (hk : 0 < k) (hc : ∀ i, 0 ≤ c i) {j : ℕ} (hj : j ≤ N)
    (hcj : 0 < c j) {F w w' : ℕ → ℝ}
    (hw : ∀ i, i ≤ N → 0 = (if i < N then k * (w (i + 1) - w i) else 0)
      - (if 0 < i then k * (w i - w (i - 1)) else 0) - c i * w i + F i)
    (hw' : ∀ i, i ≤ N → 0 = (if i < N then k * (w' (i + 1) - w' i) else 0)
      - (if 0 < i then k * (w' i - w' (i - 1)) else 0) - c i * w' i + F i) :
    ∀ i, i ≤ N → w i = w' i := by
  intro i hi
  have := chain_homogeneous_zero (N := N) (X := fun n => w n - w' n) hk hc hj hcj
    (fun l hl => by
      have e := hw l hl
      have e' := hw' l hl
      beta_reduce
      split_ifs at e e' ⊢ <;> linear_combination e - e') i hi
  linarith

end

/-! ### No arrest above the static threshold -/

section

variable {N : ℕ} {k m kp r : ℝ} {uu vv aa ff : ℕ → ℝ → ℝ}

open Classical in
/-- **Waiting time to the next snap.**  Constant external forces `F`.  If at time `T` the
static equilibrium `w` of the chain with the springs intact at time `T` stretches one of
these springs, `j`, beyond `r`, then some spring that is intact at time `T` snaps no later
than `T + τ`, for every `τ` with `τ (|w j| - r) > waitConst`, the constant being explicit
in the chain length, the stiffnesses, the mass and the energy of the deviation from the
static state at time `T`. -/
theorem SnappingChain.snap_within (h : SnappingChain N k m kp r uu vv aa ff) (hk : 0 < k)
    (hm : 0 < m) (hkp : 0 < kp) {F : ℕ → ℝ} (hF : ∀ i t, ff i t = F i) {T : ℝ} (hT : 0 ≤ T)
    {w : ℕ → ℝ}
    (hw : ∀ i, i ≤ N → 0 = (if i < N then k * (w (i + 1) - w i) else 0)
      - (if 0 < i then k * (w i - w (i - 1)) else 0)
      - (if IntactSince r (uu i) T then kp else 0) * w i + F i)
    {j : ℕ} (hj : j ≤ N) (hjI : IntactSince r (uu j) T) (hover : r < |w j|) {τ : ℝ}
    (hτ : waitConst N k m kp (linEnergy N k m (fun i => if IntactSince r (uu i) T then kp else 0)
      (fun i t => uu i t - w i) vv T) < τ * (|w j| - r)) :
    ∃ t, T < t ∧ t ≤ T + τ ∧ ∃ i, i ≤ N ∧ IntactSince r (uu i) T ∧ ¬IntactSince r (uu i) t := by
  have hcnn : ∀ i, 0 ≤ (fun i => if IntactSince r (uu i) T then kp else 0) i := fun i => by
    beta_reduce; split_ifs <;> positivity
  have hgap : 0 < |w j| - r := by linarith
  have hW0 := waitConst_nonneg (N := N) hk hm hkp
    (linEnergy_nonneg (N := N) (d := fun i t => uu i t - w i) (v := vv) hk.le hm.le hcnn T)
  have hτ0 : 0 < τ := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hgap.le
    linarith
  by_contra hcon
  push Not at hcon
  have hstay : ∀ i, i ≤ N → ∀ t, T ≤ t → t ≤ T + τ →
      (if IntactSince r (uu i) t then kp else 0) = (if IntactSince r (uu i) T then kp else 0) := by
    intro i hi t ht ht'
    by_cases hI : IntactSince r (uu i) T
    · have : IntactSince r (uu i) t := by
        rcases ht.eq_or_lt with rfl | hlt
        · exact hI
        · exact hcon t hlt ht' i hi hI
      rw [if_pos hI, if_pos this]
    · rw [if_neg hI, if_neg fun h' => hI (h'.mono ht)]
  have hlin : LinearChain N k m T (T + τ) (fun i => if IntactSince r (uu i) T then kp else 0)
      (fun i t => uu i t - w i) vv aa := by
    refine ⟨fun i t => (h.du i t).sub_const (w i), fun i t ht => h.dv i t (hT.trans ht),
      h.cv, fun i hi t ht ht' => ?_⟩
    have e := h.newton i hi t (hT.trans ht)
    rw [hstay i hi t ht ht'.le, hF] at e
    have e2 := hw i hi
    beta_reduce
    split_ifs at e e2 ⊢ <;> linear_combination e - e2
  have h1 := hlin.integral_bdd hk hm hcnn hj (by beta_reduce; rw [if_pos hjI]; exact hkp)
    (T + τ) (by linarith) le_rfl
  beta_reduce at h1
  rw [if_pos hjI] at h1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = T + τ := ⟨_, rfl⟩
  rw [← ht] at h1
  have hTt : T < t := by rw [ht]; linarith
  have hIt : IntactSince r (uu j) t := hcon t hTt ht.le j hj hjI
  have h2 : (∫ s in T..t, (uu j s - w j)) = (∫ s in T..t, uu j s) - (t - T) * w j := by
    rw [intervalIntegral.integral_sub ((h.cu j).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  have h3 : |∫ s in T..t, uu j s| ≤ r * (t - T) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := t) (C := r)
      (f := uu j) (fun x hx => by
        rw [uIoc_of_le hTt.le] at hx
        exact (hIt x (hT.trans hx.1.le) hx.2).le)
    rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hTt)] at this
  rw [h2] at h1
  have e : |(t - T) * w j| = (t - T) * |w j| := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr hTt)]
  have h4 := abs_sub_abs_le_abs_sub ((t - T) * w j) (∫ s in T..t, uu j s)
  rw [abs_sub_comm] at h1
  rw [e] at h4
  have h5 : t - T = τ := by rw [ht]; ring
  rw [h5] at h1 h3 h4
  have h6 : τ * (|w j| - r) = τ * |w j| - r * τ := by ring
  linarith

open Classical in
/-- **The crack cannot arrest above the static threshold.**  Constant external forces `F`.
If at time `T` the static equilibrium `w` of the chain with the springs intact at time `T`
stretches one of these springs beyond `r`, then some spring that is intact at time `T`
snaps later. -/
theorem SnappingChain.no_arrest (h : SnappingChain N k m kp r uu vv aa ff) (hk : 0 < k)
    (hm : 0 < m) (hkp : 0 < kp) {F : ℕ → ℝ} (hF : ∀ i t, ff i t = F i) {T : ℝ} (hT : 0 ≤ T)
    {w : ℕ → ℝ}
    (hw : ∀ i, i ≤ N → 0 = (if i < N then k * (w (i + 1) - w i) else 0)
      - (if 0 < i then k * (w i - w (i - 1)) else 0)
      - (if IntactSince r (uu i) T then kp else 0) * w i + F i)
    {j : ℕ} (hj : j ≤ N) (hjI : IntactSince r (uu j) T) (hover : r < |w j|) :
    ∃ t, T < t ∧ ∃ i, i ≤ N ∧ IntactSince r (uu i) T ∧ ¬IntactSince r (uu i) t := by
  have hgap : 0 < |w j| - r := by linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = waitConst N k m kp
      (linEnergy N k m (fun i => if IntactSince r (uu i) T then kp else 0)
        (fun i t => uu i t - w i) vv T) := ⟨_, rfl⟩
  obtain ⟨t, h1, _, h2⟩ := h.snap_within hk hm hkp hF hT hw hj hjI hover
    (τ := C / (|w j| - r) + 1) (by
      rw [← hC]
      have : (C / (|w j| - r) + 1) * (|w j| - r) = C + (|w j| - r) := by field_simp
      linarith)
  exact ⟨t, h1, h2⟩

open Classical in
/-- **Crack advance from the static state alone.**  At any time `T` at which at least one
spring is intact, the chain with the springs intact at `T` has a static equilibrium `w`
under the constant load, and whenever `w` stretches an intact spring beyond `r`, another
spring snaps after `T`. -/
theorem SnappingChain.advance (h : SnappingChain N k m kp r uu vv aa ff) (hk : 0 < k)
    (hm : 0 < m) (hkp : 0 < kp) {F : ℕ → ℝ} (hF : ∀ i t, ff i t = F i) {T : ℝ} (hT : 0 ≤ T)
    {j₀ : ℕ} (hj₀ : j₀ ≤ N) (hI₀ : IntactSince r (uu j₀) T) :
    ∃ w : ℕ → ℝ,
      (∀ i, i ≤ N → 0 = (if i < N then k * (w (i + 1) - w i) else 0)
        - (if 0 < i then k * (w i - w (i - 1)) else 0)
        - (if IntactSince r (uu i) T then kp else 0) * w i + F i) ∧
      ((∃ j, j ≤ N ∧ IntactSince r (uu j) T ∧ r < |w j|) →
        ∃ t, T < t ∧ ∃ i, i ≤ N ∧ IntactSince r (uu i) T ∧ ¬IntactSince r (uu i) t) := by
  obtain ⟨w, hw⟩ := static_equilibrium_exists (N := N) (k := k)
    (c := fun i => if IntactSince r (uu i) T then kp else 0) hk
    (fun i => by beta_reduce; split_ifs <;> positivity) hj₀
    (by beta_reduce; rw [if_pos hI₀]; exact hkp) F
  exact ⟨w, hw, fun ⟨j, hj, hjI, hover⟩ => h.no_arrest hk hm hkp hF hT hw hj hjI hover⟩

end

end LatticeFracture

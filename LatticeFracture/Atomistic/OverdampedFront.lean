/-
# From rest to a steady front: the strongly damped chain under uniform load

Time-stepped, inertia-free chain (drag on every atom, the same load `F` on every atom):

  `u_n ← u_n + τ (k (u_{n+1} - 2 u_n + u_{n-1}) - k_p u_n [n still glued] + F)`,

where an atom's glue spring snaps for good once its displacement has reached `r`.
(`τ` is the time step divided by the drag coefficient.)  Start from rest: every atom at the
glued equilibrium `F/k_p`, the atoms `n ≤ 0` debonded.

For a time step with `τ (2k + k_p) ≤ 1` the update preserves the order of states.  From this:
every atom is eventually debonded (`propagates`), and the number of steps `J(n)` after which
atom `n` is debonded is subadditive, so `J(n)/n` converges (`overdamped_front_speed`): started
from rest, the front reaches a definite average speed.
-/
import Mathlib.Analysis.Subadditive
import Mathlib.Tactic

namespace LatticeFracture

namespace Overdamped

open Filter Topology Set
open Classical

noncomputable section

/-- A state of the chain: displacements and the set of debonded atoms. -/
@[ext] structure FState where
  u : ℤ → ℝ
  S : Set ℤ

/-- `1` while atom `n` is glued (not in `S`), `0` once it is debonded. -/
def glue (S : Set ℤ) (n : ℤ) : ℝ := if n ∈ S then 0 else 1

theorem glue_pos {S : Set ℤ} {n : ℤ} (h : n ∈ S) : glue S n = 0 := by
  unfold glue; exact if_pos h

theorem glue_neg {S : Set ℤ} {n : ℤ} (h : n ∉ S) : glue S n = 1 := by
  unfold glue; exact if_neg h

theorem glue_congr {S T : Set ℤ} {n m : ℤ} (h : n ∈ S ↔ m ∈ T) : glue S n = glue T m := by
  by_cases hn : n ∈ S
  · rw [glue_pos hn, glue_pos (h.mp hn)]
  · rw [glue_neg hn, glue_neg (fun hm => hn (h.mpr hm))]

/-- One explicit time step. -/
def step (k kp F r τ : ℝ) (x : FState) : FState where
  u := fun n => x.u n + τ * (k * (x.u (n + 1) - 2 * x.u n + x.u (n - 1))
      - kp * glue (x.S ∪ {i | r ≤ x.u i}) n * x.u n + F)
  S := x.S ∪ {i | r ≤ x.u i}

/-- The start: rest at the glued equilibrium, atoms `n ≤ 0` debonded. -/
def init (kp F : ℝ) : FState := ⟨fun _ => F / kp, {n | n ≤ 0}⟩

/-- The state after `j` steps. -/
def traj (k kp F r τ : ℝ) (j : ℕ) : FState := (step k kp F r τ)^[j] (init kp F)

/-- Translation along the chain. -/
def shift (m : ℤ) (x : FState) : FState := ⟨fun n => x.u (n + m), {n | n + m ∈ x.S}⟩

/-- Order of states: more displaced and more debonded. -/
def FState.le (x y : FState) : Prop := (∀ n, x.u n ≤ y.u n) ∧ x.S ⊆ y.S

theorem FState.le_trans {x y z : FState} (h1 : x.le y) (h2 : y.le z) : x.le z :=
  ⟨fun n => (h1.1 n).trans (h2.1 n), h1.2.trans h2.2⟩

variable {k kp F r τ : ℝ}

theorem step_mono (hk : 0 ≤ k) (hkp : 0 ≤ kp) (hτ : 0 ≤ τ) (hc : τ * (2 * k + kp) ≤ 1)
    {x y : FState} (h : x.le y) (hx : ∀ n, 0 ≤ x.u n) :
    (step k kp F r τ x).le (step k kp F r τ y) := by
  obtain ⟨hu, hS⟩ := h
  have hSS : x.S ∪ {i | r ≤ x.u i} ⊆ y.S ∪ {i | r ≤ y.u i} := by
    rintro n (hn | hn)
    · exact Or.inl (hS hn)
    · exact Or.inr (le_trans (show r ≤ x.u n from hn) (hu n))
  refine ⟨fun n => ?_, hSS⟩
  have h1 := sub_nonneg.mpr (hu n)
  have h2 := sub_nonneg.mpr (hu (n + 1))
  have h3 := sub_nonneg.mpr (hu (n - 1))
  have h0 := hx n
  have hτk : 0 ≤ τ * k := mul_nonneg hτ hk
  have hτp : 0 ≤ τ * kp := mul_nonneg hτ hkp
  have hc' : 0 ≤ 1 - 2 * (τ * k) - τ * kp := by nlinarith
  have hc'' : 0 ≤ 1 - 2 * (τ * k) := by linarith
  have p2 := mul_nonneg hτk h2
  have p3 := mul_nonneg hτk h3
  simp only [step]
  by_cases hxn : n ∈ x.S ∪ {i | r ≤ x.u i}
  · have hyn := hSS hxn
    rw [glue_pos hxn, glue_pos hyn]
    nlinarith [mul_nonneg hc'' h1]
  · rw [glue_neg hxn]
    by_cases hyn : n ∈ y.S ∪ {i | r ≤ y.u i}
    · rw [glue_pos hyn]
      nlinarith [mul_nonneg hc'' h1, mul_nonneg hτp h0]
    · rw [glue_neg hyn]
      nlinarith [mul_nonneg hc' h1]

theorem step_nonneg (hk : 0 ≤ k) (hkp : 0 ≤ kp) (hτ : 0 ≤ τ) (hc : τ * (2 * k + kp) ≤ 1)
    (hF : 0 ≤ F) {x : FState} (hx : ∀ n, 0 ≤ x.u n) : ∀ n, 0 ≤ (step k kp F r τ x).u n := by
  intro n
  have hτk : 0 ≤ τ * k := mul_nonneg hτ hk
  have hτp : 0 ≤ τ * kp := mul_nonneg hτ hkp
  have hc' : 0 ≤ 1 - 2 * (τ * k) - τ * kp := by nlinarith
  have hc'' : 0 ≤ 1 - 2 * (τ * k) := by linarith
  have p2 := mul_nonneg hτk (hx (n + 1))
  have p3 := mul_nonneg hτk (hx (n - 1))
  have pF := mul_nonneg hτ hF
  simp only [step]
  by_cases h : n ∈ x.S ∪ {i | r ≤ x.u i}
  · rw [glue_pos h]; nlinarith [mul_nonneg hc'' (hx n)]
  · rw [glue_neg h]; nlinarith [mul_nonneg hc' (hx n)]

theorem step_shift (m : ℤ) (x : FState) :
    step k kp F r τ (shift m x) = shift m (step k kp F r τ x) := by
  have e1 : ∀ n : ℤ, n + 1 + m = n + m + 1 := fun n => by ring
  have e2 : ∀ n : ℤ, n - 1 + m = n + m - 1 := fun n => by ring
  ext n
  · have hg : glue ({n | n + m ∈ x.S} ∪ {i | r ≤ x.u (i + m)}) n
        = glue (x.S ∪ {i | r ≤ x.u i}) (n + m) :=
      glue_congr (by simp only [Set.mem_union, Set.mem_setOf_eq])
    simp only [step, shift, e1, e2, hg]
  · simp only [step, shift, Set.mem_union, Set.mem_setOf_eq]

theorem traj_succ (j : ℕ) : traj k kp F r τ (j + 1) = step k kp F r τ (traj k kp F r τ j) :=
  Function.iterate_succ_apply' _ _ _

theorem traj_S_succ (j : ℕ) :
    (traj k kp F r τ (j + 1)).S
      = (traj k kp F r τ j).S ∪ {i | r ≤ (traj k kp F r τ j).u i} := by
  rw [traj_succ]; rfl

theorem traj_u_succ (j : ℕ) (n : ℤ) :
    (traj k kp F r τ (j + 1)).u n = (traj k kp F r τ j).u n
      + τ * (k * ((traj k kp F r τ j).u (n + 1) - 2 * (traj k kp F r τ j).u n
          + (traj k kp F r τ j).u (n - 1))
        - kp * glue (traj k kp F r τ (j + 1)).S n * (traj k kp F r τ j).u n + F) := by
  rw [traj_S_succ, traj_succ]; rfl

section main

variable (hk : 0 < k) (hkp : 0 < kp) (hF : 0 < F) (hτ : 0 < τ) (hc : τ * (2 * k + kp) ≤ 1)
include hk hkp hF hτ hc

theorem traj_nonneg (j : ℕ) : ∀ n, 0 ≤ (traj k kp F r τ j).u n := by
  induction j with
  | zero => intro n; show 0 ≤ F / kp; positivity
  | succ j ih => rw [traj_succ]; exact step_nonneg hk.le hkp.le hτ.le hc hF.le ih

theorem init_le_step : (init kp F).le (step k kp F r τ (init kp F)) := by
  refine ⟨fun n => ?_, subset_union_left⟩
  have e : kp * (F / kp) = F := by field_simp
  have pF := mul_pos hτ hF
  simp only [step, init]
  by_cases h : n ∈ ({n | n ≤ 0} ∪ {i | r ≤ F / kp} : Set ℤ)
  · rw [glue_pos h]; nlinarith
  · rw [glue_neg h, mul_one, e]; nlinarith

theorem traj_le_succ (j : ℕ) : (traj k kp F r τ j).le (traj k kp F r τ (j + 1)) := by
  induction j with
  | zero => rw [traj_succ]; exact init_le_step hk hkp hF hτ hc
  | succ j ih =>
    rw [traj_succ (j + 1), traj_succ j]
    rw [traj_succ j] at ih
    exact step_mono hk.le hkp.le hτ.le hc ih (traj_nonneg hk hkp hF hτ hc j)

theorem traj_mono {i j : ℕ} (h : i ≤ j) : (traj k kp F r τ i).le (traj k kp F r τ j) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨fun _ => le_rfl, subset_rfl⟩
  | succ j _ ih => exact FState.le_trans ih (traj_le_succ hk hkp hF hτ hc j)

/-- The profile decreases along the chain and the debonded set is a lower set. -/
theorem shift_one_le (j : ℕ) : (shift 1 (traj k kp F r τ j)).le (traj k kp F r τ j) := by
  induction j with
  | zero =>
    refine ⟨fun n => le_rfl, fun n hn => ?_⟩
    have : n + 1 ≤ 0 := hn
    show n ≤ 0
    omega
  | succ j ih =>
    rw [traj_succ, ← step_shift]
    exact step_mono hk.le hkp.le hτ.le hc ih fun n => traj_nonneg hk hkp hF hτ hc j (n + 1)

theorem u_anti (j : ℕ) (n : ℤ) : (traj k kp F r τ j).u (n + 1) ≤ (traj k kp F r τ j).u n :=
  (shift_one_le hk hkp hF hτ hc j).1 n

theorem S_down {j : ℕ} {n m : ℤ} (hn : n ∈ (traj k kp F r τ j).S) (hm : m ≤ n) :
    m ∈ (traj k kp F r τ j).S := by
  obtain ⟨i, hi⟩ := Int.le.dest hm
  have key : ∀ i : ℕ, n - i ∈ (traj k kp F r τ j).S := by
    intro i
    induction i with
    | zero => simpa using hn
    | succ i ih =>
      have e : n - ((i + 1 : ℕ) : ℤ) + 1 = n - i := by push_cast; ring
      have h1 : n - ((i + 1 : ℕ) : ℤ) ∈ (shift 1 (traj k kp F r τ j)).S := by
        show n - ((i + 1 : ℕ) : ℤ) + 1 ∈ (traj k kp F r τ j).S
        rw [e]; exact ih
      exact (shift_one_le hk hkp hF hτ hc j).2 h1
  have e : m = n - i := by omega
  rw [e]; exact key i

/-- Comparison with the translated later state. -/
theorem shift_compare {m : ℤ} {a : ℕ} (hm : m ∈ (traj k kp F r τ a).S) (j : ℕ) :
    (traj k kp F r τ j).le (shift m (traj k kp F r τ (a + j))) := by
  induction j with
  | zero =>
    refine ⟨fun n => ?_, fun n hn => ?_⟩
    · exact (traj_mono hk hkp hF hτ hc (Nat.zero_le a)).1 (n + m)
    · have h0 : n ≤ 0 := hn
      exact S_down hk hkp hF hτ hc hm (by omega)
  | succ j ih =>
    rw [← add_assoc, traj_succ, traj_succ (a + j), ← step_shift]
    exact step_mono hk.le hkp.le hτ.le hc ih (traj_nonneg hk hkp hF hτ hc j)

/-- Nothing moves ahead of the influence of the start. -/
theorem local_eq (hr : F / kp < r) (j : ℕ) :
    ∀ n : ℤ, (j : ℤ) + 1 ≤ n → (traj k kp F r τ j).u n = F / kp ∧ n ∉ (traj k kp F r τ j).S := by
  induction j with
  | zero =>
    intro n hn
    refine ⟨rfl, fun h => ?_⟩
    have : n ≤ 0 := h
    simp at hn
    omega
  | succ j ih =>
    intro n hn
    push_cast at hn
    obtain ⟨a1, a2⟩ := ih n (by omega)
    obtain ⟨b1, -⟩ := ih (n + 1) (by omega)
    obtain ⟨c1, -⟩ := ih (n - 1) (by omega)
    have hnS : n ∉ (traj k kp F r τ (j + 1)).S := by
      rw [traj_S_succ]
      rintro (h | h)
      · exact a2 h
      · have : r ≤ (traj k kp F r τ j).u n := h
        rw [a1] at this; linarith
    refine ⟨?_, hnS⟩
    rw [traj_u_succ, glue_neg hnS, a1, b1, c1, mul_one]
    have e : kp * (F / kp) = F := by field_simp
    rw [e]; ring

/-- Convergence passes one site to the left. -/
theorem conv_pred {n : ℤ}
    (h0 : ∃ ℓ, Tendsto (fun j => (traj k kp F r τ j).u n) atTop (𝓝 ℓ))
    (h1 : ∃ ℓ, Tendsto (fun j => (traj k kp F r τ j).u (n + 1)) atTop (𝓝 ℓ)) :
    ∃ ℓ, Tendsto (fun j => (traj k kp F r τ j).u (n - 1)) atTop (𝓝 ℓ) := by
  obtain ⟨ℓ₀, hf⟩ := h0
  obtain ⟨ℓ₁, hg⟩ := h1
  have hf1 : Tendsto (fun j => (traj k kp F r τ (j + 1)).u n) atTop (𝓝 ℓ₀) :=
    hf.comp (tendsto_add_atTop_nat 1)
  have hκ : ∃ (κ : ℝ) (j₀ : ℕ), ∀ j, j₀ ≤ j →
      kp * glue (traj k kp F r τ (j + 1)).S n * (traj k kp F r τ j).u n
        = κ * (traj k kp F r τ j).u n := by
    by_cases hex : ∃ j₀, n ∈ (traj k kp F r τ j₀).S
    · obtain ⟨j₀, hj₀⟩ := hex
      refine ⟨0, j₀, fun j hj => ?_⟩
      rw [glue_pos ((traj_mono hk hkp hF hτ hc (by omega : j₀ ≤ j + 1)).2 hj₀)]; ring
    · push Not at hex
      exact ⟨kp, 0, fun j _ => by rw [glue_neg (hex (j + 1)), mul_one]⟩
  obtain ⟨κ, j₀, hκ⟩ := hκ
  have ht := (((((hf1.sub hf).div_const τ).sub_const F).add (hf.const_mul κ)).div_const k).add
    ((hf.const_mul 2).sub hg)
  refine ⟨_, ht.congr' (eventually_atTop.mpr ⟨j₀, fun j hj => ?_⟩)⟩
  have e := traj_u_succ (k := k) (kp := kp) (F := F) (r := r) (τ := τ) j n
  rw [hκ j hj] at e
  beta_reduce
  rw [e]
  field_simp
  ring

/-- **The front never stops**: every atom is eventually debonded. -/
theorem propagates (N : ℤ) : ∃ j, N ∈ (traj k kp F r τ j).S := by
  by_contra hcon
  push Not at hcon
  have hno : ∀ n : ℤ, N ≤ n → ∀ j, n ∉ (traj k kp F r τ j).S := fun n hn j h =>
    hcon j (S_down hk hkp hF hτ hc h hn)
  have hlt : ∀ n : ℤ, N ≤ n → ∀ j, (traj k kp F r τ j).u n < r := by
    intro n hn j
    by_contra h
    push Not at h
    exact hno n hn (j + 1) (by rw [traj_S_succ]; exact Or.inr h)
  have hmono : ∀ n : ℤ, Monotone fun j => (traj k kp F r τ j).u n := fun n =>
    monotone_nat_of_le_succ fun j => (traj_le_succ hk hkp hF hτ hc j).1 n
  have hconvR : ∀ n : ℤ, N ≤ n →
      ∃ ℓ, Tendsto (fun j => (traj k kp F r τ j).u n) atTop (𝓝 ℓ) := fun n hn =>
    ⟨_, tendsto_atTop_ciSup (hmono n) ⟨r, by rintro _ ⟨j, rfl⟩; exact (hlt n hn j).le⟩⟩
  have hconvL : ∀ i : ℕ, (∃ ℓ, Tendsto (fun j => (traj k kp F r τ j).u (N - i)) atTop (𝓝 ℓ))
      ∧ ∃ ℓ, Tendsto (fun j => (traj k kp F r τ j).u (N - i + 1)) atTop (𝓝 ℓ) := by
    intro i
    induction i with
    | zero => exact ⟨by simpa using hconvR N le_rfl, by simpa using hconvR (N + 1) (by omega)⟩
    | succ i ih =>
      have h := conv_pred hk hkp hF hτ hc ih.1 ih.2
      have e1 : N - ((i + 1 : ℕ) : ℤ) = N - i - 1 := by push_cast; ring
      have e2 : N - ((i + 1 : ℕ) : ℤ) + 1 = N - i := by push_cast; ring
      rw [e1, ← e1, e2]
      rw [e1]
      exact ⟨h, ih.1⟩
  have hconv : ∀ n : ℤ, ∃ ℓ, Tendsto (fun j => (traj k kp F r τ j).u n) atTop (𝓝 ℓ) := by
    intro n
    rcases le_total N n with h | h
    · exact hconvR n h
    · obtain ⟨i, hi⟩ := Int.le.dest h
      have e : n = N - i := by omega
      rw [e]; exact (hconvL i).1
  choose ū hū using hconv
  -- limit equation at debonded sites
  have hlim : ∀ n : ℤ, n ≤ 0 → k * (ū (n + 1) - 2 * ū n + ū (n - 1)) + F = 0 := by
    intro n hn
    have hin : ∀ j, n ∈ (traj k kp F r τ j).S := fun j =>
      (traj_mono hk hkp hF hτ hc (Nat.zero_le j)).2 (show n ≤ 0 from hn)
    have hL : Tendsto (fun j => (traj k kp F r τ (j + 1)).u n) atTop (𝓝 (ū n)) :=
      (hū n).comp (tendsto_add_atTop_nat 1)
    have hR := (hū n).add ((((((hū (n + 1)).sub ((hū n).const_mul 2)).add
      (hū (n - 1))).const_mul k).add_const F).const_mul τ)
    have heq : (fun j => (traj k kp F r τ (j + 1)).u n) = fun j => (traj k kp F r τ j).u n
        + τ * (k * ((traj k kp F r τ j).u (n + 1) - 2 * (traj k kp F r τ j).u n
          + (traj k kp F r τ j).u (n - 1)) + F) := by
      funext j
      rw [traj_u_succ, glue_pos (hin (j + 1))]
      ring
    rw [heq] at hL
    have := tendsto_nhds_unique hL hR
    have hτ' := hτ.ne'
    have h3 : τ * (k * (ū (n + 1) - 2 * ū n + ū (n - 1)) + F) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hτ'
    · exact h
  have hanti : ∀ n : ℤ, ū n ≤ ū (n - 1) := by
    intro n
    refine le_of_tendsto_of_tendsto' (hū n) (hū (n - 1)) fun j => ?_
    have := u_anti (r := r) hk hkp hF hτ hc j (n - 1)
    rwa [sub_add_cancel] at this
  -- second differences are constant and negative: contradiction
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun i : ℕ => ū (-(i : ℤ) - 1) - ū (-(i : ℤ)) := ⟨_, rfl⟩
  have hg0 : ∀ i, 0 ≤ g i := fun i => by rw [hg]; exact sub_nonneg.mpr (hanti _)
  have hstep : ∀ i, g (i + 1) = g i - F / k := by
    intro i
    have h := hlim (-(i : ℤ) - 1) (by omega)
    have e1 : -(i : ℤ) - 1 + 1 = -(i : ℤ) := by ring
    have e2 : -(((i + 1 : ℕ) : ℤ)) = -(i : ℤ) - 1 := by push_cast; ring
    rw [e1] at h
    rw [hg]
    beta_reduce
    rw [e2]
    field_simp
    linarith
  have hgi : ∀ i : ℕ, g i = g 0 - i * (F / k) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [hstep, ih]; push_cast; ring
  obtain ⟨i, hi⟩ := exists_nat_gt (g 0 / (F / k))
  have hFk : 0 < F / k := div_pos hF hk
  have := hg0 i
  rw [hgi i] at this
  rw [div_lt_iff₀ hFk] at hi
  linarith

/-- The number of steps after which atom `n` is debonded. -/
def snapStep (k kp F r τ : ℝ) (n : ℕ) : ℕ := sInf {j | (n : ℤ) ∈ (traj k kp F r τ j).S}

theorem snapStep_mem (n : ℕ) : (n : ℤ) ∈ (traj k kp F r τ (snapStep k kp F r τ n)).S :=
  Nat.sInf_mem (s := {j | (n : ℤ) ∈ (traj k kp F r τ j).S}) (propagates hk hkp hF hτ hc n)

omit hk hkp hF hτ hc in
theorem snapStep_le {n j : ℕ} (h : (n : ℤ) ∈ (traj k kp F r τ j).S) :
    snapStep k kp F r τ n ≤ j :=
  Nat.sInf_le (s := {j | (n : ℤ) ∈ (traj k kp F r τ j).S}) h

theorem snapStep_subadd (m n : ℕ) :
    snapStep k kp F r τ (m + n) ≤ snapStep k kp F r τ m + snapStep k kp F r τ n := by
  have h := (shift_compare hk hkp hF hτ hc (snapStep_mem hk hkp hF hτ hc m)
    (snapStep k kp F r τ n)).2 (snapStep_mem hk hkp hF hτ hc n)
  have h' : (n : ℤ) + m ∈ (traj k kp F r τ (snapStep k kp F r τ m + snapStep k kp F r τ n)).S := h
  apply snapStep_le
  have e : ((m + n : ℕ) : ℤ) = (n : ℤ) + m := by push_cast; ring
  rw [e]; exact h'

theorem le_snapStep (hr : F / kp < r) (n : ℕ) : n ≤ snapStep k kp F r τ n := by
  by_contra h
  push Not at h
  have h1 := (local_eq hk hkp hF hτ hc hr (snapStep k kp F r τ n) n (by omega)).2
  exact h1 (snapStep_mem hk hkp hF hτ hc n)

/-- **From rest to a definite speed.**  In the strongly damped, uniformly loaded chain started
from rest, every atom is eventually debonded, and the number of time steps `J(n)` needed to
debond atom `n` satisfies `J(n)/n → L` for some `L ≥ 1`: the front reaches the average speed
`1/L` atoms per step. -/
theorem overdamped_front_speed (hr : F / kp < r) :
    (∀ N : ℤ, ∃ j, N ∈ (traj k kp F r τ j).S) ∧
      ∃ L : ℝ, 1 ≤ L ∧
        Tendsto (fun n : ℕ => (snapStep k kp F r τ n : ℝ) / n) atTop (𝓝 L) := by
  refine ⟨propagates hk hkp hF hτ hc, ?_⟩
  have hsub : Subadditive fun n : ℕ => (snapStep k kp F r τ n : ℝ) := fun m n => by
    have := snapStep_subadd (r := r) hk hkp hF hτ hc m n
    show (snapStep k kp F r τ (m + n) : ℝ) ≤ snapStep k kp F r τ m + snapStep k kp F r τ n
    exact_mod_cast this
  have hbdd : BddBelow (range fun n : ℕ => (snapStep k kp F r τ n : ℝ) / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have ht := hsub.tendsto_lim hbdd
  refine ⟨_, ?_, ht⟩
  refine ge_of_tendsto ht (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn0, one_mul]
  exact_mod_cast le_snapStep hk hkp hF hτ hc hr n

end main

end

end Overdamped

end LatticeFracture

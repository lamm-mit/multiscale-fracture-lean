/-
# The time-dependent snapping chain: energy and a bound on crack advance

A finite chain of atoms `0, …, N` with nearest-neighbour bonds of stiffness `k`, each atom
tied to the substrate by a spring of stiffness `k_p` that snaps irreversibly the first time
its stretch reaches `r`, driven by arbitrary external forces `f i t`.  No steadiness is
assumed: this is the transient problem, started at time `0` from any state.

* `springEnergy`: the energy account of one substrate spring, its elastic energy while
  intact and the bond energy `k_p r²/2` once snapped.  It is continuous in time.
* `SnappingChain.energy_hasDerivWithinAt`: the total energy (kinetic + bonds + substrate
  account) has right derivative equal to the power of the external forces.
* `SnappingChain.energy_conserved`: without external forces it is constant.
* `SnappingChain.broken_le`: the number of snapped springs times `k_p r²/2` is at most the
  total energy; `SnappingChain.broken_le_of_power`: with external power at most `P` it is at
  most `E(0) + P t`.  So the crack cannot advance faster on average than `P / (k_p r²/2)`
  bonds per unit time, and without loading it stops after at most `E(0)/(k_p r²/2)` bonds.

This bounds the transient crack from above by energy alone.  It does not show that the
transient crack approaches the steady crack.
-/
import LatticeFracture.Atomistic.Admissible
import Mathlib.Analysis.Calculus.MeanValue

namespace LatticeFracture

open Set Filter Topology

/-- The substrate spring of an atom with displacement history `u` is intact at time `t` if
its stretch has stayed below `r` at all times in `[0, t]`. -/
def IntactSince (r : ℝ) (u : ℝ → ℝ) (t : ℝ) : Prop := ∀ s, 0 ≤ s → s ≤ t → |u s| < r

theorem IntactSince.mono {r : ℝ} {u : ℝ → ℝ} {s t : ℝ} (h : IntactSince r u t) (hs : s ≤ t) :
    IntactSince r u s := fun x hx hxs => h x hx (hxs.trans hs)

open Classical in
/-- Energy account of one substrate spring: elastic energy while intact, bond energy
`k_p r²/2` after it has snapped. -/
noncomputable def springEnergy (kp r : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  if IntactSince r u t then kp / 2 * u t ^ 2 else kp / 2 * r ^ 2

variable {kp r : ℝ} {u : ℝ → ℝ}

open Classical in
/-- Right derivative of the spring account: the power of the spring force while intact,
zero afterwards. -/
theorem springEnergy_hasDerivWithinAt {v t : ℝ} (hc : Continuous u) (hu : HasDerivAt u v t)
    (ht : 0 ≤ t) :
    HasDerivWithinAt (springEnergy kp r u)
      ((if IntactSince r u t then kp else 0) * u t * v) (Ici t) t := by
  by_cases hi : IntactSince r u t
  · rw [if_pos hi]
    have hlt : |u t| < r := hi t ht le_rfl
    have hev : ∀ᶠ s in 𝓝 t, |u s| < r :=
      (continuous_abs.comp hc).continuousAt.eventually (gt_mem_nhds hlt)
    obtain ⟨l, b, hmem, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
    have hg : HasDerivWithinAt (fun s => kp / 2 * u s ^ 2) (kp * u t * v) (Ici t) t := by
      have := ((hu.pow 2).const_mul (kp / 2)).hasDerivWithinAt (s := Ici t)
      refine this.congr_deriv ?_
      simp; ring
    refine hg.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE hmem.2] with s hs
      have : IntactSince r u s := by
        intro x hx hxs
        rcases le_or_gt x t with h | h
        · exact hi x hx h
        · exact hsub ⟨lt_trans hmem.1 h, lt_of_le_of_lt hxs hs.2⟩
      unfold springEnergy
      rw [if_pos this]
    · unfold springEnergy
      rw [if_pos hi]
  · rw [if_neg hi, zero_mul, zero_mul]
    refine (hasDerivWithinAt_const t (Ici t) (kp / 2 * r ^ 2)).congr ?_ ?_
    · intro s hs
      unfold springEnergy
      rw [if_neg fun h => hi (h.mono hs)]
    · unfold springEnergy
      rw [if_neg hi]

open Classical in
/-- The spring account is continuous in time (the elastic energy reaches `k_p r²/2` exactly
when the spring snaps). -/
theorem springEnergy_continuousOn (hd : ∀ t, ∃ v, HasDerivAt u v t) :
    ContinuousOn (springEnergy kp r u) (Ici 0) := by
  have hc : Continuous u :=
    continuous_iff_continuousAt.mpr fun t => (hd t).choose_spec.continuousAt
  have hg : Continuous fun s => kp / 2 * u s ^ 2 := by fun_prop
  have hright : ∀ t, 0 ≤ t → ContinuousWithinAt (springEnergy kp r u) (Ici t) t := fun t ht =>
    (springEnergy_hasDerivWithinAt hc (hd t).choose_spec ht).continuousWithinAt
  intro t ht
  rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with h0 | hpos
  · subst h0; exact hright 0 le_rfl
  refine ContinuousAt.continuousWithinAt ?_
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨?_, hright t hpos.le⟩
  by_cases hi : IntactSince r u t
  · refine hg.continuousWithinAt.congr (fun s hs => ?_) ?_
    · unfold springEnergy; rw [if_pos (hi.mono hs)]
    · unfold springEnergy; rw [if_pos hi]
  · by_cases hex : ∃ s₀, s₀ < t ∧ ¬IntactSince r u s₀
    · obtain ⟨s₀, hs₀, hn⟩ := hex
      have hev : (fun _ : ℝ => kp / 2 * r ^ 2) =ᶠ[𝓝 t] springEnergy kp r u := by
        filter_upwards [Ioi_mem_nhds hs₀] with s hs
        unfold springEnergy
        rw [if_neg fun h => hn (h.mono (le_of_lt hs))]
      exact (continuousAt_const.congr hev).continuousWithinAt
    · push_neg at hex
      have hge : r ≤ |u t| := by
        by_contra hcon
        apply hi
        intro x hx hxt
        rcases hxt.eq_or_lt with rfl | hlt
        · exact not_le.mp hcon
        · exact hex x hlt x hx le_rfl
      have hle : |u t| ≤ r := by
        by_contra hcon
        have hev : ∀ᶠ s in 𝓝 t, r < |u s| :=
          (continuous_abs.comp hc).continuousAt.eventually (lt_mem_nhds (not_le.mp hcon))
        obtain ⟨l, b, hmem, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
        set s : ℝ := max ((l + t) / 2) (t / 2) with hs
        have h1 : s < t := max_lt (by linarith [hmem.1]) (by linarith)
        have h2 : l < s := lt_of_lt_of_le (by linarith [hmem.1]) (le_max_left _ _)
        have h3 : 0 ≤ s := le_trans (by linarith) (le_max_right _ _)
        have h4 : r < |u s| := hsub ⟨h2, lt_trans h1 hmem.2⟩
        have h5 := hex s h1 s h3 le_rfl
        linarith
      have heq : u t ^ 2 = r ^ 2 := by
        rw [← sq_abs, le_antisymm hle hge]
      refine hg.continuousWithinAt.congr (fun s hs => ?_) ?_
      · rcases (show s ≤ t from hs).eq_or_lt with rfl | hlt
        · unfold springEnergy; rw [if_neg hi, heq]
        · unfold springEnergy; rw [if_pos (hex s hlt)]
      · unfold springEnergy; rw [if_neg hi, heq]

theorem springEnergy_nonneg (hkp : 0 ≤ kp) (t : ℝ) : 0 ≤ springEnergy kp r u t := by
  unfold springEnergy
  split_ifs <;> positivity

/-! ### The chain -/

open Classical in
/-- A motion of the snapping chain on atoms `0, …, N` for times `t ≥ 0`: `v = u̇`, `a` is the
right derivative of `v` (the acceleration jumps when a spring snaps), and Newton's law holds
with the substrate spring of each atom acting while it is intact, plus external forces `f`. -/
structure SnappingChain (N : ℕ) (k m kp r : ℝ) (u v a f : ℕ → ℝ → ℝ) : Prop where
  du : ∀ i t, HasDerivAt (u i) (v i t) t
  dv : ∀ i t, 0 ≤ t → HasDerivWithinAt (v i) (a i t) (Ici t) t
  cv : ∀ i, Continuous (v i)
  newton : ∀ i, i ≤ N → ∀ t, 0 ≤ t → m * a i t
    = (if i < N then k * (u (i + 1) t - u i t) else 0)
      - (if 0 < i then k * (u i t - u (i - 1) t) else 0)
      - (if IntactSince r (u i) t then kp else 0) * u i t + f i t

/-- Total energy: kinetic, substrate account (elastic or snapped), bonds. -/
noncomputable def snapEnergy (N : ℕ) (k m kp r : ℝ) (u v : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), (m / 2 * v i t ^ 2 + springEnergy kp r (u i) t)
    + ∑ i ∈ Finset.range N, k / 2 * (u (i + 1) t - u i t) ^ 2

open Classical in
/-- Number of substrate springs that have snapped by time `t`. -/
noncomputable def brokenCount (N : ℕ) (r : ℝ) (u : ℕ → ℝ → ℝ) (t : ℝ) : ℕ :=
  ((Finset.range (N + 1)).filter fun i => ¬IntactSince r (u i) t).card

section

variable {N : ℕ} {k m : ℝ} {uu vv aa ff : ℕ → ℝ → ℝ}

theorem SnappingChain.cu (h : SnappingChain N k m kp r uu vv aa ff) (i : ℕ) : Continuous (uu i) :=
  continuous_iff_continuousAt.mpr fun t => (h.du i t).continuousAt

/-- **Energy balance of the transient snapping chain**: the right derivative of the total
energy is the power of the external forces.  Snapping costs nothing extra because the energy
of a snapped spring stays on the account. -/
theorem SnappingChain.energy_hasDerivWithinAt (h : SnappingChain N k m kp r uu vv aa ff) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (snapEnergy N k m kp r uu vv)
      (∑ i ∈ Finset.range (N + 1), ff i t * vv i t) (Ici t) t := by
  classical
  have h1 : ∀ i ∈ Finset.range (N + 1), HasDerivWithinAt
      (fun t => m / 2 * vv i t ^ 2 + springEnergy kp r (uu i) t)
      (m * vv i t * aa i t + (if IntactSince r (uu i) t then kp else 0) * uu i t * vv i t)
      (Ici t) t := by
    intro i _
    have hk := ((h.dv i t ht).pow 2).const_mul (m / 2)
    have hs := springEnergy_hasDerivWithinAt (kp := kp) (r := r) (h.cu i) (h.du i t) ht
    refine (hk.add hs).congr_deriv ?_
    simp; ring
  have h2 : ∀ i ∈ Finset.range N, HasDerivWithinAt
      (fun t => k / 2 * (uu (i + 1) t - uu i t) ^ 2)
      (k * (uu (i + 1) t - uu i t) * (vv (i + 1) t - vv i t)) (Ici t) t := by
    intro i _
    have := ((((h.du (i + 1) t).sub (h.du i t)).pow 2).const_mul (k / 2)).hasDerivWithinAt
      (s := Ici t)
    refine this.congr_deriv ?_
    simp; ring
  have hsum := (HasDerivWithinAt.fun_sum h1).add (HasDerivWithinAt.fun_sum h2)
  unfold snapEnergy
  refine hsum.congr_deriv ?_
  have e1 : ∀ i ∈ Finset.range (N + 1),
      m * vv i t * aa i t + (if IntactSince r (uu i) t then kp else 0) * uu i t * vv i t
        = vv i t * (if i < N then k * (uu (i + 1) t - uu i t) else 0)
          - vv i t * (if 0 < i then k * (uu i t - uu (i - 1) t) else 0) + ff i t * vv i t := by
    intro i hi
    have := h.newton i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) t ht
    linear_combination (vv i t) * this
  have hA : ∑ i ∈ Finset.range (N + 1), vv i t * (if i < N then k * (uu (i + 1) t - uu i t) else 0)
      = ∑ i ∈ Finset.range N, vv i t * (k * (uu (i + 1) t - uu i t)) := by
    rw [Finset.sum_range_succ, if_neg (lt_irrefl N), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos (Finset.mem_range.mp hi)]
  have hB : ∑ i ∈ Finset.range (N + 1), vv i t * (if 0 < i then k * (uu i t - uu (i - 1) t) else 0)
      = ∑ i ∈ Finset.range N, vv (i + 1) t * (k * (uu (i + 1) t - uu i t)) := by
    rw [Finset.sum_range_succ', if_neg (lt_irrefl 0), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos (Nat.succ_pos i), Nat.add_sub_cancel]
  have hC : ∑ i ∈ Finset.range N, k * (uu (i + 1) t - uu i t) * (vv (i + 1) t - vv i t)
      = ∑ i ∈ Finset.range N, vv (i + 1) t * (k * (uu (i + 1) t - uu i t))
        - ∑ i ∈ Finset.range N, vv i t * (k * (uu (i + 1) t - uu i t)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA, hB, hC]
  ring

theorem SnappingChain.energy_continuousOn (h : SnappingChain N k m kp r uu vv aa ff) :
    ContinuousOn (snapEnergy N k m kp r uu vv) (Ici 0) := by
  unfold snapEnergy
  have h1 : ContinuousOn (fun t => ∑ i ∈ Finset.range (N + 1),
      (m / 2 * vv i t ^ 2 + springEnergy kp r (uu i) t)) (Ici 0) :=
    continuousOn_finsetSum (Finset.range (N + 1)) fun i _ =>
      ((continuous_const.mul ((h.cv i).pow 2)).continuousOn).add
        (springEnergy_continuousOn fun t => ⟨_, h.du i t⟩)
  have h2 : Continuous (fun t => ∑ i ∈ Finset.range N, k / 2 * (uu (i + 1) t - uu i t) ^ 2) :=
    continuous_finsetSum (Finset.range N) fun i _ =>
      continuous_const.mul (((h.cu (i + 1)).sub (h.cu i)).pow 2)
  exact h1.add h2.continuousOn

/-- **Without external forces the energy account is conserved**, through any number of
snapping events. -/
theorem SnappingChain.energy_conserved (h : SnappingChain N k m kp r uu vv aa ff)
    (hf : ∀ i t, ff i t = 0) {t : ℝ} (ht : 0 ≤ t) :
    snapEnergy N k m kp r uu vv t = snapEnergy N k m kp r uu vv 0 := by
  refine constant_of_has_deriv_right_zero (a := 0) (b := t)
    (h.energy_continuousOn.mono Icc_subset_Ici_self) (fun x hx => ?_) t ⟨ht, le_rfl⟩
  have := h.energy_hasDerivWithinAt hx.1
  simpa [hf] using this

/-- With external power at most `P`, the energy account grows at most linearly. -/
theorem SnappingChain.energy_le_of_power (h : SnappingChain N k m kp r uu vv aa ff) {P : ℝ}
    (hP : ∀ s, 0 ≤ s → ∑ i ∈ Finset.range (N + 1), ff i s * vv i s ≤ P) {t : ℝ} (ht : 0 ≤ t) :
    snapEnergy N k m kp r uu vv t ≤ snapEnergy N k m kp r uu vv 0 + P * t := by
  have hB : ∀ x : ℝ, HasDerivAt (fun x => snapEnergy N k m kp r uu vv 0 + P * x) P x := by
    intro x
    have := ((hasDerivAt_id x).const_mul P).const_add (snapEnergy N k m kp r uu vv 0)
    simpa using this
  refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (f' := fun s => ∑ i ∈ Finset.range (N + 1), ff i s * vv i s) (B' := fun _ => P)
    (h.energy_continuousOn.mono Icc_subset_Ici_self)
    (fun x hx => h.energy_hasDerivWithinAt hx.1) (by simp)
    (continuous_iff_continuousAt.mpr fun x => (hB x).continuousAt).continuousOn
    (fun x _ => (hB x).hasDerivWithinAt) (fun x hx => hP x hx.1) ⟨ht, le_rfl⟩

/-- The snapped springs are paid for: their number times the bond energy `k_p r²/2` is at
most the energy account. -/
theorem broken_le_energy (hk : 0 ≤ k) (hm : 0 ≤ m) (hkp : 0 ≤ kp) (t : ℝ) :
    (brokenCount N r uu t : ℝ) * (kp / 2 * r ^ 2) ≤ snapEnergy N k m kp r uu vv t := by
  classical
  unfold snapEnergy brokenCount
  have h1 : (0 : ℝ) ≤ ∑ i ∈ Finset.range N, k / 2 * (uu (i + 1) t - uu i t) ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  have h2 : ∑ i ∈ Finset.range (N + 1), springEnergy kp r (uu i) t
      ≤ ∑ i ∈ Finset.range (N + 1), (m / 2 * vv i t ^ 2 + springEnergy kp r (uu i) t) :=
    Finset.sum_le_sum fun i _ => by
      have : 0 ≤ m / 2 * vv i t ^ 2 := by positivity
      linarith
  have h3 : ∑ i ∈ (Finset.range (N + 1)).filter (fun i => ¬IntactSince r (uu i) t),
        springEnergy kp r (uu i) t
      ≤ ∑ i ∈ Finset.range (N + 1), springEnergy kp r (uu i) t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => springEnergy_nonneg hkp t
  have h4 : ∑ i ∈ (Finset.range (N + 1)).filter (fun i => ¬IntactSince r (uu i) t),
        springEnergy kp r (uu i) t
      = (((Finset.range (N + 1)).filter fun i => ¬IntactSince r (uu i) t).card : ℝ)
        * (kp / 2 * r ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold springEnergy
    rw [if_neg (Finset.mem_filter.mp hi).2]
  linarith

/-- **Crack arrest without loading.**  A chain started with energy `E(0)` and left alone
never snaps more than `E(0) / (k_p r²/2)` springs. -/
theorem SnappingChain.broken_le (h : SnappingChain N k m kp r uu vv aa ff) (hk : 0 ≤ k)
    (hm : 0 ≤ m) (hkp : 0 ≤ kp) (hf : ∀ i t, ff i t = 0) {t : ℝ} (ht : 0 ≤ t) :
    (brokenCount N r uu t : ℝ) * (kp / 2 * r ^ 2) ≤ snapEnergy N k m kp r uu vv 0 := by
  rw [← h.energy_conserved hf ht]
  exact broken_le_energy hk hm hkp t

/-- **Bound on crack advance under loading.**  If the external forces deliver power at most
`P`, the number of snapped springs at time `t` satisfies
`n(t) · k_p r²/2 ≤ E(0) + P t`. -/
theorem SnappingChain.broken_le_of_power (h : SnappingChain N k m kp r uu vv aa ff) (hk : 0 ≤ k)
    (hm : 0 ≤ m) (hkp : 0 ≤ kp) {P : ℝ}
    (hP : ∀ s, 0 ≤ s → ∑ i ∈ Finset.range (N + 1), ff i s * vv i s ≤ P) {t : ℝ} (ht : 0 ≤ t) :
    (brokenCount N r uu t : ℝ) * (kp / 2 * r ^ 2)
      ≤ snapEnergy N k m kp r uu vv 0 + P * t :=
  (broken_le_energy hk hm hkp t).trans (h.energy_le_of_power hP ht)

end

end LatticeFracture

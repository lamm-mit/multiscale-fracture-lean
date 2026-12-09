/-
# The bonded part of the chain: pinning springs, and lattice trapping

The atomistic substrate model of Buehler & Gao (2004): every bonded atom is held to the
substrate by a harmonic pinning spring of stiffness `k_p`, which snaps when its stretch
reaches `r` (so the energy of one substrate bond is `γ = k_p r² / 2`).

Atoms `n = 0, 1, 2, …` are the bonded atoms, atom `0` next to the crack tip; `u n ≥ 0` is
the displacement of atom `n` towards the loaded, debonded part, which pulls on atom `0`
with the force `F`.

Exact results for the lattice:

* `pinnedSolution_isEquilibrium`, `pinned_unique`: the equilibrium of the bonded part is
  `uₙ = u₀ λⁿ` with `u₀ = F λ / (k (1 - λ))`, and it is the only bounded equilibrium.
  Here `λ ∈ (0,1)` is the root of `λ² - (2 + k_p/k) λ + 1 = 0`.
* `intact_iff`: all pinning springs are intact iff `F² / (2k) ≤ γ / λ`.
  So the first substrate bond snaps at the load `F²/(2k) = γ/λ`, which is *higher* than
  the Griffith load `F²/(2k) = γ` by the lattice-trapping factor `1/λ > 1`.
* `tendsto_decayFactor`: `λ → 1` as `k_p / k → 0`: the lattice initiation load converges
  to the Griffith load when the pinning springs are soft compared with the chain (wide
  process zone).  This is the trend of Table I in the paper.
-/
import LatticeFracture.Atomistic.Statics

namespace LatticeFracture

open Filter Topology

/-- Decay factor of the displacement in the bonded part, as a function of `κ = k_p / k`:
the root in `(0,1)` of `λ² - (2 + κ) λ + 1 = 0`. -/
noncomputable def decayFactor (κ : ℝ) : ℝ := (2 + κ - √(κ ^ 2 + 4 * κ)) / 2

theorem decayFactor_quadratic {κ : ℝ} (hκ : 0 ≤ κ) :
    decayFactor κ ^ 2 - (2 + κ) * decayFactor κ + 1 = 0 := by
  have hs : √(κ ^ 2 + 4 * κ) ^ 2 = κ ^ 2 + 4 * κ := Real.sq_sqrt (by positivity)
  unfold decayFactor
  linear_combination (1 / 4 : ℝ) * hs

theorem decayFactor_pos {κ : ℝ} (hκ : 0 < κ) : 0 < decayFactor κ := by
  have h : √(κ ^ 2 + 4 * κ) < 2 + κ := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  unfold decayFactor
  linarith

theorem decayFactor_lt_one {κ : ℝ} (hκ : 0 < κ) : decayFactor κ < 1 := by
  have h : κ < √(κ ^ 2 + 4 * κ) := by
    rw [Real.lt_sqrt hκ.le]
    nlinarith
  unfold decayFactor
  linarith

/-- `λ → 1` as `k_p/k → 0`: soft pinning springs remove the lattice trapping. -/
theorem tendsto_decayFactor : Tendsto decayFactor (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous decayFactor := by
    unfold decayFactor
    fun_prop
  have h := hc.tendsto 0
  have h0 : decayFactor 0 = 1 := by simp [decayFactor]
  rw [h0] at h
  exact tendsto_nhdsWithin_of_tendsto_nhds h

/-- The identity `k_p λ = k (1 - λ)²` for `λ = decayFactor (k_p / k)`. -/
theorem decayFactor_key {k kp : ℝ} (hk : 0 < k) (hkp : 0 < kp) :
    k * (1 - decayFactor (kp / k)) ^ 2 = kp * decayFactor (kp / k) := by
  have hq := decayFactor_quadratic (div_pos hkp hk).le
  have e : kp = k * (kp / k) := by field_simp
  generalize decayFactor (kp / k) = lam at hq ⊢
  generalize kp / k = κ at hq e
  subst e
  linear_combination k * hq

/-- Static equilibrium of the bonded part: force balance on the tip atom (load `F`, chain
bond, pinning spring) and on every atom behind it. -/
def IsPinnedEquilibrium (k kp F : ℝ) (u : ℕ → ℝ) : Prop :=
  (F + k * (u 1 - u 0) - kp * u 0 = 0) ∧
    ∀ n, k * (u (n + 2) - u (n + 1)) - k * (u (n + 1) - u n) - kp * u (n + 1) = 0

/-- Displacement of the tip atom in equilibrium. -/
noncomputable def tipDisplacement (k kp F : ℝ) : ℝ :=
  F * decayFactor (kp / k) / (k * (1 - decayFactor (kp / k)))

/-- The equilibrium displacement field of the bonded part. -/
noncomputable def pinnedSolution (k kp F : ℝ) (n : ℕ) : ℝ :=
  tipDisplacement k kp F * decayFactor (kp / k) ^ n

theorem tipDisplacement_mul {k kp : ℝ} (hk : 0 < k) (hkp : 0 < kp) (F : ℝ) :
    tipDisplacement k kp F * (k * (1 - decayFactor (kp / k))) = F * decayFactor (kp / k) := by
  have h1 : 0 < 1 - decayFactor (kp / k) := by
    have := decayFactor_lt_one (div_pos hkp hk); linarith
  unfold tipDisplacement
  field_ring

theorem pinnedSolution_isEquilibrium {k kp : ℝ} (hk : 0 < k) (hkp : 0 < kp) (F : ℝ) :
    IsPinnedEquilibrium k kp F (pinnedSolution k kp F) := by
  have hkey := decayFactor_key hk hkp
  have hA := tipDisplacement_mul hk hkp F
  have hpos := decayFactor_pos (div_pos hkp hk)
  unfold pinnedSolution
  generalize tipDisplacement k kp F = A at hA ⊢
  generalize decayFactor (kp / k) = lam at hkey hA hpos ⊢
  constructor
  · have h : lam * (F + k * (A * lam ^ 1 - A * lam ^ 0) - kp * (A * lam ^ 0)) = 0 := by
      linear_combination (-1 : ℝ) * hA + A * hkey
    exact (mul_eq_zero.mp h).resolve_left hpos.ne'
  · intro n
    linear_combination (A * lam ^ n) * hkey

/-- **Uniqueness.**  The geometric profile is the only bounded equilibrium of the bonded
part. -/
theorem pinned_unique {k kp F : ℝ} (hk : 0 < k) (hkp : 0 < kp) {u : ℕ → ℝ}
    (he : IsPinnedEquilibrium k kp F u) (hb : ∃ C, ∀ n, |u n| ≤ C) :
    ∀ n, u n = pinnedSolution k kp F n := by
  have hkey := decayFactor_key hk hkp
  have hA := tipDisplacement_mul hk hkp F
  have hpos := decayFactor_pos (div_pos hkp hk)
  have hlt := decayFactor_lt_one (div_pos hkp hk)
  unfold pinnedSolution
  generalize tipDisplacement k kp F = A at hA ⊢
  generalize decayFactor (kp / k) = lam at hkey hA hpos hlt ⊢
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  -- `w n = u (n+1) - λ u n` satisfies `λ w (n+1) = w n`
  have hw : ∀ n, lam * (u (n + 2) - lam * u (n + 1)) = u (n + 1) - lam * u n := by
    intro n
    have h := he.2 n
    have h' : k * (lam * (u (n + 2) - lam * u (n + 1)) - (u (n + 1) - lam * u n)) = 0 := by
      linear_combination lam * h - u (n + 1) * hkey
    have := (mul_eq_zero.mp h').resolve_left hk.ne'
    linarith
  have hwn : ∀ n, (u (n + 1) - lam * u n) * lam ^ n = u 1 - lam * u 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, pow_succ]
      have := hw n
      linear_combination (lam ^ n) * this
  have hwb : ∀ n, |u (n + 1) - lam * u n| ≤ 2 * C := by
    intro n
    have h1 := hC (n + 1)
    have h2 := hC n
    have h3 : |lam * u n| ≤ C := by
      rw [abs_mul, abs_of_pos hpos]
      nlinarith [abs_nonneg (u n)]
    calc |u (n + 1) - lam * u n| ≤ |u (n + 1)| + |lam * u n| := abs_sub _ _
      _ ≤ 2 * C := by linarith
  have hw0 : u 1 - lam * u 0 = 0 := by
    by_contra hne
    have hpos0 : 0 < |u 1 - lam * u 0| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (div_pos hpos0 (by linarith : (0 : ℝ) < 2 * C + 1)) hlt
    have h1 : |u 1 - lam * u 0| = |u (n + 1) - lam * u n| * lam ^ n := by
      rw [← hwn n, abs_mul, abs_of_pos (pow_pos hpos n)]
    have h2 : |u (n + 1) - lam * u n| * lam ^ n ≤ 2 * C * lam ^ n :=
      mul_le_mul_of_nonneg_right (hwb n) (pow_pos hpos n).le
    have h3 : lam ^ n * (2 * C + 1) < |u 1 - lam * u 0| := by
      rwa [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * C + 1)] at hn
    nlinarith [pow_pos hpos n]
  have hstep : ∀ n, u (n + 1) = lam * u n := by
    intro n
    have h := hwn n
    rw [hw0] at h
    have := (mul_eq_zero.mp h).resolve_right (pow_pos hpos n).ne'
    linarith
  have hgeo : ∀ n, u n = u 0 * lam ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hstep n, ih, pow_succ]; ring
  have h1 : 0 < 1 - lam := by linarith
  have hu0 : u 0 = A := by
    have hb0 := he.1
    rw [hstep 0] at hb0
    have h2 : lam * (u 0 - A) * (k * (1 - lam)) = 0 := by
      linear_combination (-lam) * hA - lam ^ 2 * hb0 + lam * u 0 * hkey
    have h3 : lam * (u 0 - A) = 0 :=
      (mul_eq_zero.mp h2).resolve_right (mul_pos hk h1).ne'
    have := (mul_eq_zero.mp h3).resolve_left hpos.ne'
    linarith
  intro n
  rw [hgeo n, hu0]

theorem tipDisplacement_nonneg {k kp F : ℝ} (hk : 0 < k) (hkp : 0 < kp) (hF : 0 ≤ F) :
    0 ≤ tipDisplacement k kp F := by
  have hpos := decayFactor_pos (div_pos hkp hk)
  have hlt := decayFactor_lt_one (div_pos hkp hk)
  unfold tipDisplacement
  exact div_nonneg (mul_nonneg hF hpos.le) (mul_pos hk (by linarith)).le

/-- The tip atom carries the largest displacement: its pinning spring snaps first. -/
theorem pinnedSolution_le_tip {k kp F : ℝ} (hk : 0 < k) (hkp : 0 < kp) (hF : 0 ≤ F) (n : ℕ) :
    pinnedSolution k kp F n ≤ tipDisplacement k kp F := by
  have hpos := decayFactor_pos (div_pos hkp hk)
  have hlt := decayFactor_lt_one (div_pos hkp hk)
  unfold pinnedSolution
  have h : decayFactor (kp / k) ^ n ≤ 1 := pow_le_one₀ hpos.le hlt.le
  have hA := tipDisplacement_nonneg hk hkp hF
  nlinarith

/-- **Lattice initiation criterion.**  The tip spring is within its snapping stretch `r`
iff `F²/(2k) ≤ γ/λ`, with `γ = k_p r²/2` the energy of one substrate bond. -/
theorem tip_intact_iff {k kp F r : ℝ} (hk : 0 < k) (hkp : 0 < kp) (hF : 0 ≤ F) (hr : 0 < r) :
    tipDisplacement k kp F ≤ r
      ↔ F ^ 2 / (2 * k) ≤ kp / 2 * r ^ 2 / decayFactor (kp / k) := by
  have hkey := decayFactor_key hk hkp
  have hA := tipDisplacement_mul hk hkp F
  have hA0 := tipDisplacement_nonneg hk hkp hF
  have hpos := decayFactor_pos (div_pos hkp hk)
  generalize tipDisplacement k kp F = A at hA hA0 ⊢
  generalize decayFactor (kp / k) = lam at hkey hA hpos ⊢
  have h2 : A ^ 2 * (k * kp) * lam = F ^ 2 * lam * lam := by
    linear_combination (A * k * (1 - lam) + F * lam) * hA - (A ^ 2 * k) * hkey
  have h3 : A ^ 2 * (k * kp) = F ^ 2 * lam := mul_right_cancel₀ hpos.ne' h2
  rw [← sq_le_sq₀ hA0 hr.le, div_le_div_iff₀ (by positivity) hpos]
  have hkk : 0 < k * kp := mul_pos hk hkp
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h hkk.le
    nlinarith
  · intro h
    by_contra hcon
    have hlt : r ^ 2 < A ^ 2 := not_le.mp hcon
    have := mul_lt_mul_of_pos_right hlt hkk
    nlinarith

/-- **All substrate bonds are intact iff `F²/(2k) ≤ γ/λ`.** -/
theorem intact_iff {k kp F r : ℝ} (hk : 0 < k) (hkp : 0 < kp) (hF : 0 ≤ F) (hr : 0 < r) :
    (∀ n, pinnedSolution k kp F n ≤ r)
      ↔ F ^ 2 / (2 * k) ≤ kp / 2 * r ^ 2 / decayFactor (kp / k) := by
  rw [← tip_intact_iff hk hkp hF hr]
  constructor
  · intro h
    have := h 0
    simpa [pinnedSolution] using this
  · intro h n
    exact (pinnedSolution_le_tip hk hkp hF n).trans h

/-- **Lattice trapping.**  The lattice initiation load is at least the Griffith load:
`γ ≤ γ/λ`. -/
theorem griffith_le_lattice {k kp r : ℝ} (hk : 0 < k) (hkp : 0 < kp) :
    kp / 2 * r ^ 2 ≤ kp / 2 * r ^ 2 / decayFactor (kp / k) := by
  have hpos := decayFactor_pos (div_pos hkp hk)
  have hlt := decayFactor_lt_one (div_pos hkp hk)
  rw [le_div_iff₀ hpos]
  have : 0 ≤ kp / 2 * r ^ 2 := by positivity
  nlinarith

end LatticeFracture

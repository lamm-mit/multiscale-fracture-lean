/-
The wake lemma.  Behind the tip the profile solves `U'' = q Δ₂U` with `q < 1`.  A solution
that grows more slowly than `(1/q)^(-η)` has `|U''|` decaying geometrically, so the strain
`U(η+1) - U(η)` stays within a small explicit distance of its value at a reference point.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring

namespace LatticeFracture.Period

open Set

/-- Second difference bounded by a bound for the second derivative (one-sided). -/
theorem second_diff_le {f f1 f2 : ℝ → ℝ} {η G : ℝ}
    (h1 : ∀ x ∈ Icc (η - 1) (η + 1), HasDerivAt f (f1 x) x)
    (h2 : ∀ x ∈ Icc (η - 1) (η + 1), HasDerivAt f1 (f2 x) x)
    (hG : ∀ x ∈ Icc (η - 1) (η + 1), f2 x ≤ G) : f (η + 1) - 2 * f η + f (η - 1) ≤ G := by
  have mp : ∀ s ∈ Icc (0 : ℝ) 1, η + s ∈ Icc (η - 1) (η + 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have mm : ∀ s ∈ Icc (0 : ℝ) 1, η - s ∈ Icc (η - 1) (η + 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  set χ : ℝ → ℝ := fun s => 2 * G * s - (f1 (η + s) - f1 (η - s)) with hχ
  have dχ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt χ (2 * G - (f2 (η + s) + f2 (η - s))) s := by
    intro s hs
    have a := (h2 _ (mp s hs)).comp_const_add η s
    have b := (h2 _ (mm s hs)).comp_const_sub η s
    have c := ((hasDerivAt_id s).const_mul (2 * G)).sub (a.sub b)
    have c' : HasDerivAt χ (2 * G * 1 - (f2 (η + s) - -f2 (η - s))) s := c
    convert c' using 1
    ring
  have χmono : MonotoneOn χ (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs => (dχ s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dχ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(dχ s (interior_subset hs)).deriv]
        linarith [hG _ (mp s (interior_subset hs)), hG _ (mm s (interior_subset hs))])
  have χ0 : χ 0 = 0 := by simp [hχ]
  set ψ : ℝ → ℝ := fun s => G * s ^ 2 - (f (η + s) + f (η - s) - 2 * f η) with hψ
  have dψ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (χ s) s := by
    intro s hs
    have a := (h1 _ (mp s hs)).comp_const_add η s
    have b := (h1 _ (mm s hs)).comp_const_sub η s
    have c := (((hasDerivAt_id s).pow 2).const_mul G).sub ((a.add b).sub_const (2 * f η))
    have c' : HasDerivAt ψ (G * (((2 : ℕ) : ℝ) * id s ^ (2 - 1) * 1)
        - (f1 (η + s) + -f1 (η - s))) s := c
    convert c' using 1
    simp [hχ]
    ring
  have ψmono : MonotoneOn ψ (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs => (dψ s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dψ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(dψ s (interior_subset hs)).deriv, ← χ0]
        exact χmono ⟨le_rfl, zero_le_one⟩ (interior_subset hs) (interior_subset hs).1)
  have := ψmono (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [hψ] at this
  norm_num at this
  linarith

theorem abs_second_diff_le {f f1 f2 : ℝ → ℝ} {η G : ℝ}
    (h1 : ∀ x ∈ Icc (η - 1) (η + 1), HasDerivAt f (f1 x) x)
    (h2 : ∀ x ∈ Icc (η - 1) (η + 1), HasDerivAt f1 (f2 x) x)
    (hG : ∀ x ∈ Icc (η - 1) (η + 1), |f2 x| ≤ G) : |f (η + 1) - 2 * f η + f (η - 1)| ≤ G := by
  rw [abs_le]
  constructor
  · have := second_diff_le (f := fun x => -f x) (f1 := fun x => -f1 x) (f2 := fun x => -f2 x)
      (η := η) (G := G) (fun x hx => (h1 x hx).neg) (fun x hx => (h2 x hx).neg)
      (fun x hx => by linarith [(abs_le.mp (hG x hx)).1])
    linarith
  · exact second_diff_le h1 h2 (fun x hx => (abs_le.mp (hG x hx)).2)

/-- A two-sided recurrence with a growth bound forces geometric decay. -/
theorem geom_of_two_sided {N : ℕ → ℝ} {q C ρ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hρ : 0 < ρ)
    (hqρ : q * ρ < 1) (hN0 : ∀ k, 0 ≤ N k) (hrec : ∀ k, N (k + 1) ≤ q * max (N k) (N (k + 2)))
    (hgr : ∀ k, N k ≤ C * ρ ^ k) : ∀ k, N (k + 1) ≤ q * N k := by
  intro k
  by_contra hcon
  rw [not_le] at hcon
  have key : ∀ j, q * N (k + j) < N (k + 1 + j) ∧ N (k + 1 + j) ≤ q * N (k + 2 + j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨hcon, ?_⟩
      have := hrec k
      rcases max_cases (N k) (N (k + 2)) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e] at this; exact absurd this (not_le.mpr hcon)
      · rw [e] at this; exact this
    | succ j ih =>
      obtain ⟨i1, i2⟩ := ih
      have pos : 0 < N (k + 1 + j) := lt_of_le_of_lt (mul_nonneg hq0.le (hN0 _)) i1
      have g : q * N (k + 1 + j) < N (k + 2 + j) := by
        have h1 : q * N (k + 1 + j) < N (k + 1 + j) := by nlinarith
        have h2 : q * N (k + 2 + j) ≤ N (k + 2 + j) := by nlinarith [hN0 (k + 2 + j)]
        linarith
      have e1 : k + (j + 1) = k + 1 + j := by ring
      have e2 : k + 1 + (j + 1) = k + 2 + j := by ring
      have e3 : k + 2 + (j + 1) = k + 1 + j + 2 := by ring
      rw [e1, e2, e3]
      refine ⟨g, ?_⟩
      have := hrec (k + 1 + j)
      have e4 : k + 1 + j + 1 = k + 2 + j := by ring
      rw [e4] at this
      rcases max_cases (N (k + 1 + j)) (N (k + 1 + j + 2)) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e] at this; exact absurd this (not_le.mpr g)
      · rw [e] at this; exact this
  have chain : ∀ j, N (k + 1) ≤ q ^ j * N (k + 1 + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (key j).2
      have e : k + 1 + (j + 1) = k + 2 + j := by ring
      rw [e, pow_succ]
      calc N (k + 1) ≤ q ^ j * N (k + 1 + j) := ih
        _ ≤ q ^ j * (q * N (k + 2 + j)) := mul_le_mul_of_nonneg_left this (pow_nonneg hq0.le _)
        _ = q ^ j * q * N (k + 2 + j) := by ring
  have pos : 0 < N (k + 1) := lt_of_le_of_lt (mul_nonneg hq0.le (hN0 _)) hcon
  have hC : 0 ≤ C := by have := hgr 0; simp at this; exact le_trans (hN0 0) this
  set D := C * ρ ^ (k + 1) + 1 with hD
  have hDpos : 0 < D := by positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos pos hDpos) hqρ
  have b1 : N (k + 1) ≤ q ^ j * (C * ρ ^ (k + 1 + j)) :=
    le_trans (chain j) (mul_le_mul_of_nonneg_left (hgr _) (pow_nonneg hq0.le _))
  have b2 : q ^ j * (C * ρ ^ (k + 1 + j)) = (q * ρ) ^ j * (C * ρ ^ (k + 1)) := by
    rw [mul_pow, pow_add]; ring
  have b3 : (q * ρ) ^ j * (C * ρ ^ (k + 1)) ≤ (q * ρ) ^ j * D :=
    mul_le_mul_of_nonneg_left (by rw [hD]; linarith) (pow_nonneg (mul_nonneg hq0.le hρ.le) _)
  have b4 : (q * ρ) ^ j * D < N (k + 1) := by
    rw [lt_div_iff₀ hDpos] at hj; exact hj
  linarith

theorem sum_pow_pred_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, q ^ (j - 1) ≤ 1 + 1 / (1 - q) := by
  have hg : ∀ n : ℕ, ∑ j ∈ Finset.range n, q ^ j ≤ 1 / (1 - q) := by
    intro n
    have h := mul_neg_geom_sum q n
    have h1 : 0 < 1 - q := by linarith
    rw [le_div_iff₀ h1, mul_comm, h]
    linarith [pow_nonneg hq0.le n]
  cases k with
  | zero => simp; have : 0 < 1 - q := by linarith
            positivity
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.zero_sub, pow_zero]
    linarith [hg k]

/-- **Wake lemma.** -/
theorem wake_strain {U U1 U2 : ℝ → ℝ} {a q M C ρ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hρ : 0 < ρ)
    (hqρ : q * ρ < 1) (hd : ∀ η, HasDerivAt U (U1 η) η)
    (hd2 : ∀ η ≤ a + 1, HasDerivAt U1 (U2 η) η)
    (heq : ∀ η ≤ a, U2 η = q * (U (η + 1) - 2 * U η + U (η - 1)))
    (hM : ∀ η, a - 1 ≤ η → η ≤ a + 1 → |U2 η| ≤ M)
    (hgr : ∀ k : ℕ, ∀ η, a - k - 1 ≤ η → η ≤ a - k → |U2 η| ≤ C * ρ ^ k) :
    ∀ η ≤ a, |(U (η + 1) - U η) - (U (a + 1) - U a)| ≤ M * (1 + 1 / (1 - q)) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM a (by linarith) (by linarith))
  set N : ℕ → ℝ := fun k => sSup ((fun η => |U2 η|) '' Icc (a - k - 1) (a - k)) with hN
  have le_N : ∀ (k : ℕ) (η : ℝ), a - k - 1 ≤ η → η ≤ a - k → |U2 η| ≤ N k := by
    intro k η h1 h2
    refine le_csSup ⟨C * ρ ^ k, ?_⟩ (mem_image_of_mem _ ⟨h1, h2⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact hgr k x hx.1 hx.2
  have N_le : ∀ (k : ℕ) (b : ℝ), (∀ η, a - k - 1 ≤ η → η ≤ a - k → |U2 η| ≤ b) → N k ≤ b := by
    intro k b h
    refine csSup_le ⟨_, mem_image_of_mem _ ⟨by linarith, le_rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx.1 hx.2
  have N0 : ∀ k, 0 ≤ N k := fun k =>
    le_trans (abs_nonneg _) (le_N k (a - k) (by linarith) le_rfl)
  have hrec : ∀ k, N (k + 1) ≤ q * max (N k) (N (k + 2)) := by
    intro k
    set m := max (N k) (N (k + 2)) with hm
    have hm0 : 0 ≤ m := le_trans (N0 k) (le_max_left _ _)
    have h1 : N (k + 1) ≤ q * max m (N (k + 1)) := by
      apply N_le
      intro η e1 e2
      push_cast at e1 e2
      rw [heq η (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]), abs_mul, abs_of_pos hq0]
      apply mul_le_mul_of_nonneg_left _ hq0.le
      apply abs_second_diff_le (fun x _ => hd x)
        (fun x hx => hd2 x (by linarith [hx.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
      intro x hx
      by_cases c1 : x ≤ a - k - 2
      · refine le_trans (le_N (k + 2) x ?_ ?_) (le_trans (le_max_right _ _) (le_max_left _ _))
        · push_cast; linarith [hx.1]
        · push_cast; linarith
      · by_cases c2 : x ≤ a - k - 1
        · refine le_trans (le_N (k + 1) x ?_ ?_) (le_max_right _ _)
          · push_cast; linarith
          · push_cast; linarith
        · refine le_trans (le_N k x ?_ ?_) (le_trans (le_max_left _ _) (le_max_left _ _))
          · linarith
          · linarith [hx.2]
    rcases max_cases m (N (k + 1)) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at h1; exact h1
    · rw [e] at h1
      have : N (k + 1) ≤ 0 := by nlinarith [N0 (k + 1)]
      exact le_trans this (mul_nonneg hq0.le hm0)
  have hgrN : ∀ k, N k ≤ C * ρ ^ k := fun k => N_le k _ (hgr k)
  have hgeo := geom_of_two_sided hq0 hq1 hρ hqρ N0 hrec hgrN
  have N0M : N 0 ≤ M := N_le 0 M (fun η e1 e2 => by
    simp only [Nat.cast_zero, sub_zero] at e1 e2
    exact hM η e1 (by linarith))
  have Nk : ∀ k, N k ≤ M * q ^ k := by
    intro k
    induction k with
    | zero => simpa using N0M
    | succ k ih =>
      calc N (k + 1) ≤ q * N k := hgeo k
        _ ≤ q * (M * q ^ k) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = M * q ^ (k + 1) := by ring
  -- bound for the second derivative on `[s, s + 1]`, `s` in the `k`-th interval
  have hU2 : ∀ (k : ℕ) (x : ℝ), a - k - 1 ≤ x → x ≤ a - k + 1 → |U2 x| ≤ M * q ^ (k - 1) := by
    intro k x e1 e2
    cases k with
    | zero =>
      simp only [Nat.cast_zero, sub_zero] at e1 e2
      simpa using hM x e1 e2
    | succ k =>
      push_cast at e1 e2
      simp only [Nat.add_sub_cancel]
      by_cases c : x ≤ a - k - 1
      · refine le_trans (le_N (k + 1) x (by push_cast; linarith) (by push_cast; linarith)) ?_
        refine le_trans (Nk (k + 1)) ?_
        rw [pow_succ]
        nlinarith [pow_nonneg hq0.le k, mul_nonneg hM0 (pow_nonneg hq0.le k)]
      · exact le_trans (le_N k x (by linarith) (by linarith)) (Nk k)
  set Ef : ℝ → ℝ := fun η => U (η + 1) - U η with hE
  have dE : ∀ η, HasDerivAt Ef (U1 (η + 1) - U1 η) η := fun η =>
    ((hd (η + 1)).comp_add_const η 1).sub (hd η)
  have hE1 : ∀ (k : ℕ) (s : ℝ), a - k - 1 ≤ s → s ≤ a - k →
      |U1 (s + 1) - U1 s| ≤ M * q ^ (k - 1) := by
    intro k s e1 e2
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := U1) (f' := U2)
      (s := Icc s (s + 1)) (C := M * q ^ (k - 1))
      (fun x hx => (hd2 x (by linarith [hx.2])).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hU2 k x (by linarith [hx.1]) (by linarith [hx.2]))
      (convex_Icc _ _) (⟨le_rfl, by linarith⟩ : s ∈ Icc s (s + 1)) ⟨by linarith, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    have e : |s + 1 - s| = 1 := by norm_num
    rw [e, mul_one] at this
    exact this
  have step : ∀ (k : ℕ) (η : ℝ), a - k - 1 ≤ η → η ≤ a - k →
      |Ef η - Ef (a - k)| ≤ M * q ^ (k - 1) := by
    intro k η e1 e2
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Ef)
      (f' := fun s => U1 (s + 1) - U1 s) (s := Icc (a - k - 1) (a - k)) (C := M * q ^ (k - 1))
      (fun x _ => (dE x).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hE1 k x hx.1 hx.2)
      (convex_Icc _ _) (⟨by linarith, le_rfl⟩ : a - k ∈ Icc (a - k - 1) (a - (k : ℝ)))
      (⟨e1, e2⟩ : η ∈ Icc (a - k - 1) (a - (k : ℝ)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    refine le_trans this ?_
    have h1 : |η - (a - k)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : 0 ≤ M * q ^ (k - 1) := mul_nonneg hM0 (pow_nonneg hq0.le _)
    nlinarith
  have nodes : ∀ k : ℕ, |Ef (a - k) - Ef a| ≤ M * ∑ j ∈ Finset.range k, q ^ (j - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have s := step k (a - (k + 1 : ℕ)) (by push_cast; linarith) (by push_cast; linarith)
      rw [Finset.sum_range_succ, mul_add]
      have t : Ef (a - (k + 1 : ℕ)) - Ef a
          = (Ef (a - (k + 1 : ℕ)) - Ef (a - k)) + (Ef (a - k) - Ef a) := by ring
      rw [t]
      refine le_trans (abs_add_le _ _) ?_
      linarith
  intro η hη
  set k := ⌊a - η⌋₊ with hk
  have k1 : (k : ℝ) ≤ a - η := Nat.floor_le (by linarith)
  have k2 : a - η < k + 1 := Nat.lt_floor_add_one _
  have s := step k η (by linarith) (by linarith)
  have n := nodes k
  have t : Ef η - Ef a = (Ef η - Ef (a - k)) + (Ef (a - k) - Ef a) := by ring
  show |Ef η - Ef a| ≤ _
  rw [t]
  refine le_trans (abs_add_le _ _) ?_
  have tot : M * q ^ (k - 1) + M * ∑ j ∈ Finset.range k, q ^ (j - 1)
      = M * ∑ j ∈ Finset.range (k + 1), q ^ (j - 1) := by
    rw [Finset.sum_range_succ]; ring
  have := mul_le_mul_of_nonneg_left (sum_pow_pred_le hq0 hq1 (k + 1)) hM0
  linarith

end LatticeFracture.Period

/-
The sign conditions for all bonds and all times, for a general period `T` and switching bond
`-1`, from a certified window of states (`Window T τ`): the window near the tip, the switching
bond by monotonicity, the bonds far ahead by the weight, the bonds far behind by the wake lemma.
-/
import LatticeFracture.Range.Assemble
import LatticeFracture.Period.SignsProof

namespace LatticeFracture.Range

open LatticeFracture.Cert
open LatticeFracture.Period (E eZ dZ ddZ zpow_step zpow_back Fb Fb_soft ceil_int tOf tOf_nonneg
  wake_strain)

/-- What the checks of the sign certificate say about a state. -/
structure Win (z : E) : Prop where
  stiff : ∀ m : ℤ, 0 ≤ m → m ≤ 11 → eZ z m ≤ 1
  rate : 0 ≤ dZ z (-1)
  soft2 : 101 / 100 ≤ eZ z (-2)
  soft : 103 / 100 ≤ eZ z (-3)
  dd4 : |ddZ z (-4)| ≤ 1 / 50
  dd3 : |ddZ z (-3)| ≤ 1 / 50
  bound : ‖z‖ ≤ 250

/-- The checks hold along the whole periodic orbit. -/
structure Window (T τ : ℝ) : Prop where
  A : ∀ t, 0 ≤ t → t ≤ τ → Win (XA T τ t)
  B : ∀ t, τ ≤ t → t ≤ T → Win (XB T τ t)

variable {T τ : ℝ}

/-! ### Elementary consequences of the norm bound -/

theorem Win.wle {z : E} (h : Win z) (n : ℤ) (p : ℤ) :
    |(3 / 5 : ℝ) ^ n * z p| ≤ (3 / 5 : ℝ) ^ n * 250 := by
  have hp : (0 : ℝ) < (3 / 5 : ℝ) ^ n := zpow_pos (by norm_num) n
  rw [abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (le_trans (E.abs_apply_le_norm z p) h.bound) hp.le

/-- Far ahead of the tip the strains are small. -/
theorem Win.far {z : E} (h : Win z) (m : ℤ) (hm : 12 ≤ m) : eZ z m ≤ 1 := by
  have a := abs_le.mp (h.wle (m + 1) (idxOf (m + 1) 0))
  have b := abs_le.mp (h.wle m (idxOf m 0))
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 12 + k := ⟨(m - 12).toNat, by omega⟩
  have hk : (3 / 5 : ℝ) ^ ((12 : ℤ) + (k : ℤ)) ≤ (3 / 5 : ℝ) ^ (12 : ℕ) := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    have : (3 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e : (3 / 5 : ℝ) ^ (12 : ℤ) = (3 / 5 : ℝ) ^ (12 : ℕ) := by norm_cast
    rw [e]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 5) 12]
  have h12 : (3 / 5 : ℝ) ^ (12 : ℕ) * 400 ≤ 1 := by norm_num
  rw [zpow_step] at a
  unfold eZ
  rw [zpow_step]
  linarith [a.1, a.2, b.1, b.2]

theorem Win.dd_le {z : E} (h : Win z) (n : ℤ) : |ddZ z n| ≤ 3200 / 3 * (3 / 5 : ℝ) ^ n := by
  have a := abs_le.mp (h.wle (n + 1) (idxOf (n + 1) 0))
  have b := abs_le.mp (h.wle n (idxOf n 0))
  have c := abs_le.mp (h.wle (n - 1) (idxOf (n - 1) 0))
  unfold ddZ
  rw [zpow_step, zpow_back] at *
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-! ### The switching bond -/

theorem bond_switch (T τ : ℝ) : uA T τ 0 0 τ - uA T τ (-1) 0 τ = strain T τ := by
  unfold uA strain ℓs
  rw [XA_switch]
  have e1 : idxOf 0 0 = 1 := by decide
  have e2 : idxOf (-1) 0 = -2 := by decide
  rw [e1, e2]
  norm_num

theorem rateA (T τ s : ℝ) : dZ (XA T τ s) (-1) = uA T τ 0 1 s - uA T τ (-1) 1 s := rfl
theorem rateB (T τ s : ℝ) : dZ (XB T τ s) (-1) = uB T τ 0 1 s - uB T τ (-1) 1 s := rfl

theorem bondA_le (hQ : Contr T τ) (b1 : 0 < τ) (b2 : τ < T) (Wd : Window T τ) (hs : strain T τ = 1) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ τ) : uA T τ 0 0 t - uA T τ (-1) 0 t ≤ 1 := by
  have WA := Wd.A
  set f : ℝ → ℝ := fun s => uA T τ 0 0 s - uA T τ (-1) 0 s with hf
  have hd : ∀ s, HasDerivAt f (uA T τ 0 1 s - uA T τ (-1) 1 s) s := fun s =>
    (hasDerivAt_uA0 T τ 0 s).sub (hasDerivAt_uA0 T τ (-1) s)
  have mono : MonotoneOn f (Set.Icc 0 τ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs'
      rw [interior_Icc] at hs'
      rw [(hd s).deriv, ← rateA]
      exact (WA s hs'.1.le hs'.2.le).rate
  have := mono ⟨ht0, ht⟩ ⟨le_trans ht0 ht, le_rfl⟩ ht
  have e : f τ = 1 := by rw [← hs, ← bond_switch T τ]
  rw [e] at this
  exact this

theorem bondB_ge (hQ : Contr T τ) (b1 : 0 < τ) (b2 : τ < T) (Wd : Window T τ) (hs : strain T τ = 1) (t : ℝ) (ht0 : τ ≤ t)
    (ht : t ≤ T) : 1 ≤ uB T τ 0 0 t - uB T τ (-1) 0 t := by
  have WB := Wd.B
  set f : ℝ → ℝ := fun s => uB T τ 0 0 s - uB T τ (-1) 0 s with hf
  have hd : ∀ s, HasDerivAt f (uB T τ 0 1 s - uB T τ (-1) 1 s) s := fun s =>
    (hasDerivAt_uB0 T τ 0 s).sub (hasDerivAt_uB0 T τ (-1) s)
  have mono : MonotoneOn f (Set.Icc τ (T)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc τ (T))
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs'
      rw [interior_Icc] at hs'
      rw [(hd s).deriv, ← rateB]
      exact (WB s hs'.1.le hs'.2.le).rate
  have := mono ⟨le_rfl, le_trans ht0 ht⟩ ⟨ht0, ht⟩ ht0
  have e : f τ = 1 := by
    rw [← hs, ← bond_switch T τ]
    show uB T τ 0 0 τ - uB T τ (-1) 0 τ = _
    rw [← uA_switch, ← uA_switch]
  rw [e] at this
  exact this

/-! ### The profile in terms of window states -/

theorem accA_soft (hQ : Contr T τ) (n : ℤ) (hn : n ≤ -3) (t : ℝ) :
    aA T τ n t = 1 / 4 * ddZ (XA T τ t) n := by
  rw [aA_eq hQ, Fb_soft (by omega), Fb_soft (by omega), if_neg (by omega)]
  show _ = 1 / 4 * (uA T τ (n + 1) 0 t - 2 * uA T τ n 0 t + uA T τ (n - 1) 0 t)
  ring

theorem accB_soft (hQ : Contr T τ) (n : ℤ) (hn : n ≤ -3) (t : ℝ) :
    aB T τ n t = 1 / 4 * ddZ (XB T τ t) n := by
  rw [aB_eq hQ, Fb_soft (by omega), Fb_soft (by omega), if_neg (by omega)]
  show _ = 1 / 4 * (uB T τ (n + 1) 0 t - 2 * uB T τ n 0 t + uB T τ (n - 1) 0 t)
  ring

theorem wc_sq (T : ℝ) : -1 / (wc T) * (-1 / (wc T) * (1 / 4 : ℝ)) = T ^ 2 / 4 := by
  unfold wc; rw [one_div, div_inv_eq_mul]; ring

/-- At every point of the profile there is a state of the certified window carrying it. -/
theorem profile_win (hQ : Contr T τ) (b1 : 0 < τ) (b2 : τ < T) (Wd : Window T τ) (η : ℝ) :
    ∃ z : E, Win z ∧ Uf T τ η = (3 / 5 : ℝ) ^ ⌈η⌉ * z (idxOf ⌈η⌉ 0)
      ∧ Uf T τ (η + 1) = (3 / 5 : ℝ) ^ (⌈η⌉ + 1) * z (idxOf (⌈η⌉ + 1) 0)
      ∧ Uf T τ (η - 1) = (3 / 5 : ℝ) ^ (⌈η⌉ - 1) * z (idxOf (⌈η⌉ - 1) 0)
      ∧ (⌈η⌉ ≤ -3 → U2f T τ η = (T ^ 2 / 4) * ddZ z ⌈η⌉) := by
  have WA := Wd.A
  have WB := Wd.B
  have hT := b1.trans b2
  have t0 := tOf_nonneg (wc_pos hT) η
  have t1 := tOf_lt' hT η
  rcases profile_at T τ η with ⟨ht, e0, ep, em, e2⟩ | ⟨ht, e0, ep, em, e2⟩
  · refine ⟨XA T τ (tOf (wc T) η), WA _ t0 ht, e0, ep, em, fun hn => ?_⟩
    rw [e2, accA_soft hQ _ hn, ← wc_sq]; ring
  · refine ⟨XB T τ (tOf (wc T) η), WB _ ht.le t1.le, e0, ep, em, fun hn => ?_⟩
    rw [e2, accB_soft hQ _ hn, ← wc_sq]; ring

theorem tOf_int (T : ℝ) (m : ℤ) : tOf (wc T) (m : ℝ) = 0 := by
  unfold tOf; rw [ceil_int]; simp

/-- The second difference at the start of a period is the one of the next atom at the end. -/
theorem dd_period (hQ : Contr T τ) (n : ℤ) :
    ddZ (XA T τ 0) n = ddZ (XB T τ (T)) (n + 1) := by
  have a := uA_period hQ (n + 1) 0 (Or.inl rfl)
  have b := uA_period hQ n 0 (Or.inl rfl)
  have c := uA_period hQ (n - 1) 0 (Or.inl rfl)
  have e : n - 1 + 1 = n + 1 - 1 := by ring
  rw [e] at c
  show uA T τ (n + 1) 0 0 - 2 * uA T τ n 0 0 + uA T τ (n - 1) 0 0
    = uB T τ (n + 1 + 1) 0 (T) - 2 * uB T τ (n + 1) 0 (T) + uB T τ (n + 1 - 1) 0 (T)
  rw [a, b, c]

theorem e_period (hQ : Contr T τ) (n : ℤ) :
    eZ (XA T τ 0) n = eZ (XB T τ (T)) (n + 1) := by
  have a := uA_period hQ (n + 1) 0 (Or.inl rfl)
  have b := uA_period hQ n 0 (Or.inl rfl)
  show uA T τ (n + 1) 0 0 - uA T τ n 0 0 = uB T τ (n + 1 + 1) 0 (T) - uB T τ (n + 1) 0 (T)
  rw [a, b]

/-! ### The wake -/

theorem wake_ge (hQ : Contr T τ) (b1 : 0 < τ) (b2 : τ < T) (Wd : Window T τ)
    (hTu : T ≤ 27 / 25) (hs : strain T τ = 1) (η : ℝ) (hη : η ≤ -4) :
    1 ≤ Uf T τ (η + 1) - Uf T τ η := by
  have WA := Wd.A
  have WB := Wd.B
  have hT := b1.trans b2
  have hτT : τ ≤ T := b2.le
  have hq0 : (0 : ℝ) < T ^ 2 / 4 := by positivity
  have hq2 : T ^ 2 / 4 ≤ 729 / 2500 := by nlinarith
  have WT := WB (T) hτT le_rfl
  have hceil : ∀ x : ℝ, ∀ m : ℤ, x ≤ m → ⌈x⌉ ≤ m := fun x m h => Int.ceil_le.mpr h
  have key := wake_strain (U := Uf T τ) (U1 := U1f T τ) (U2 := U2f T τ) (a := -4) (q := (T ^ 2 / 4))
    (M := T ^ 2 / 4 * (1 / 50)) (C := (T ^ 2 / 4) * (3200 / 3 * (5 / 3) ^ 5)) (ρ := 5 / 3) hq0
    (by linarith) (by norm_num) (by linarith) (Uf_deriv hQ b1 b2)
    (fun x hx => U1f_deriv hQ b1 b2 hs x (by linarith)) ?_ ?_ ?_ η hη
  · -- the strain at `η = -4` is the strain of bond `-3` at the end of the period
    have hE : 103 / 100 ≤ Uf T τ (-4 + 1) - Uf T τ (-4) := by
      obtain ⟨z, -, e0, ep, -, -⟩ := profile_win hQ b1 b2 Wd (-4)
      have c4 : ⌈(-4 : ℝ)⌉ = -4 := by
        have := ceil_int (-4); push_cast at this; exact this
      have t4 : tOf (wc T) (-4 : ℝ) = 0 := by
        have := tOf_int T (-4); push_cast at this; exact this
      rcases profile_at T τ (-4) with ⟨ht, e0, ep, -, -⟩ | ⟨ht, -⟩
      · rw [e0, ep, c4, t4]
        have := e_period hQ (-4)
        have s := WT.soft
        have e3 : ((-4 : ℤ) + 1) = -3 := by norm_num
        rw [e3] at this
        show 103 / 100 ≤ eZ (XA T τ 0) (-4)
        rw [this]; exact s
      · rw [t4] at ht; linarith
    have hb : T ^ 2 / 4 * (1 / 50) * (1 + 1 / (1 - T ^ 2 / 4)) ≤ 3 / 100 := by
      have h1 : 1 / (1 - T ^ 2 / 4) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : (0 : ℝ) ≤ 1 / (1 - T ^ 2 / 4) := div_nonneg (by norm_num) (by linarith)
      nlinarith
    have k := abs_le.mp key
    linarith [k.1]
  · -- the wake equation
    intro x hx
    obtain ⟨z, -, e0, ep, em, e2⟩ := profile_win hQ b1 b2 Wd x
    have hn : ⌈x⌉ ≤ -4 := hceil x (-4) (by push_cast; linarith)
    rw [e2 (by omega), e0, ep, em]
    rfl
  · -- the bound near `η = -4`
    intro x hx1 hx2
    obtain ⟨z, W, -, -, -, e2⟩ := profile_win hQ b1 b2 Wd x
    have hn : ⌈x⌉ ≤ -3 := hceil x (-3) (by push_cast; linarith)
    have hn2 : -5 ≤ ⌈x⌉ := by
      have : ((-5 : ℤ) : ℝ) ≤ ((⌈x⌉ : ℤ) : ℝ) := by
        push_cast; linarith [Int.le_ceil x]
      exact_mod_cast this
    have cases : ⌈x⌉ = -5 ∨ ⌈x⌉ = -4 ∨ ⌈x⌉ = -3 := by omega
    rcases cases with c | c | c
    · -- then `x = -5`, the start of a period
      have hx5 : x = -5 := by
        have : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
        rw [c] at this; push_cast at this; linarith
      have t5 : tOf (wc T) x = 0 := by
        rw [hx5]; have := tOf_int T (-5); push_cast at this; exact this
      rcases profile_at T τ x with ⟨ht, -, -, -, e2'⟩ | ⟨ht, -⟩
      · rw [e2', c, t5, accA_soft hQ _ (by norm_num), dd_period hQ]
        have e4 : ((-5 : ℤ) + 1) = -4 := by norm_num
        rw [e4]
        have d := abs_le.mp WT.dd4
        have w : -1 / (wc T) * (-1 / (wc T) * (1 / 4 * ddZ (XB T τ (T)) (-4)))
            = (T ^ 2 / 4) * ddZ (XB T τ (T)) (-4) := by rw [← wc_sq]; ring
        rw [w, abs_mul, abs_of_pos hq0]
        exact mul_le_mul_of_nonneg_left WT.dd4 hq0.le
      · rw [t5] at ht; linarith
    · rw [e2 hn, c, abs_mul, abs_of_pos hq0]
      exact mul_le_mul_of_nonneg_left W.dd4 hq0.le
    · rw [e2 hn, c, abs_mul, abs_of_pos hq0]
      exact mul_le_mul_of_nonneg_left W.dd3 hq0.le
  · -- growth far behind
    intro k x hx1 hx2
    obtain ⟨z, W, -, -, -, e2⟩ := profile_win hQ b1 b2 Wd x
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hn : ⌈x⌉ ≤ -4 := hceil x (-4) (by push_cast; linarith)
    have hn2 : -5 - (k : ℤ) ≤ ⌈x⌉ := by
      have : ((-5 - (k : ℤ) : ℤ) : ℝ) ≤ ((⌈x⌉ : ℤ) : ℝ) := by
        push_cast; linarith [Int.le_ceil x]
      exact_mod_cast this
    rw [e2 (by omega)]
    have d := W.dd_le ⌈x⌉
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌈x⌉ = -(j : ℤ) := ⟨(-⌈x⌉).toNat, by omega⟩
    have hj5 : j ≤ 5 + k := by omega
    have hp : (3 / 5 : ℝ) ^ ⌈x⌉ ≤ (5 / 3 : ℝ) ^ 5 * (5 / 3 : ℝ) ^ k := by
      rw [hj, zpow_neg, zpow_natCast, ← inv_pow, ← pow_add]
      have : ((3 / 5 : ℝ))⁻¹ = 5 / 3 := by norm_num
      rw [this]
      exact pow_le_pow_right₀ (by norm_num) hj5
    rw [abs_mul, abs_of_pos hq0]
    calc (T ^ 2 / 4) * |ddZ z ⌈x⌉| ≤ (T ^ 2 / 4) * (3200 / 3 * (3 / 5 : ℝ) ^ ⌈x⌉) :=
          mul_le_mul_of_nonneg_left d hq0.le
      _ ≤ (T ^ 2 / 4) * (3200 / 3 * ((5 / 3 : ℝ) ^ 5 * (5 / 3 : ℝ) ^ k)) := by
          apply mul_le_mul_of_nonneg_left _ hq0.le
          exact mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = _ := by ring

/-! ### The sign conditions -/

theorem ceil_shift (hT : 0 < T) (m : ℤ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < T) :
    ⌈(m : ℝ) - wc T * t⌉ = m ∧ tOf (wc T) ((m : ℝ) - wc T * t) = t := by
  have hw : wc T * t < 1 := by
    unfold wc; rw [one_div, inv_mul_lt_iff₀ hT]; linarith
  have hw0 : 0 ≤ wc T * t := mul_nonneg (wc_pos hT).le h0
  have hc : ⌈(m : ℝ) - wc T * t⌉ = m := by
    rw [Int.ceil_eq_iff]; constructor <;> linarith
  refine ⟨hc, ?_⟩
  unfold tOf
  rw [hc]
  have := (wc_pos hT).ne'
  field_simp
  ring

/-- **The sign conditions** from a certified window. -/
theorem signs (hQ : Contr T τ) (b1 : 0 < τ) (b2 : τ < T) (Wd : Window T τ) (hTu : T ≤ 27 / 25)
    (hs : strain T τ = 1) : Signs T τ := by
  have WA := Wd.A
  have WB := Wd.B
  have hT := b1.trans b2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht0 ht m hm
    have W := WA t ht0 ht
    show eZ (XA T τ t) m ≤ 1
    rcases (by omega : m = -1 ∨ (0 ≤ m ∧ m ≤ 11) ∨ 12 ≤ m) with rfl | ⟨a, b⟩ | a
    · exact bondA_le hQ b1 b2 Wd hs t ht0 ht
    · exact W.stiff m a b
    · exact W.far m a
  · intro t ht0 ht m hm
    have W := WA t ht0 ht
    rcases (by omega : m = -2 ∨ m = -3 ∨ m ≤ -4) with rfl | rfl | a
    · have := W.soft2
      show 1 ≤ eZ (XA T τ t) (-2)
      linarith
    · have := W.soft
      show 1 ≤ eZ (XA T τ t) (-3)
      linarith
    · obtain ⟨c1, c2⟩ := ceil_shift hT m t ht0 (lt_of_le_of_lt ht b2)
      have hη : (m : ℝ) - wc T * t ≤ -4 := by
        have : (m : ℝ) ≤ -4 := by exact_mod_cast a
        have := mul_nonneg (wc_pos hT).le ht0
        linarith
      have w := wake_ge hQ b1 b2 Wd hTu hs _ hη
      rcases profile_at T τ ((m : ℝ) - wc T * t) with ⟨-, e0, ep, -, -⟩ | ⟨hlt, -⟩
      · rw [e0, ep, c1, c2] at w; exact w
      · rw [c2] at hlt; linarith
  · intro t ht0 ht m hm
    have W := WB t ht0.le ht.le
    show eZ (XB T τ t) m ≤ 1
    rcases (by omega : (0 ≤ m ∧ m ≤ 11) ∨ 12 ≤ m) with ⟨a, b⟩ | a
    · exact W.stiff m a b
    · exact W.far m a
  · intro t ht0 ht m hm
    have W := WB t ht0.le ht.le
    rcases (by omega : m = -1 ∨ m = -2 ∨ m = -3 ∨ m ≤ -4) with rfl | rfl | rfl | a
    · exact bondB_ge hQ b1 b2 Wd hs t ht0.le ht.le
    · have := W.soft2
      show 1 ≤ eZ (XB T τ t) (-2)
      linarith
    · have := W.soft
      show 1 ≤ eZ (XB T τ t) (-3)
      linarith
    · obtain ⟨c1, c2⟩ := ceil_shift hT m t (le_trans b1.le ht0.le) ht
      have hη : (m : ℝ) - wc T * t ≤ -4 := by
        have : (m : ℝ) ≤ -4 := by exact_mod_cast a
        have := mul_nonneg (wc_pos hT).le (le_trans b1.le ht0.le)
        linarith
      have w := wake_ge hQ b1 b2 Wd hTu hs _ hη
      rcases profile_at T τ ((m : ℝ) - wc T * t) with ⟨hle, -⟩ | ⟨-, e0, ep, -, -⟩
      · rw [c2] at hle; linarith
      · rw [e0, ep, c1, c2] at w; exact w

end LatticeFracture.Range

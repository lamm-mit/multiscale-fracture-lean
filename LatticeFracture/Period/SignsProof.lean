/-
The sign conditions for all bonds and all times: the certified window near the tip, the
switching bond by monotonicity, the bonds far ahead by the weight, the bonds far behind by
the wake lemma.
-/
import LatticeFracture.Period.SignWindow
import LatticeFracture.Period.Wake

namespace LatticeFracture.Period

open LatticeFracture.Cert

variable {τ : ℝ}

/-! ### Elementary consequences of the norm bound -/

theorem Win.wle {z : E} (h : Win z) (n : ℤ) (p : ℤ) :
    |(3 / 5 : ℝ) ^ n * z p| ≤ (3 / 5 : ℝ) ^ n * 250 := by
  have hp : (0 : ℝ) < (3 / 5 : ℝ) ^ n := zpow_pos (by norm_num) n
  rw [abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (le_trans (E.abs_apply_le_norm z p) h.bound) hp.le

theorem zpow_step (n : ℤ) : (3 / 5 : ℝ) ^ (n + 1) = 3 / 5 * (3 / 5 : ℝ) ^ n := by
  rw [zpow_add_one₀ (by norm_num)]; ring

theorem zpow_back (n : ℤ) : (3 / 5 : ℝ) ^ (n - 1) = 5 / 3 * (3 / 5 : ℝ) ^ n := by
  rw [zpow_sub_one₀ (by norm_num)]; norm_num; ring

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

theorem bond_switch (τ : ℝ) : uA τ (-1) 0 τ - uA τ (-2) 0 τ = strain τ := by
  unfold uA strain ℓs
  rw [XA_switch]
  have e1 : idxOf (-1) 0 = -2 := by decide
  have e2 : idxOf (-2) 0 = -4 := by decide
  rw [e1, e2]
  norm_num

theorem rateA (τ s : ℝ) : dZ (XA τ s) (-2) = uA τ (-1) 1 s - uA τ (-2) 1 s := rfl
theorem rateB (τ s : ℝ) : dZ (XB τ s) (-2) = uB τ (-1) 1 s - uB τ (-2) 1 s := rfl

theorem bondA_le (h1 : τm ≤ τ) (h2 : τ ≤ τp) (hs : strain τ = 1) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ τ) : uA τ (-1) 0 t - uA τ (-2) 0 t ≤ 1 := by
  obtain ⟨WA, -⟩ := window h1 h2
  set f : ℝ → ℝ := fun s => uA τ (-1) 0 s - uA τ (-2) 0 s with hf
  have hd : ∀ s, HasDerivAt f (uA τ (-1) 1 s - uA τ (-2) 1 s) s := fun s =>
    (hasDerivAt_uA0 τ (-1) s).sub (hasDerivAt_uA0 τ (-2) s)
  have mono : MonotoneOn f (Set.Icc 0 τ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs'
      rw [interior_Icc] at hs'
      rw [(hd s).deriv, ← rateA]
      exact (WA s hs'.1.le hs'.2.le).rate
  have := mono ⟨ht0, ht⟩ ⟨le_trans ht0 ht, le_rfl⟩ ht
  have e : f τ = 1 := by rw [← hs, ← bond_switch]
  rw [e] at this
  exact this

theorem bondB_ge (h1 : τm ≤ τ) (h2 : τ ≤ τp) (hs : strain τ = 1) (t : ℝ) (ht0 : τ ≤ t)
    (ht : t ≤ 20 / 19) : 1 ≤ uB τ (-1) 0 t - uB τ (-2) 0 t := by
  obtain ⟨-, WB⟩ := window h1 h2
  set f : ℝ → ℝ := fun s => uB τ (-1) 0 s - uB τ (-2) 0 s with hf
  have hd : ∀ s, HasDerivAt f (uB τ (-1) 1 s - uB τ (-2) 1 s) s := fun s =>
    (hasDerivAt_uB0 τ (-1) s).sub (hasDerivAt_uB0 τ (-2) s)
  have mono : MonotoneOn f (Set.Icc τ (20 / 19)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc τ (20 / 19))
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs'
      rw [interior_Icc] at hs'
      rw [(hd s).deriv, ← rateB]
      exact (WB s hs'.1.le hs'.2.le).rate
  have := mono ⟨le_rfl, le_trans ht0 ht⟩ ⟨ht0, ht⟩ ht0
  have e : f τ = 1 := by
    rw [← hs, ← bond_switch]
    show uB τ (-1) 0 τ - uB τ (-2) 0 τ = _
    rw [← uA_switch, ← uA_switch]
  rw [e] at this
  exact this

/-! ### The profile in terms of window states -/

theorem Fb_soft {ns m : ℤ} (h : m < ns) (e : ℝ) : Fb ns m e = e / 4 + 3 / 4 := by
  unfold Fb; rw [if_neg (by omega)]

theorem accA_soft (hQ : |τ - τ₀| ≤ 4 / 10 ^ 9) (n : ℤ) (hn : n ≤ -3) (t : ℝ) :
    aA τ n t = 1 / 4 * ddZ (XA τ t) n := by
  rw [aA_eq hQ, Fb_soft (by omega), Fb_soft (by omega), if_neg (by omega)]
  show _ = 1 / 4 * (uA τ (n + 1) 0 t - 2 * uA τ n 0 t + uA τ (n - 1) 0 t)
  ring

theorem accB_soft (hQ : |τ - τ₀| ≤ 4 / 10 ^ 9) (n : ℤ) (hn : n ≤ -3) (t : ℝ) :
    aB τ n t = 1 / 4 * ddZ (XB τ t) n := by
  rw [aB_eq hQ, Fb_soft (by omega), Fb_soft (by omega), if_neg (by omega)]
  show _ = 1 / 4 * (uB τ (n + 1) 0 t - 2 * uB τ n 0 t + uB τ (n - 1) 0 t)
  ring

theorem wc_sq : -1 / wc * (-1 / wc * (1 / 4 : ℝ)) = 100 / 361 := by unfold wc; norm_num

/-- At every point of the profile there is a state of the certified window carrying it. -/
theorem profile_win (h1 : τm ≤ τ) (h2 : τ ≤ τp) (η : ℝ) :
    ∃ z : E, Win z ∧ Uf τ η = (3 / 5 : ℝ) ^ ⌈η⌉ * z (idxOf ⌈η⌉ 0)
      ∧ Uf τ (η + 1) = (3 / 5 : ℝ) ^ (⌈η⌉ + 1) * z (idxOf (⌈η⌉ + 1) 0)
      ∧ Uf τ (η - 1) = (3 / 5 : ℝ) ^ (⌈η⌉ - 1) * z (idxOf (⌈η⌉ - 1) 0)
      ∧ (⌈η⌉ ≤ -3 → U2f τ η = 100 / 361 * ddZ z ⌈η⌉) := by
  have hQ := in_Q0 h1 h2
  obtain ⟨WA, WB⟩ := window h1 h2
  have t0 := tOf_nonneg wc_pos η
  have t1 := tOf_lt' η
  rcases profile_at τ η with ⟨ht, e0, ep, em, e2⟩ | ⟨ht, e0, ep, em, e2⟩
  · refine ⟨XA τ (tOf wc η), WA _ t0 ht, e0, ep, em, fun hn => ?_⟩
    rw [e2, accA_soft hQ _ hn, ← wc_sq]; ring
  · refine ⟨XB τ (tOf wc η), WB _ ht.le t1.le, e0, ep, em, fun hn => ?_⟩
    rw [e2, accB_soft hQ _ hn, ← wc_sq]; ring

theorem ceil_int (m : ℤ) : ⌈(m : ℝ)⌉ = m := Int.ceil_intCast m

theorem tOf_int (m : ℤ) : tOf wc (m : ℝ) = 0 := by
  unfold tOf; rw [ceil_int]; simp

/-- The second difference at the start of a period is the one of the next atom at the end. -/
theorem dd_period (hQ : |τ - τ₀| ≤ 4 / 10 ^ 9) (n : ℤ) :
    ddZ (XA τ 0) n = ddZ (XB τ (20 / 19)) (n + 1) := by
  have a := uA_period hQ (n + 1) 0 (Or.inl rfl)
  have b := uA_period hQ n 0 (Or.inl rfl)
  have c := uA_period hQ (n - 1) 0 (Or.inl rfl)
  have e : n - 1 + 1 = n + 1 - 1 := by ring
  rw [e] at c
  show uA τ (n + 1) 0 0 - 2 * uA τ n 0 0 + uA τ (n - 1) 0 0
    = uB τ (n + 1 + 1) 0 (20 / 19) - 2 * uB τ (n + 1) 0 (20 / 19) + uB τ (n + 1 - 1) 0 (20 / 19)
  rw [a, b, c]

theorem e_period (hQ : |τ - τ₀| ≤ 4 / 10 ^ 9) (n : ℤ) :
    eZ (XA τ 0) n = eZ (XB τ (20 / 19)) (n + 1) := by
  have a := uA_period hQ (n + 1) 0 (Or.inl rfl)
  have b := uA_period hQ n 0 (Or.inl rfl)
  show uA τ (n + 1) 0 0 - uA τ n 0 0 = uB τ (n + 1 + 1) 0 (20 / 19) - uB τ (n + 1) 0 (20 / 19)
  rw [a, b]

/-! ### The wake -/

theorem wake_ge (h1 : τm ≤ τ) (h2 : τ ≤ τp) (hs : strain τ = 1) (η : ℝ) (hη : η ≤ -4) :
    1 ≤ Uf τ (η + 1) - Uf τ η := by
  have hQ := in_Q0 h1 h2
  obtain ⟨WA, WB⟩ := window h1 h2
  obtain ⟨b1, b2⟩ := switch_bounds h1 h2
  have hτT : τ ≤ 20 / 19 := by unfold wc at b2; linarith
  have WT := WB (20 / 19) hτT le_rfl
  have hceil : ∀ x : ℝ, ∀ m : ℤ, x ≤ m → ⌈x⌉ ≤ m := fun x m h => Int.ceil_le.mpr h
  have key := wake_strain (U := Uf τ) (U1 := U1f τ) (U2 := U2f τ) (a := -4) (q := 100 / 361)
    (M := 2 / 361) (C := 100 / 361 * (3200 / 3 * (5 / 3) ^ 5)) (ρ := 5 / 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Uf_deriv h1 h2)
    (fun x hx => U1f_deriv h1 h2 hs x (by linarith)) ?_ ?_ ?_ η hη
  · -- the strain at `η = -4` is the strain of bond `-3` at the end of the period
    have hE : 103 / 100 ≤ Uf τ (-4 + 1) - Uf τ (-4) := by
      obtain ⟨z, -, e0, ep, -, -⟩ := profile_win h1 h2 (-4)
      have c4 : ⌈(-4 : ℝ)⌉ = -4 := by
        have := ceil_int (-4); push_cast at this; exact this
      have t4 : tOf wc (-4 : ℝ) = 0 := by
        have := tOf_int (-4); push_cast at this; exact this
      rcases profile_at τ (-4) with ⟨ht, e0, ep, -, -⟩ | ⟨ht, -⟩
      · rw [e0, ep, c4, t4]
        have := e_period hQ (-4)
        have s := WT.soft
        have e3 : ((-4 : ℤ) + 1) = -3 := by norm_num
        rw [e3] at this
        show 103 / 100 ≤ eZ (XA τ 0) (-4)
        rw [this]; exact s
      · rw [t4] at ht; linarith
    have k := abs_le.mp key
    norm_num at k hE ⊢
    linarith [k.1]
  · -- the wake equation
    intro x hx
    obtain ⟨z, -, e0, ep, em, e2⟩ := profile_win h1 h2 x
    have hn : ⌈x⌉ ≤ -4 := hceil x (-4) (by push_cast; linarith)
    rw [e2 (by omega), e0, ep, em]
    rfl
  · -- the bound near `η = -4`
    intro x hx1 hx2
    obtain ⟨z, W, -, -, -, e2⟩ := profile_win h1 h2 x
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
      have t5 : tOf wc x = 0 := by
        rw [hx5]; have := tOf_int (-5); push_cast at this; exact this
      rcases profile_at τ x with ⟨ht, -, -, -, e2'⟩ | ⟨ht, -⟩
      · rw [e2', c, t5, accA_soft hQ _ (by norm_num), dd_period hQ]
        have e4 : ((-5 : ℤ) + 1) = -4 := by norm_num
        rw [e4]
        have d := abs_le.mp WT.dd4
        have w : -1 / wc * (-1 / wc * (1 / 4 * ddZ (XB τ (20 / 19)) (-4)))
            = 100 / 361 * ddZ (XB τ (20 / 19)) (-4) := by rw [← wc_sq]; ring
        rw [w, abs_le]
        constructor <;> linarith [d.1, d.2]
      · rw [t5] at ht; linarith
    · rw [e2 hn, c]
      have d := abs_le.mp W.dd4
      rw [abs_le]
      constructor <;> linarith [d.1, d.2]
    · rw [e2 hn, c]
      have d := abs_le.mp W.dd3
      rw [abs_le]
      constructor <;> linarith [d.1, d.2]
  · -- growth far behind
    intro k x hx1 hx2
    obtain ⟨z, W, -, -, -, e2⟩ := profile_win h1 h2 x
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
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100 / 361)]
    calc 100 / 361 * |ddZ z ⌈x⌉| ≤ 100 / 361 * (3200 / 3 * (3 / 5 : ℝ) ^ ⌈x⌉) :=
          mul_le_mul_of_nonneg_left d (by norm_num)
      _ ≤ 100 / 361 * (3200 / 3 * ((5 / 3 : ℝ) ^ 5 * (5 / 3 : ℝ) ^ k)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = _ := by ring

/-! ### The sign conditions -/

theorem ceil_shift (m : ℤ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 20 / 19) :
    ⌈(m : ℝ) - wc * t⌉ = m ∧ tOf wc ((m : ℝ) - wc * t) = t := by
  have hw : wc * t < 1 := by unfold wc; linarith
  have hw0 : 0 ≤ wc * t := mul_nonneg wc_pos.le h0
  have hc : ⌈(m : ℝ) - wc * t⌉ = m := by
    rw [Int.ceil_eq_iff]; constructor <;> linarith
  refine ⟨hc, ?_⟩
  unfold tOf
  rw [hc]
  have := wc_pos.ne'
  field_simp
  ring

theorem signs (h1 : τm ≤ τ) (h2 : τ ≤ τp) (hs : strain τ = 1) : Signs τ := by
  obtain ⟨WA, WB⟩ := window h1 h2
  obtain ⟨b1, b2⟩ := switch_bounds h1 h2
  have hτT : τ < 20 / 19 := by unfold wc at b2; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht0 ht m hm
    have W := WA t ht0 ht
    show eZ (XA τ t) m ≤ 1
    rcases (by omega : m = -2 ∨ (-1 ≤ m ∧ m ≤ 11) ∨ 12 ≤ m) with rfl | ⟨a, b⟩ | a
    · exact bondA_le h1 h2 hs t ht0 ht
    · exact W.stiff m a b
    · exact W.far m a
  · intro t ht0 ht m hm
    have W := WA t ht0 ht
    rcases (by omega : m = -3 ∨ m ≤ -4) with rfl | a
    · have := W.soft
      show 1 ≤ eZ (XA τ t) (-3)
      linarith
    · obtain ⟨c1, c2⟩ := ceil_shift m t ht0 (lt_of_le_of_lt ht hτT)
      have hη : (m : ℝ) - wc * t ≤ -4 := by
        have : (m : ℝ) ≤ -4 := by exact_mod_cast a
        have := mul_nonneg wc_pos.le ht0
        linarith
      have w := wake_ge h1 h2 hs _ hη
      rcases profile_at τ ((m : ℝ) - wc * t) with ⟨-, e0, ep, -, -⟩ | ⟨hlt, -⟩
      · rw [e0, ep, c1, c2] at w; exact w
      · rw [c2] at hlt; linarith
  · intro t ht0 ht m hm
    have W := WB t ht0.le ht.le
    show eZ (XB τ t) m ≤ 1
    rcases (by omega : (-1 ≤ m ∧ m ≤ 11) ∨ 12 ≤ m) with ⟨a, b⟩ | a
    · exact W.stiff m a b
    · exact W.far m a
  · intro t ht0 ht m hm
    have W := WB t ht0.le ht.le
    rcases (by omega : m = -2 ∨ m = -3 ∨ m ≤ -4) with rfl | rfl | a
    · exact bondB_ge h1 h2 hs t ht0.le ht.le
    · have := W.soft
      show 1 ≤ eZ (XB τ t) (-3)
      linarith
    · obtain ⟨c1, c2⟩ := ceil_shift m t (le_trans b1.le ht0.le) ht
      have hη : (m : ℝ) - wc * t ≤ -4 := by
        have : (m : ℝ) ≤ -4 := by exact_mod_cast a
        have := mul_nonneg wc_pos.le (le_trans b1.le ht0.le)
        linarith
      have w := wake_ge h1 h2 hs _ hη
      rcases profile_at τ ((m : ℝ) - wc * t) with ⟨hle, -⟩ | ⟨-, e0, ep, -, -⟩
      · rw [c2] at hle; linarith
      · rw [e0, ep, c1, c2] at w; exact w

end LatticeFracture.Period

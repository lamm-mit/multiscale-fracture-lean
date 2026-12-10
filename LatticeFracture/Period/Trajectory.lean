/-
From the periodic orbit to the travelling profile.  The orbit in weighted coordinates gives
the displacements `u_n(t)` of the atoms over one period (two phases, switch at time `τ`); the
profile is `U(n - w t) = u_n(t)`.  Its derivatives exist everywhere (second derivative except
at the tip), and it solves the lattice equations with the prescribed switching.
-/
import LatticeFracture.Period.PointCert
import LatticeFracture.Period.Piecewise
import LatticeFracture.Period.Bracket
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace LatticeFracture.Period

open LatticeFracture.Cert

noncomputable abbrev A1 : E →L[ℝ] E := genOp (2 ^ 256) (-2)
noncomputable abbrev A2 : E →L[ℝ] E := genOp (2 ^ 256) (-1)

private theorem hB : 1535 < 2 ^ 256 := by norm_num

theorem A1_u (x : E) (n : ℤ) : A1 x (idxOf n 0) = x (idxOf n 1) := gen_apply_u hB (Or.inl rfl) x n
theorem A2_u (x : E) (n : ℤ) : A2 x (idxOf n 0) = x (idxOf n 1) := gen_apply_u hB (Or.inr (Or.inl rfl)) x n

theorem A1_v (x : E) (n : ℤ) : A1 x (idxOf n 1)
    = (cR (-2) n : ℝ) / 300 * x (idxOf (n + 1) 0) + (cD (-2) n : ℝ) / 300 * x (idxOf n 0)
      + (cL (-2) n : ℝ) / 300 * x (idxOf (n - 1) 0) + (cO (-2) n : ℝ) / 300 * x 0 :=
  gen_apply_v hB (Or.inl rfl) x n

theorem A2_v (x : E) (n : ℤ) : A2 x (idxOf n 1)
    = (cR (-1) n : ℝ) / 300 * x (idxOf (n + 1) 0) + (cD (-1) n : ℝ) / 300 * x (idxOf n 0)
      + (cL (-1) n : ℝ) / 300 * x (idxOf (n - 1) 0) + (cO (-1) n : ℝ) / 300 * x 0 :=
  gen_apply_v hB (Or.inr (Or.inl rfl)) x n

/-- At the switch the two generators give the same acceleration when the strain of bond `-2`
equals the threshold. -/
theorem gen_switch (z : E) (h0 : z 0 = 1) (hs : ℓs z = 1) (n : ℤ) :
    A1 z (idxOf n 1) = A2 z (idxOf n 1) := by
  rw [A1_v, A2_v, h0]
  unfold ℓs at hs
  by_cases h2 : n = -2
  · subst h2
    norm_num [cR, cD, cL, cO, idxOf]
    linarith
  by_cases h1 : n = -1
  · subst h1
    norm_num [cR, cD, cL, cO, idxOf]
    linarith
  unfold cR cD cL cO
  split_ifs <;> first | (exfalso; omega) | rfl

set_option maxHeartbeats 4000000 in
/-- Period relation for the accelerations (away from the tip atom). -/
theorem gen_shift (x y : E) (hxy : ∀ m, x (idxOf m 0) = 3 / 5 * y (idxOf (m + 1) 0))
    (h0 : x 0 = y 0) (n : ℤ) (hn : n ≠ 0) :
    A1 x (idxOf n 1) = 3 / 5 * A2 y (idxOf (n + 1) 1) := by
  rw [A1_v, A2_v, hxy (n + 1), hxy n, hxy (n - 1), h0]
  have e1 : n - 1 + 1 = n := by ring
  have e2 : n + 1 - 1 = n := by ring
  rw [e1, e2]
  unfold cR cD cL cO
  split_ifs <;> first | (exfalso; omega) | (push_cast; ring)

/-- Bond force of the prescribed-switching problem: bonds `m ≥ ns` are stiff. -/
noncomputable def Fb (ns m : ℤ) (e : ℝ) : ℝ := if ns ≤ m then e else e / 4 + 3 / 4

/-- The generator in physical variables: Newton's equation of atom `n`. -/
theorem gen_force {ns : ℤ} (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (x : E) (h0 : x 0 = 1) (n : ℤ) :
    (3 / 5 : ℝ) ^ n * genOp (2 ^ 256) ns x (idxOf n 1)
      = Fb ns n ((3 / 5 : ℝ) ^ (n + 1) * x (idxOf (n + 1) 0) - (3 / 5 : ℝ) ^ n * x (idxOf n 0))
        - Fb ns (n - 1)
          ((3 / 5 : ℝ) ^ n * x (idxOf n 0) - (3 / 5 : ℝ) ^ (n - 1) * x (idxOf (n - 1) 0))
        - (if 1 ≤ n then 1 / 10 * ((3 / 5 : ℝ) ^ n * x (idxOf n 0)) else 0) := by
  have hv : genOp (2 ^ 256) ns x (idxOf n 1) = _ := gen_apply_v hB hns x n
  rw [hv, h0]
  have p1 : (3 / 5 : ℝ) ^ (n + 1) = (3 / 5 : ℝ) ^ n * (3 / 5) := zpow_add_one₀ (by norm_num) n
  have p2 : (3 / 5 : ℝ) ^ (n - 1) = (3 / 5 : ℝ) ^ n * (5 / 3) := by
    rw [zpow_sub_one₀ (by norm_num) n]; norm_num
  rw [p1, p2]
  rcases hns with rfl | rfl | rfl
  · by_cases h : n = -2
    · subst h
      norm_num [cR, cD, cL, cO, Fb]
      ring
    · unfold cR cD cL cO Fb
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  · by_cases h : n = -1
    · subst h
      norm_num [cR, cD, cL, cO, Fb]
      ring
    · unfold cR cD cL cO Fb
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  · by_cases h : n = 0
    · subst h
      norm_num [cR, cD, cL, cO, Fb]
      ring
    · unfold cR cD cL cO Fb
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)

/-! ### The two phases of the orbit -/

/-- Phase A (all times): the flow of the first generator from the fixed point. -/
noncomputable def XA (τ t : ℝ) : E := NormedSpace.exp (t • A1) (xstar τ)

/-- Phase B (all times): the flow of the second generator from the state at the switch. -/
noncomputable def XB (τ t : ℝ) : E := NormedSpace.exp ((t - τ) • A2) (zstar τ)

theorem XA_zero (τ : ℝ) : XA τ 0 = xstar τ := by simp [XA]
theorem XA_switch (τ : ℝ) : XA τ τ = zstar τ := rfl
theorem XB_switch (τ : ℝ) : XB τ τ = zstar τ := by simp [XB]

theorem hasDerivAt_XA (τ : ℝ) (p : ℤ) (t : ℝ) :
    HasDerivAt (fun s => XA τ s p) (A1 (XA τ t) p) t := hasDerivAt_flow_apply A1 (xstar τ) p t

theorem hasDerivAt_XB (τ : ℝ) (p : ℤ) (t : ℝ) :
    HasDerivAt (fun s => XB τ s p) (A2 (XB τ t) p) t :=
  (hasDerivAt_flow_apply A2 (zstar τ) p (t - τ)).comp_sub_const t τ

variable {τ : ℝ}

theorem XA_apply_zero (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9) (t : ℝ) : XA τ t 0 = 1 := by
  unfold XA; rw [exp_apply_zero hB (Or.inl rfl), xstar_zero hτ]

theorem zstar_apply_zero (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9) : zstar τ 0 = 1 := XA_apply_zero hτ τ

theorem XB_apply_zero (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9) (t : ℝ) : XB τ t 0 = 1 := by
  unfold XB; rw [exp_apply_zero hB (Or.inr (Or.inl rfl)), zstar_apply_zero hτ]

/-- The fixed-point property: the state at the end of the period, shifted, is the start. -/
theorem xstar_eq_shift (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9) :
    xstar τ = shiftOp (2 ^ 256) (XB τ (20 / 19)) := by
  have h := xstar_fixed hτ
  rw [← h]
  rfl

theorem xstar_idx (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9) (n c : ℤ) (hc : c = 0 ∨ c = 1) :
    xstar τ (idxOf n c) = 3 / 5 * XB τ (20 / 19) (idxOf (n + 1) c) := by
  conv_lhs => rw [xstar_eq_shift hτ]
  exact shift_apply_idx (by norm_num) _ n c hc

/-! ### Physical variables -/

/-- Displacement (`c = 0`) and velocity (`c = 1`) of atom `n`. -/
noncomputable def uA (τ : ℝ) (n c : ℤ) (t : ℝ) : ℝ := (3 / 5 : ℝ) ^ n * XA τ t (idxOf n c)
noncomputable def uB (τ : ℝ) (n c : ℤ) (t : ℝ) : ℝ := (3 / 5 : ℝ) ^ n * XB τ t (idxOf n c)

/-- Acceleration of atom `n`. -/
noncomputable def aA (τ : ℝ) (n : ℤ) (t : ℝ) : ℝ := (3 / 5 : ℝ) ^ n * A1 (XA τ t) (idxOf n 1)
noncomputable def aB (τ : ℝ) (n : ℤ) (t : ℝ) : ℝ := (3 / 5 : ℝ) ^ n * A2 (XB τ t) (idxOf n 1)

theorem hasDerivAt_uA0 (τ : ℝ) (n : ℤ) (t : ℝ) : HasDerivAt (uA τ n 0) (uA τ n 1 t) t := by
  have := (hasDerivAt_XA τ (idxOf n 0) t).const_mul ((3 / 5 : ℝ) ^ n)
  rwa [A1_u] at this

theorem hasDerivAt_uA1 (τ : ℝ) (n : ℤ) (t : ℝ) : HasDerivAt (uA τ n 1) (aA τ n t) t :=
  (hasDerivAt_XA τ (idxOf n 1) t).const_mul ((3 / 5 : ℝ) ^ n)

theorem hasDerivAt_uB0 (τ : ℝ) (n : ℤ) (t : ℝ) : HasDerivAt (uB τ n 0) (uB τ n 1 t) t := by
  have := (hasDerivAt_XB τ (idxOf n 0) t).const_mul ((3 / 5 : ℝ) ^ n)
  rwa [A2_u] at this

theorem hasDerivAt_uB1 (τ : ℝ) (n : ℤ) (t : ℝ) : HasDerivAt (uB τ n 1) (aB τ n t) t :=
  (hasDerivAt_XB τ (idxOf n 1) t).const_mul ((3 / 5 : ℝ) ^ n)

/-- Newton's equations in phase A: bonds `m ≥ -2` stiff, glue on atoms `n ≥ 1`. -/
theorem aA_eq (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9) (n : ℤ) (t : ℝ) :
    aA τ n t = Fb (-2) n (uA τ (n + 1) 0 t - uA τ n 0 t)
      - Fb (-2) (n - 1) (uA τ n 0 t - uA τ (n - 1) 0 t)
      - (if 1 ≤ n then 1 / 10 * uA τ n 0 t else 0) :=
  gen_force (Or.inl rfl) (XA τ t) (XA_apply_zero hτ t) n

/-- Newton's equations in phase B: bonds `m ≥ -1` stiff. -/
theorem aB_eq (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9) (n : ℤ) (t : ℝ) :
    aB τ n t = Fb (-1) n (uB τ (n + 1) 0 t - uB τ n 0 t)
      - Fb (-1) (n - 1) (uB τ n 0 t - uB τ (n - 1) 0 t)
      - (if 1 ≤ n then 1 / 10 * uB τ n 0 t else 0) :=
  gen_force (Or.inr (Or.inl rfl)) (XB τ t) (XB_apply_zero hτ t) n

theorem uA_switch (τ : ℝ) (n c : ℤ) : uA τ n c τ = uB τ n c τ := by
  unfold uA uB; rw [XA_switch, XB_switch]

theorem aA_switch (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9) (hs : strain τ = 1) (n : ℤ) :
    aA τ n τ = aB τ n τ := by
  unfold aA aB
  rw [XA_switch, XB_switch, gen_switch (zstar τ) (zstar_apply_zero hτ) hs n]

theorem uA_period (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9) (n c : ℤ) (hc : c = 0 ∨ c = 1) :
    uA τ n c 0 = uB τ (n + 1) c (20 / 19) := by
  unfold uA uB
  rw [XA_zero, xstar_idx hτ n c hc, zpow_add_one₀ (by norm_num : (3 / 5 : ℝ) ≠ 0)]
  ring

theorem aA_period (hτ : |τ - τ₀| ≤ 4 / 10 ^ 9) (n : ℤ) (hn : n ≠ 0) :
    aA τ n 0 = aB τ (n + 1) (20 / 19) := by
  unfold aA aB
  rw [XA_zero, gen_shift (xstar τ) (XB τ (20 / 19)) (fun m => xstar_idx hτ m 0 (Or.inl rfl))
    (by rw [xstar_zero hτ, XB_apply_zero hτ]) n hn,
    zpow_add_one₀ (by norm_num : (3 / 5 : ℝ) ≠ 0)]
  ring

/-! ### The profile -/

/-- The crack speed. -/
noncomputable def wc : ℝ := 19 / 20

theorem wc_pos : 0 < wc := by unfold wc; norm_num

/-- The profile and its first two derivatives. -/
noncomputable def Uf (τ : ℝ) : ℝ → ℝ :=
  PW wc τ (fun n η => uA τ n 0 (((n : ℝ) - η) / wc)) (fun n η => uB τ n 0 (((n : ℝ) - η) / wc))

noncomputable def U1f (τ : ℝ) : ℝ → ℝ :=
  PW wc τ (fun n η => -1 / wc * uA τ n 1 (((n : ℝ) - η) / wc))
    (fun n η => -1 / wc * uB τ n 1 (((n : ℝ) - η) / wc))

noncomputable def U2f (τ : ℝ) : ℝ → ℝ :=
  PW wc τ (fun n η => -1 / wc * (-1 / wc * aA τ n (((n : ℝ) - η) / wc)))
    (fun n η => -1 / wc * (-1 / wc * aB τ n (((n : ℝ) - η) / wc)))

private theorem inner (n : ℤ) (η : ℝ) :
    HasDerivAt (fun η : ℝ => ((n : ℝ) - η) / wc) (-1 / wc) η :=
  ((hasDerivAt_id η).const_sub (n : ℝ)).div_const wc

private theorem comp_inner {f : ℝ → ℝ} {f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (n : ℤ)
    (η : ℝ) : HasDerivAt (fun η : ℝ => f (((n : ℝ) - η) / wc))
      (-1 / wc * f' (((n : ℝ) - η) / wc)) η := by
  have := (hf (((n : ℝ) - η) / wc)).comp η (inner n η)
  rw [mul_comm] at this
  exact this

theorem switch_bounds (h1 : τm ≤ τ) (h2 : τ ≤ τp) : 0 < τ ∧ wc * τ < 1 := by
  unfold τm at h1; unfold τp at h2; unfold wc
  constructor <;> linarith

private theorem int_arg {η₀ : ℝ} (h : ((⌈η₀⌉ : ℤ) : ℝ) = η₀) :
    (((⌈η₀⌉ : ℤ) : ℝ) - η₀) / wc = 0 ∧ (((⌈η₀⌉ + 1 : ℤ) : ℝ) - η₀) / wc = 20 / 19 := by
  constructor
  · rw [h, sub_self, zero_div]
  · push_cast; rw [h]; unfold wc; norm_num

theorem Uf_deriv (h1 : τm ≤ τ) (h2 : τ ≤ τp) (η : ℝ) : HasDerivAt (Uf τ) (U1f τ η) η := by
  have hQ := in_Q0 h1 h2
  obtain ⟨b1, b2⟩ := switch_bounds h1 h2
  refine PW_hasDerivAt wc_pos b1 b2 _ _ _ _ η (fun n => comp_inner (hasDerivAt_uA0 τ n) n η)
    (fun n => comp_inner (hasDerivAt_uB0 τ n) n η) ?_ ?_
  · intro h
    have e : (((⌈η⌉ : ℤ) : ℝ) - η) / wc = τ := h
    simp only [e, uA_switch, and_self]
  · intro h
    obtain ⟨e1, e2⟩ := int_arg h
    simp only [e1, e2]
    rw [uA_period hQ _ 0 (Or.inl rfl), uA_period hQ _ 1 (Or.inr rfl)]
    exact ⟨rfl, rfl⟩

theorem U1f_deriv (h1 : τm ≤ τ) (h2 : τ ≤ τp) (hs : strain τ = 1) (η : ℝ) (hη : η ≠ 0) :
    HasDerivAt (U1f τ) (U2f τ η) η := by
  have hQ := in_Q0 h1 h2
  obtain ⟨b1, b2⟩ := switch_bounds h1 h2
  refine PW_hasDerivAt wc_pos b1 b2 _ _ _ _ η
    (fun n => (comp_inner (hasDerivAt_uA1 τ n) n η).const_mul (-1 / wc))
    (fun n => (comp_inner (hasDerivAt_uB1 τ n) n η).const_mul (-1 / wc)) ?_ ?_
  · intro h
    have e : (((⌈η⌉ : ℤ) : ℝ) - η) / wc = τ := h
    simp only [e, uA_switch, aA_switch hQ hs, and_self]
  · intro h
    obtain ⟨e1, e2⟩ := int_arg h
    have hn : ⌈η⌉ ≠ 0 := by
      intro h0; rw [h0] at h; exact hη (by rw [← h]; simp)
    simp only [e1, e2]
    rw [uA_period hQ _ 1 (Or.inr rfl), aA_period hQ _ hn]
    exact ⟨rfl, rfl⟩

theorem U1f_continuous (h1 : τm ≤ τ) (h2 : τ ≤ τp) : Continuous (U1f τ) := by
  have hQ := in_Q0 h1 h2
  obtain ⟨b1, b2⟩ := switch_bounds h1 h2
  refine continuous_iff_continuousAt.mpr fun η => ?_
  refine PW_continuousAt wc_pos b1 b2 _ _ η
    (fun n => ((comp_inner (hasDerivAt_uA1 τ n) n η).const_mul (-1 / wc)).continuousAt)
    (fun n => ((comp_inner (hasDerivAt_uB1 τ n) n η).const_mul (-1 / wc)).continuousAt) ?_ ?_
  · intro h
    have e : (((⌈η⌉ : ℤ) : ℝ) - η) / wc = τ := h
    simp only [e, uA_switch]
  · intro h
    obtain ⟨e1, e2⟩ := int_arg h
    simp only [e1, e2]
    rw [uA_period hQ _ 1 (Or.inr rfl)]

/-- Values of the profile, its neighbours and its second derivative at a point, in terms of
the atom `n = ⌈η⌉` and the time `t` within the period. -/
theorem profile_at (τ η : ℝ) :
    (tOf wc η ≤ τ ∧ Uf τ η = uA τ ⌈η⌉ 0 (tOf wc η) ∧ Uf τ (η + 1) = uA τ (⌈η⌉ + 1) 0 (tOf wc η)
        ∧ Uf τ (η - 1) = uA τ (⌈η⌉ - 1) 0 (tOf wc η)
        ∧ U2f τ η = -1 / wc * (-1 / wc * aA τ ⌈η⌉ (tOf wc η)))
    ∨ (τ < tOf wc η ∧ Uf τ η = uB τ ⌈η⌉ 0 (tOf wc η)
        ∧ Uf τ (η + 1) = uB τ (⌈η⌉ + 1) 0 (tOf wc η)
        ∧ Uf τ (η - 1) = uB τ (⌈η⌉ - 1) 0 (tOf wc η)
        ∧ U2f τ η = -1 / wc * (-1 / wc * aB τ ⌈η⌉ (tOf wc η))) := by
  have tp : tOf wc (η + 1) = tOf wc η := by
    unfold tOf; rw [Int.ceil_add_one]; push_cast; ring_nf
  have tm : tOf wc (η - 1) = tOf wc η := by
    unfold tOf; rw [Int.ceil_sub_one]; push_cast; ring_nf
  have ap : (((⌈η + 1⌉ : ℤ) : ℝ) - (η + 1)) / wc = tOf wc η := tp
  have am : (((⌈η - 1⌉ : ℤ) : ℝ) - (η - 1)) / wc = tOf wc η := tm
  by_cases h : tOf wc η ≤ τ
  · left
    refine ⟨h, if_pos h, ?_, ?_, if_pos h⟩
    · show PW _ _ _ _ _ = _
      unfold PW; rw [if_pos (by rw [tp]; exact h)]; beta_reduce; rw [ap, Int.ceil_add_one]
    · show PW _ _ _ _ _ = _
      unfold PW; rw [if_pos (by rw [tm]; exact h)]; beta_reduce; rw [am, Int.ceil_sub_one]
  · right
    refine ⟨not_le.mp h, if_neg h, ?_, ?_, if_neg h⟩
    · show PW _ _ _ _ _ = _
      unfold PW; rw [if_neg (by rw [tp]; exact h)]; beta_reduce; rw [ap, Int.ceil_add_one]
    · show PW _ _ _ _ _ = _
      unfold PW; rw [if_neg (by rw [tm]; exact h)]; beta_reduce; rw [am, Int.ceil_sub_one]

end LatticeFracture.Period

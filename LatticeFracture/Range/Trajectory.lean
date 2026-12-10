/-
From the periodic orbit to the travelling profile, for a general period `T` (crack speed
`1 / T`) and switch time `τ`; switching bond `-1`.  Port of `Period/Trajectory`.
-/
import LatticeFracture.Range.Orbit
import LatticeFracture.Period.Trajectory

namespace LatticeFracture.Range

open LatticeFracture.Cert
open LatticeFracture.Period (E gen_apply_u gen_apply_v genOp shiftOp Fb gen_force hasDerivAt_flow_apply exp_apply_zero
  shift_apply_idx PW tOf PW_hasDerivAt PW_continuousAt)

/-- Strain of the switching bond `-1` (between atoms `-1` and `0`) in weighted coordinates. -/
noncomputable def ℓs (z : E) : ℝ := z 1 - 5 / 3 * z (-2)

/-- The state at the switch, and the strain of the switching bond there. -/
noncomputable def zstar (T τ : ℝ) : E := NormedSpace.exp (τ • genOp (2 ^ 256) (-1)) (xstar T τ)

noncomputable def strain (T τ : ℝ) : ℝ := ℓs (zstar T τ)

noncomputable abbrev A1 : E →L[ℝ] E := genOp (2 ^ 256) (-1)
noncomputable abbrev A2 : E →L[ℝ] E := genOp (2 ^ 256) 0

private theorem hB : 1535 < 2 ^ 256 := by norm_num

theorem A1_u (x : E) (n : ℤ) : A1 x (idxOf n 0) = x (idxOf n 1) := gen_apply_u hB ((Or.inr (Or.inl rfl))) x n
theorem A2_u (x : E) (n : ℤ) : A2 x (idxOf n 0) = x (idxOf n 1) := gen_apply_u hB ((Or.inr (Or.inr rfl))) x n

theorem A1_v (x : E) (n : ℤ) : A1 x (idxOf n 1)
    = (cR (-1) n : ℝ) / 300 * x (idxOf (n + 1) 0) + (cD (-1) n : ℝ) / 300 * x (idxOf n 0)
      + (cL (-1) n : ℝ) / 300 * x (idxOf (n - 1) 0) + (cO (-1) n : ℝ) / 300 * x 0 :=
  gen_apply_v hB ((Or.inr (Or.inl rfl))) x n

theorem A2_v (x : E) (n : ℤ) : A2 x (idxOf n 1)
    = (cR 0 n : ℝ) / 300 * x (idxOf (n + 1) 0) + (cD 0 n : ℝ) / 300 * x (idxOf n 0)
      + (cL 0 n : ℝ) / 300 * x (idxOf (n - 1) 0) + (cO 0 n : ℝ) / 300 * x 0 :=
  gen_apply_v hB ((Or.inr (Or.inr rfl))) x n

/-- At the switch the two generators give the same acceleration when the strain of bond `-2`
equals the threshold. -/
theorem gen_switch (z : E) (h0 : z 0 = 1) (hs : ℓs z = 1) (n : ℤ) :
    A1 z (idxOf n 1) = A2 z (idxOf n 1) := by
  rw [A1_v, A2_v, h0]
  unfold ℓs at hs
  by_cases h2 : n = -1
  · subst h2
    norm_num [cR, cD, cL, cO, idxOf]
    linarith
  by_cases h1 : n = 0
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

/-! ### The two phases of the orbit -/

/-- Phase A (all times): the flow of the first generator from the fixed point. -/
noncomputable def XA (T τ t : ℝ) : E := NormedSpace.exp (t • A1) (xstar T τ)

/-- Phase B (all times): the flow of the second generator from the state at the switch. -/
noncomputable def XB (T τ t : ℝ) : E := NormedSpace.exp ((t - τ) • A2) (zstar T τ)

theorem XA_zero (T τ : ℝ) : XA T τ 0 = xstar T τ := by simp [XA]
theorem XA_switch (T τ : ℝ) : XA T τ τ = zstar T τ := rfl
theorem XB_switch (T τ : ℝ) : XB T τ τ = zstar T τ := by simp [XB]

theorem hasDerivAt_XA (T τ : ℝ) (p : ℤ) (t : ℝ) :
    HasDerivAt (fun s => XA T τ s p) (A1 (XA T τ t) p) t := hasDerivAt_flow_apply A1 (xstar T τ) p t

theorem hasDerivAt_XB (T τ : ℝ) (p : ℤ) (t : ℝ) :
    HasDerivAt (fun s => XB T τ s p) (A2 (XB T τ t) p) t :=
  (hasDerivAt_flow_apply A2 (zstar T τ) p (t - τ)).comp_sub_const t τ

variable {T τ : ℝ}

theorem XA_apply_zero (hτ : Contr T τ) (t : ℝ) : XA T τ t 0 = 1 := by
  unfold XA; rw [exp_apply_zero hB (Or.inr (Or.inl rfl)), xstar_zero hτ]

theorem zstar_apply_zero (hτ : Contr T τ) : zstar T τ 0 = 1 := XA_apply_zero hτ τ

theorem XB_apply_zero (hτ : Contr T τ) (t : ℝ) : XB T τ t 0 = 1 := by
  unfold XB; rw [exp_apply_zero hB ((Or.inr (Or.inr rfl))), zstar_apply_zero hτ]

/-- The fixed-point property: the state at the end of the period, shifted, is the start. -/
theorem xstar_eq_shift (hτ : Contr T τ) :
    xstar T τ = shiftOp (2 ^ 256) (XB T τ T) := by
  have h := xstar_fixed hτ
  rw [← h]
  rfl

theorem xstar_idx (hτ : Contr T τ) (n c : ℤ) (hc : c = 0 ∨ c = 1) :
    xstar T τ (idxOf n c) = 3 / 5 * XB T τ T (idxOf (n + 1) c) := by
  conv_lhs => rw [xstar_eq_shift hτ]
  exact shift_apply_idx (by norm_num) _ n c hc

/-! ### Physical variables -/

/-- Displacement (`c = 0`) and velocity (`c = 1`) of atom `n`. -/
noncomputable def uA (T τ : ℝ) (n c : ℤ) (t : ℝ) : ℝ := (3 / 5 : ℝ) ^ n * XA T τ t (idxOf n c)
noncomputable def uB (T τ : ℝ) (n c : ℤ) (t : ℝ) : ℝ := (3 / 5 : ℝ) ^ n * XB T τ t (idxOf n c)

/-- Acceleration of atom `n`. -/
noncomputable def aA (T τ : ℝ) (n : ℤ) (t : ℝ) : ℝ := (3 / 5 : ℝ) ^ n * A1 (XA T τ t) (idxOf n 1)
noncomputable def aB (T τ : ℝ) (n : ℤ) (t : ℝ) : ℝ := (3 / 5 : ℝ) ^ n * A2 (XB T τ t) (idxOf n 1)

theorem hasDerivAt_uA0 (T τ : ℝ) (n : ℤ) (t : ℝ) : HasDerivAt (uA T τ n 0) (uA T τ n 1 t) t := by
  have := (hasDerivAt_XA T τ (idxOf n 0) t).const_mul ((3 / 5 : ℝ) ^ n)
  rwa [A1_u] at this

theorem hasDerivAt_uA1 (T τ : ℝ) (n : ℤ) (t : ℝ) : HasDerivAt (uA T τ n 1) (aA T τ n t) t :=
  (hasDerivAt_XA T τ (idxOf n 1) t).const_mul ((3 / 5 : ℝ) ^ n)

theorem hasDerivAt_uB0 (T τ : ℝ) (n : ℤ) (t : ℝ) : HasDerivAt (uB T τ n 0) (uB T τ n 1 t) t := by
  have := (hasDerivAt_XB T τ (idxOf n 0) t).const_mul ((3 / 5 : ℝ) ^ n)
  rwa [A2_u] at this

theorem hasDerivAt_uB1 (T τ : ℝ) (n : ℤ) (t : ℝ) : HasDerivAt (uB T τ n 1) (aB T τ n t) t :=
  (hasDerivAt_XB T τ (idxOf n 1) t).const_mul ((3 / 5 : ℝ) ^ n)

/-- Newton's equations in phase A: bonds `m ≥ -2` stiff, glue on atoms `n ≥ 1`. -/
theorem aA_eq (hτ : Contr T τ) (n : ℤ) (t : ℝ) :
    aA T τ n t = Fb (-1) n (uA T τ (n + 1) 0 t - uA T τ n 0 t)
      - Fb (-1) (n - 1) (uA T τ n 0 t - uA T τ (n - 1) 0 t)
      - (if 1 ≤ n then 1 / 10 * uA T τ n 0 t else 0) :=
  gen_force (Or.inr (Or.inl rfl)) (XA T τ t) (XA_apply_zero hτ t) n

/-- Newton's equations in phase B: bonds `m ≥ -1` stiff. -/
theorem aB_eq (hτ : Contr T τ) (n : ℤ) (t : ℝ) :
    aB T τ n t = Fb 0 n (uB T τ (n + 1) 0 t - uB T τ n 0 t)
      - Fb 0 (n - 1) (uB T τ n 0 t - uB T τ (n - 1) 0 t)
      - (if 1 ≤ n then 1 / 10 * uB T τ n 0 t else 0) :=
  gen_force ((Or.inr (Or.inr rfl))) (XB T τ t) (XB_apply_zero hτ t) n

theorem uA_switch (T τ : ℝ) (n c : ℤ) : uA T τ n c τ = uB T τ n c τ := by
  unfold uA uB; rw [XA_switch, XB_switch]

theorem aA_switch (hτ : Contr T τ) (hs : strain T τ = 1) (n : ℤ) :
    aA T τ n τ = aB T τ n τ := by
  unfold aA aB
  rw [XA_switch, XB_switch, gen_switch (zstar T τ) (zstar_apply_zero hτ) hs n]

theorem uA_period (hτ : Contr T τ) (n c : ℤ) (hc : c = 0 ∨ c = 1) :
    uA T τ n c 0 = uB T τ (n + 1) c T := by
  unfold uA uB
  rw [XA_zero, xstar_idx hτ n c hc, zpow_add_one₀ (by norm_num : (3 / 5 : ℝ) ≠ 0)]
  ring

theorem aA_period (hτ : Contr T τ) (n : ℤ) (hn : n ≠ 0) :
    aA T τ n 0 = aB T τ (n + 1) T := by
  unfold aA aB
  rw [XA_zero, gen_shift (xstar T τ) (XB T τ T) (fun m => xstar_idx hτ m 0 (Or.inl rfl))
    (by rw [xstar_zero hτ, XB_apply_zero hτ]) n hn,
    zpow_add_one₀ (by norm_num : (3 / 5 : ℝ) ≠ 0)]
  ring

/-! ### The profile -/

/-- The crack speed. -/
noncomputable def wc (T : ℝ) : ℝ := 1 / T

theorem wc_pos (hT : 0 < T) : 0 < wc T := by unfold wc; positivity

theorem wτ_lt (b1 : 0 < τ) (b2 : τ < T) : wc T * τ < 1 := by
  unfold wc; rw [one_div, inv_mul_lt_iff₀ (b1.trans b2)]; linarith

/-- The profile and its first two derivatives. -/
noncomputable def Uf (T τ : ℝ) : ℝ → ℝ :=
  PW (wc T) τ (fun n η => uA T τ n 0 (((n : ℝ) - η) / (wc T))) (fun n η => uB T τ n 0 (((n : ℝ) - η) / (wc T)))

noncomputable def U1f (T τ : ℝ) : ℝ → ℝ :=
  PW (wc T) τ (fun n η => -1 / (wc T) * uA T τ n 1 (((n : ℝ) - η) / (wc T)))
    (fun n η => -1 / (wc T) * uB T τ n 1 (((n : ℝ) - η) / (wc T)))

noncomputable def U2f (T τ : ℝ) : ℝ → ℝ :=
  PW (wc T) τ (fun n η => -1 / (wc T) * (-1 / (wc T) * aA T τ n (((n : ℝ) - η) / (wc T))))
    (fun n η => -1 / (wc T) * (-1 / (wc T) * aB T τ n (((n : ℝ) - η) / (wc T))))

private theorem inner (T : ℝ) (n : ℤ) (η : ℝ) :
    HasDerivAt (fun η : ℝ => ((n : ℝ) - η) / (wc T)) (-1 / (wc T)) η :=
  ((hasDerivAt_id η).const_sub (n : ℝ)).div_const (wc T)

private theorem comp_inner (T : ℝ) {f : ℝ → ℝ} {f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (n : ℤ)
    (η : ℝ) : HasDerivAt (fun η : ℝ => f (((n : ℝ) - η) / (wc T)))
      (-1 / (wc T) * f' (((n : ℝ) - η) / (wc T))) η := by
  have := (hf (((n : ℝ) - η) / (wc T))).comp η (inner T n η)
  rw [mul_comm] at this
  exact this

private theorem int_arg (T : ℝ) {η₀ : ℝ} (h : ((⌈η₀⌉ : ℤ) : ℝ) = η₀) :
    (((⌈η₀⌉ : ℤ) : ℝ) - η₀) / (wc T) = 0 ∧ (((⌈η₀⌉ + 1 : ℤ) : ℝ) - η₀) / (wc T) = T := by
  constructor
  · rw [h, sub_self, zero_div]
  · push_cast; rw [h]; unfold wc; simp

theorem Uf_deriv (hQ : Contr T τ) (b1 : 0 < τ) (b2 : τ < T) (η : ℝ) : HasDerivAt (Uf T τ) (U1f T τ η) η := by
  have hT := b1.trans b2
  have b2 := wτ_lt b1 b2
  refine PW_hasDerivAt (wc_pos hT) b1 b2 _ _ _ _ η (fun n => comp_inner T (hasDerivAt_uA0 T τ n) n η)
    (fun n => comp_inner T (hasDerivAt_uB0 T τ n) n η) ?_ ?_
  · intro h
    have e : (((⌈η⌉ : ℤ) : ℝ) - η) / (wc T) = τ := h
    simp only [e, uA_switch, and_self]
  · intro h
    obtain ⟨e1, e2⟩ := int_arg T h
    simp only [e1, e2]
    rw [uA_period hQ _ 0 (Or.inl rfl), uA_period hQ _ 1 (Or.inr rfl)]
    exact ⟨rfl, rfl⟩

theorem U1f_deriv (hQ : Contr T τ) (b1 : 0 < τ) (b2 : τ < T) (hs : strain T τ = 1) (η : ℝ) (hη : η ≠ 0) :
    HasDerivAt (U1f T τ) (U2f T τ η) η := by
  have hT := b1.trans b2
  have b2 := wτ_lt b1 b2
  refine PW_hasDerivAt (wc_pos hT) b1 b2 _ _ _ _ η
    (fun n => (comp_inner T (hasDerivAt_uA1 T τ n) n η).const_mul (-1 / (wc T)))
    (fun n => (comp_inner T (hasDerivAt_uB1 T τ n) n η).const_mul (-1 / (wc T))) ?_ ?_
  · intro h
    have e : (((⌈η⌉ : ℤ) : ℝ) - η) / (wc T) = τ := h
    simp only [e, uA_switch, aA_switch hQ hs, and_self]
  · intro h
    obtain ⟨e1, e2⟩ := int_arg T h
    have hn : ⌈η⌉ ≠ 0 := by
      intro h0; rw [h0] at h; exact hη (by rw [← h]; simp)
    simp only [e1, e2]
    rw [uA_period hQ _ 1 (Or.inr rfl), aA_period hQ _ hn]
    exact ⟨rfl, rfl⟩

theorem U1f_continuous (hQ : Contr T τ) (b1 : 0 < τ) (b2 : τ < T) : Continuous (U1f T τ) := by
  have hT := b1.trans b2
  have b2 := wτ_lt b1 b2
  refine continuous_iff_continuousAt.mpr fun η => ?_
  refine PW_continuousAt (wc_pos hT) b1 b2 _ _ η
    (fun n => ((comp_inner T (hasDerivAt_uA1 T τ n) n η).const_mul (-1 / (wc T))).continuousAt)
    (fun n => ((comp_inner T (hasDerivAt_uB1 T τ n) n η).const_mul (-1 / (wc T))).continuousAt) ?_ ?_
  · intro h
    have e : (((⌈η⌉ : ℤ) : ℝ) - η) / (wc T) = τ := h
    simp only [e, uA_switch]
  · intro h
    obtain ⟨e1, e2⟩ := int_arg T h
    simp only [e1, e2]
    rw [uA_period hQ _ 1 (Or.inr rfl)]

/-- Values of the profile, its neighbours and its second derivative at a point, in terms of
the atom `n = ⌈η⌉` and the time `t` within the period. -/
theorem profile_at (T τ η : ℝ) :
    (tOf (wc T) η ≤ τ ∧ Uf T τ η = uA T τ ⌈η⌉ 0 (tOf (wc T) η) ∧ Uf T τ (η + 1) = uA T τ (⌈η⌉ + 1) 0 (tOf (wc T) η)
        ∧ Uf T τ (η - 1) = uA T τ (⌈η⌉ - 1) 0 (tOf (wc T) η)
        ∧ U2f T τ η = -1 / (wc T) * (-1 / (wc T) * aA T τ ⌈η⌉ (tOf (wc T) η)))
    ∨ (τ < tOf (wc T) η ∧ Uf T τ η = uB T τ ⌈η⌉ 0 (tOf (wc T) η)
        ∧ Uf T τ (η + 1) = uB T τ (⌈η⌉ + 1) 0 (tOf (wc T) η)
        ∧ Uf T τ (η - 1) = uB T τ (⌈η⌉ - 1) 0 (tOf (wc T) η)
        ∧ U2f T τ η = -1 / (wc T) * (-1 / (wc T) * aB T τ ⌈η⌉ (tOf (wc T) η))) := by
  have tp : tOf (wc T) (η + 1) = tOf (wc T) η := by
    unfold tOf; rw [Int.ceil_add_one]; push_cast; ring_nf
  have tm : tOf (wc T) (η - 1) = tOf (wc T) η := by
    unfold tOf; rw [Int.ceil_sub_one]; push_cast; ring_nf
  have ap : (((⌈η + 1⌉ : ℤ) : ℝ) - (η + 1)) / (wc T) = tOf (wc T) η := tp
  have am : (((⌈η - 1⌉ : ℤ) : ℝ) - (η - 1)) / (wc T) = tOf (wc T) η := tm
  by_cases h : tOf (wc T) η ≤ τ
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

end LatticeFracture.Range

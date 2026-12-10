/-
From the prescribed-switching profile and the sign conditions on the bond strains to a steady
crack of the nonlinear (bilinear, softening) lattice.
-/
import LatticeFracture.Period.Trajectory
import LatticeFracture.Fracture.BiharmonicLattice

namespace LatticeFracture.Period

open LatticeFracture.Cert LatticeFracture

/-- Sign conditions: a bond is treated as stiff exactly while its strain is below the
threshold `1`. -/
structure Signs (τ : ℝ) : Prop where
  A_stiff : ∀ t, 0 ≤ t → t ≤ τ → ∀ m : ℤ, -2 ≤ m → uA τ (m + 1) 0 t - uA τ m 0 t ≤ 1
  A_soft : ∀ t, 0 ≤ t → t ≤ τ → ∀ m : ℤ, m ≤ -3 → 1 ≤ uA τ (m + 1) 0 t - uA τ m 0 t
  B_stiff : ∀ t, τ < t → t < 20 / 19 → ∀ m : ℤ, -1 ≤ m → uB τ (m + 1) 0 t - uB τ m 0 t ≤ 1
  B_soft : ∀ t, τ < t → t < 20 / 19 → ∀ m : ℤ, m ≤ -2 → 1 ≤ uB τ (m + 1) 0 t - uB τ m 0 t

theorem Fb_eq {ns m : ℤ} {e : ℝ} (h1 : ns ≤ m → e ≤ 1) (h2 : ¬ns ≤ m → 1 ≤ e) :
    Fb ns m e = biharmonicForce 1 (1 / 4) 1 e := by
  unfold Fb biharmonicForce
  by_cases h : ns ≤ m
  · rw [if_pos h, if_pos (h1 h)]; ring
  · rw [if_neg h]
    have := h2 h
    split_ifs with h3
    · have : e = 1 := le_antisymm h3 this
      rw [this]; norm_num
    · ring

theorem tOf_lt' (η : ℝ) : tOf wc η < 20 / 19 := by
  have := tOf_lt wc_pos η
  unfold wc at this ⊢
  norm_num at this ⊢
  exact this

/-- Newton's equation of the nonlinear lattice along the profile. -/
theorem profile_newton {τ : ℝ} (h1 : τm ≤ τ) (h2 : τ ≤ τp) (S : Signs τ) (η : ℝ) :
    wc ^ 2 * U2f τ η
      = biharmonicForce 1 (1 / 4) 1 (Uf τ (η + 1) - Uf τ η)
        - biharmonicForce 1 (1 / 4) 1 (Uf τ η - Uf τ (η - 1))
        - (if 1 ≤ ⌈η⌉ then 1 / 10 * Uf τ η else 0) := by
  have hQ := in_Q0 h1 h2
  have t0 := tOf_nonneg wc_pos η
  have t1 := tOf_lt' η
  have hw : wc ≠ 0 := wc_pos.ne'
  rcases profile_at τ η with ⟨ht, e0, ep, em, e2⟩ | ⟨ht, e0, ep, em, e2⟩
  · rw [e0, ep, em, e2, aA_eq hQ]
    have f1 : Fb (-2) ⌈η⌉ (uA τ (⌈η⌉ + 1) 0 (tOf wc η) - uA τ ⌈η⌉ 0 (tOf wc η))
        = biharmonicForce 1 (1 / 4) 1 _ :=
      Fb_eq (fun h => S.A_stiff _ t0 ht _ h) (fun h => S.A_soft _ t0 ht _ (by omega))
    have f2 : Fb (-2) (⌈η⌉ - 1) (uA τ ⌈η⌉ 0 (tOf wc η) - uA τ (⌈η⌉ - 1) 0 (tOf wc η))
        = biharmonicForce 1 (1 / 4) 1 (uA τ ⌈η⌉ 0 (tOf wc η) - uA τ (⌈η⌉ - 1) 0 (tOf wc η)) := by
      apply Fb_eq
      · intro h
        have := S.A_stiff _ t0 ht (⌈η⌉ - 1) h
        rwa [sub_add_cancel] at this
      · intro h
        have := S.A_soft _ t0 ht (⌈η⌉ - 1) (by omega)
        rwa [sub_add_cancel] at this
    rw [f1, f2]
    field_simp
  · rw [e0, ep, em, e2, aB_eq hQ]
    have f1 : Fb (-1) ⌈η⌉ (uB τ (⌈η⌉ + 1) 0 (tOf wc η) - uB τ ⌈η⌉ 0 (tOf wc η))
        = biharmonicForce 1 (1 / 4) 1 _ :=
      Fb_eq (fun h => S.B_stiff _ ht t1 _ h) (fun h => S.B_soft _ ht t1 _ (by omega))
    have f2 : Fb (-1) (⌈η⌉ - 1) (uB τ ⌈η⌉ 0 (tOf wc η) - uB τ (⌈η⌉ - 1) 0 (tOf wc η))
        = biharmonicForce 1 (1 / 4) 1 (uB τ ⌈η⌉ 0 (tOf wc η) - uB τ (⌈η⌉ - 1) 0 (tOf wc η)) := by
      apply Fb_eq
      · intro h
        have := S.B_stiff _ ht t1 (⌈η⌉ - 1) h
        rwa [sub_add_cancel] at this
      · intro h
        have := S.B_soft _ ht t1 (⌈η⌉ - 1) (by omega)
        rwa [sub_add_cancel] at this
    rw [f1, f2]
    field_simp

/-- **A steady crack from the sign conditions.** -/
theorem crack_of_signs {τ : ℝ} (h1 : τm ≤ τ) (h2 : τ ≤ τp) (hs : strain τ = 1) (S : Signs τ) :
    SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) wc
      (Uf τ) (U1f τ) (U2f τ) where
  deriv := Uf_deriv h1 h2
  deriv2 := U1f_deriv h1 h2 hs
  cont1 := U1f_continuous h1 h2
  free := by
    intro η hη
    have := profile_newton h1 h2 S η
    have hc : ¬(1 ≤ ⌈η⌉) := by
      have : ⌈η⌉ ≤ 0 := Int.ceil_le.mpr (by simpa using hη.le)
      omega
    rw [if_neg hc] at this
    show 1 * wc ^ 2 * U2f τ η = biharmonicForce 1 (1 / 4) 1 _ - biharmonicForce 1 (1 / 4) 1 _
    linarith
  bonded := by
    intro η hη
    have := profile_newton h1 h2 S η
    have hc : 1 ≤ ⌈η⌉ := Int.ceil_pos.mpr hη
    rw [if_pos hc] at this
    show 1 * wc ^ 2 * U2f τ η
      = biharmonicForce 1 (1 / 4) 1 _ - biharmonicForce 1 (1 / 4) 1 _ - 1 / 10 * Uf τ η
    linarith

end LatticeFracture.Period

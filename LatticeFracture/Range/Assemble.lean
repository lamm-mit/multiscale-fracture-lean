/-
From the prescribed-switching profile and the sign conditions on the bond strains to a steady
crack of the nonlinear (bilinear, softening) lattice; general period `T`, switching bond `-1`.
-/
import LatticeFracture.Range.Trajectory
import LatticeFracture.Period.Assemble

namespace LatticeFracture.Range

open LatticeFracture.Cert LatticeFracture
open LatticeFracture.Period (E Fb Fb_eq tOf tOf_nonneg)

/-- Sign conditions: a bond is treated as stiff exactly while its strain is below the
threshold `1`. -/
structure Signs (T τ : ℝ) : Prop where
  A_stiff : ∀ t, 0 ≤ t → t ≤ τ → ∀ m : ℤ, -1 ≤ m → uA T τ (m + 1) 0 t - uA T τ m 0 t ≤ 1
  A_soft : ∀ t, 0 ≤ t → t ≤ τ → ∀ m : ℤ, m ≤ -2 → 1 ≤ uA T τ (m + 1) 0 t - uA T τ m 0 t
  B_stiff : ∀ t, τ < t → t < T → ∀ m : ℤ, 0 ≤ m → uB T τ (m + 1) 0 t - uB T τ m 0 t ≤ 1
  B_soft : ∀ t, τ < t → t < T → ∀ m : ℤ, m ≤ -1 → 1 ≤ uB T τ (m + 1) 0 t - uB T τ m 0 t

theorem tOf_lt' {T : ℝ} (hT : 0 < T) (η : ℝ) : tOf (wc T) η < T := by
  have := Period.tOf_lt (wc_pos hT) η
  unfold wc at this ⊢
  simpa using this

/-- Newton's equation of the nonlinear lattice along the profile. -/
theorem profile_newton {T τ : ℝ} (hQ : Contr T τ) (b1 : 0 < τ) (b2 : τ < T) (S : Signs T τ) (η : ℝ) :
    (wc T) ^ 2 * U2f T τ η
      = biharmonicForce 1 (1 / 4) 1 (Uf T τ (η + 1) - Uf T τ η)
        - biharmonicForce 1 (1 / 4) 1 (Uf T τ η - Uf T τ (η - 1))
        - (if 1 ≤ ⌈η⌉ then 1 / 10 * Uf T τ η else 0) := by
  have hT := b1.trans b2
  have t0 := tOf_nonneg (wc_pos hT) η
  have t1 := tOf_lt' hT η
  have hw : (wc T) ≠ 0 := (wc_pos hT).ne'
  rcases profile_at T τ η with ⟨ht, e0, ep, em, e2⟩ | ⟨ht, e0, ep, em, e2⟩
  · rw [e0, ep, em, e2, aA_eq hQ]
    have f1 : Fb (-1) ⌈η⌉ (uA T τ (⌈η⌉ + 1) 0 (tOf (wc T) η) - uA T τ ⌈η⌉ 0 (tOf (wc T) η))
        = biharmonicForce 1 (1 / 4) 1 _ :=
      Fb_eq (fun h => S.A_stiff _ t0 ht _ h) (fun h => S.A_soft _ t0 ht _ (by omega))
    have f2 : Fb (-1) (⌈η⌉ - 1) (uA T τ ⌈η⌉ 0 (tOf (wc T) η) - uA T τ (⌈η⌉ - 1) 0 (tOf (wc T) η))
        = biharmonicForce 1 (1 / 4) 1 (uA T τ ⌈η⌉ 0 (tOf (wc T) η) - uA T τ (⌈η⌉ - 1) 0 (tOf (wc T) η)) := by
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
    have f1 : Fb 0 ⌈η⌉ (uB T τ (⌈η⌉ + 1) 0 (tOf (wc T) η) - uB T τ ⌈η⌉ 0 (tOf (wc T) η))
        = biharmonicForce 1 (1 / 4) 1 _ :=
      Fb_eq (fun h => S.B_stiff _ ht t1 _ h) (fun h => S.B_soft _ ht t1 _ (by omega))
    have f2 : Fb 0 (⌈η⌉ - 1) (uB T τ ⌈η⌉ 0 (tOf (wc T) η) - uB T τ (⌈η⌉ - 1) 0 (tOf (wc T) η))
        = biharmonicForce 1 (1 / 4) 1 (uB T τ ⌈η⌉ 0 (tOf (wc T) η) - uB T τ (⌈η⌉ - 1) 0 (tOf (wc T) η)) := by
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
theorem crack_of_signs {T τ : ℝ} (hQ : Contr T τ) (b1 : 0 < τ) (b2 : τ < T) (hs : strain T τ = 1) (S : Signs T τ) :
    SteadyNonlinearCrack (biharmonic 1 (1 / 4) 1 zero_le_one) 1 (1 / 10) (wc T)
      (Uf T τ) (U1f T τ) (U2f T τ) where
  deriv := Uf_deriv hQ b1 b2
  deriv2 := U1f_deriv hQ b1 b2 hs
  cont1 := U1f_continuous hQ b1 b2
  free := by
    intro η hη
    have := profile_newton hQ b1 b2 S η
    have hc : ¬(1 ≤ ⌈η⌉) := by
      have : ⌈η⌉ ≤ 0 := Int.ceil_le.mpr (by simpa using hη.le)
      omega
    rw [if_neg hc] at this
    show 1 * (wc T) ^ 2 * U2f T τ η = biharmonicForce 1 (1 / 4) 1 _ - biharmonicForce 1 (1 / 4) 1 _
    linarith
  bonded := by
    intro η hη
    have := profile_newton hQ b1 b2 S η
    have hc : 1 ≤ ⌈η⌉ := Int.ceil_pos.mpr hη
    rw [if_pos hc] at this
    show 1 * (wc T) ^ 2 * U2f T τ η
      = biharmonicForce 1 (1 / 4) 1 _ - biharmonicForce 1 (1 / 4) 1 _ - 1 / 10 * Uf T τ η
    linarith

end LatticeFracture.Range

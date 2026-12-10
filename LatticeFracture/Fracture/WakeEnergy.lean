/-
# The wake strain without the tip integral

`AffSol.strain_tent` has the constant `(b - k₁) ε - (k - k₁) d`, so the bounds of `WakeBound`
can be stated with the far-wake strain `ε` alone: the wake strain lies between `ε` and
`((b - k₁) ε - (k - k₁) d / 2 + P / 2) / (b - k₁ / 2)`, `P` a bound of the force of the window
bonds.  The energy balance `AffSol.energy_eq` gives `ε²` from the tip stretch and the strain
of the switch bond, and `AffSol.eps_ge` selects the positive root: a negative far-wake strain
would make the whole wake compressed, against a stretched switch bond.
-/
import LatticeFracture.Fracture.WakeBound

namespace LatticeFracture

open Set MeasureTheory Filter Topology

variable {k k₁ kp b ηs d ε : ℝ} {E : Set ℝ} {U U1 : ℝ → ℝ}

/-- **Upper bound of the wake strain** in terms of the far-wake strain. -/
theorem AffSol.wake_strain_le_eps (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k₁)
    (hb : k₁ < b) (hηs : ηs ≤ -1) {P : ℝ}
    (hwin : ∀ s, ηs < s → s < ηs + 1 → k * (U (s + 1) - U s) ≤ P) {η : ℝ} (hη : η ≤ ηs) :
    U (η + 1) - U η
      ≤ max ε (((b - k₁) * ε - (k - k₁) * d / 2 + P / 2) / (b - k₁ / 2)) := by
  obtain ⟨B, hB⟩ := h.strain_bounded ηs
  have hb0 : b ≠ 0 := by linarith
  have hb1 : b - k₁ ≠ 0 := by linarith
  have key := wake_upper (g := fun η => U (η + 1) - U η) (G := affBond k k₁ ηs d U) (B := B)
    (q := (k - k₁) * d) (C := (b - k₁) * ε - (k - k₁) * d) (P := P) hk hb
    h.affBond_integrable (fun x hx => by
      have := h.strain_tent hb0 (η := x) (by linarith)
      linarith) (fun x hx => (le_abs_self _).trans (hB x hx))
    (fun s hs => by
      unfold affBond
      rw [if_neg (by simp only [mem_Ici, not_le]; exact hs)]
      linarith)
    (fun s hs hs' => by
      unfold affBond
      rw [if_pos (by simp only [mem_Ici]; exact hs.le)]
      have := hwin s hs hs'
      linarith) η hη
  have e1 : ((b - k₁) * ε - (k - k₁) * d + (k - k₁) * d) / (b - k₁) = ε := by
    field_simp; ring
  have e2 : (b - k₁) * ε - (k - k₁) * d + (k - k₁) * d / 2 + P / 2
      = (b - k₁) * ε - (k - k₁) * d / 2 + P / 2 := by ring
  rw [e1, e2] at key
  exact key

/-- **Lower bound of the wake strain** in terms of the far-wake strain. -/
theorem AffSol.wake_strain_ge_eps (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k₁)
    (hb : k₁ < b) (hηs : ηs ≤ -1) {P : ℝ}
    (hwin : ∀ s, ηs < s → s < ηs + 1 → P ≤ k * (U (s + 1) - U s)) {η : ℝ} (hη : η ≤ ηs) :
    min ε (((b - k₁) * ε - (k - k₁) * d / 2 + P / 2) / (b - k₁ / 2))
      ≤ U (η + 1) - U η := by
  obtain ⟨B, hB⟩ := h.strain_bounded ηs
  have hb0 : b ≠ 0 := by linarith
  have hb1 : b - k₁ ≠ 0 := by linarith
  have key := wake_lower (g := fun η => U (η + 1) - U η) (G := affBond k k₁ ηs d U) (B := -B)
    (q := (k - k₁) * d) (C := (b - k₁) * ε - (k - k₁) * d) (P := P) hk hb
    h.affBond_integrable (fun x hx => by
      have := h.strain_tent hb0 (η := x) (by linarith)
      linarith) (fun x hx => neg_le_of_abs_le (hB x hx))
    (fun s hs => by
      unfold affBond
      rw [if_neg (by simp only [mem_Ici, not_le]; exact hs)]
      linarith)
    (fun s hs hs' => by
      unfold affBond
      rw [if_pos (by simp only [mem_Ici]; exact hs.le)]
      have := hwin s hs hs'
      linarith) η hη
  have e1 : ((b - k₁) * ε - (k - k₁) * d + (k - k₁) * d) / (b - k₁) = ε := by
    field_simp; ring
  have e2 : (b - k₁) * ε - (k - k₁) * d + (k - k₁) * d / 2 + P / 2
      = (b - k₁) * ε - (k - k₁) * d / 2 + P / 2 := by ring
  rw [e1, e2] at key
  exact key

/-- The far-wake strain from the energy balance. -/
theorem AffSol.eps_sq (h : AffSol k k₁ kp b ηs d ε E U U1) (hb : b ≠ 0) :
    (b - k₁) * ε ^ 2
      = (k - k₁) * (d ^ 2 - (U (ηs + 1) - U ηs - d) ^ 2) - kp * U 0 ^ 2 := by
  have := h.energy_eq hb
  linarith

/-- **The far-wake strain is the positive root**: if `ε² ≥ s²`, the switch bond is stretched
and the window force is below `(k - k₁) d + 2 (b - k₁) s`, then `ε ≥ s`. -/
theorem AffSol.eps_ge (h : AffSol k k₁ kp b ηs d ε E U U1) (hk : 0 ≤ k₁) (hb : k₁ < b)
    (hηs : ηs ≤ -1) {P s : ℝ} (hs : 0 ≤ s) (hε : s ^ 2 ≤ ε ^ 2)
    (hwin : ∀ t, ηs < t → t < ηs + 1 → k * (U (t + 1) - U t) ≤ P)
    (hP : P < (k - k₁) * d + 2 * (b - k₁) * s) (hpos : 0 < U (ηs + 1) - U ηs) : s ≤ ε := by
  by_contra hcon
  have hlt : ε < s := not_le.mp hcon
  have hneg : ε ≤ -s := by
    by_contra h2
    have h3 : -s < ε := not_le.mp h2
    have : ε ^ 2 < s ^ 2 := by nlinarith
    linarith
  have key := h.wake_strain_le_eps hk hb hηs hwin (η := ηs) le_rfl
  have hb2 : 0 < b - k₁ / 2 := by linarith
  have hb1 : 0 < b - k₁ := by linarith
  have hnum : (b - k₁) * ε - (k - k₁) * d / 2 + P / 2 < 0 := by
    have := mul_le_mul_of_nonneg_left hneg hb1.le
    nlinarith
  have h2 : ((b - k₁) * ε - (k - k₁) * d / 2 + P / 2) / (b - k₁ / 2) < 0 :=
    div_neg_of_neg_of_pos hnum hb2
  have h1 : ε ≤ 0 := by linarith
  have := max_le h1 h2.le
  linarith

end LatticeFracture

/-
Specification of the shift table and of the projection table: their actions on a state.
-/
import LatticeFracture.Period.Contract

namespace LatticeFracture.Cert

theorem shiftEntry_zero (q : ℤ) : shiftEntry 0 q = if q = 0 then 5 else 0 := by simp [shiftEntry]

theorem shiftEntry_idx (n c q : ℤ) (hc : c = 0 ∨ c = 1) :
    shiftEntry (idxOf n c) q = if q = idxOf (n + 1) c then 3 else 0 := by
  unfold shiftEntry
  rw [if_neg (idxOf_ne_zero n c hc), atomOf_idxOf n c hc, compOf_idxOf n c hc]

theorem abs_shiftEntry (p q : ℤ) : |shiftEntry p q| ≤ 5 := by
  unfold shiftEntry; split_ifs <;> simp

theorem shiftEntry_supp (p q : ℤ) (h : ¬(p + 0 ≤ q ∧ q < p + 0 + (4 : ℕ))) :
    shiftEntry p q = 0 := by
  rcases idx_cases p with rfl | ⟨n, c, hc, rfl⟩
  · rw [shiftEntry_zero, if_neg]; intro hq; apply h; subst hq; simp
  · rw [shiftEntry_idx n c q hc, if_neg]
    intro hq; apply h; subst hq
    unfold idxOf; rcases hc with rfl | rfl <;> split_ifs <;> omega

theorem shiftEntry_shift (p q : ℤ) (hp : p < -8 ∨ 6 ≤ p) :
    shiftEntry (p + 2) (q + 2) = shiftEntry p q := by
  rcases idx_cases p with rfl | ⟨n, c, hc, rfl⟩
  · omega
  · have hn : n ≤ -5 ∨ 2 ≤ n := by
      unfold idxOf at hp; rcases hc with rfl | rfl <;> split_ifs at hp <;> omega
    have e : idxOf n c + 2 = idxOf (n + 1) c := by
      unfold idxOf; split_ifs <;> omega
    rw [e, shiftEntry_idx _ _ _ hc, shiftEntry_idx _ _ _ hc]
    unfold idxOf; split_ifs <;> omega

theorem shiftTab_get (B : ℕ) (hB : 5 < B) (p q : ℤ) :
    (shiftTab B).get p q = shiftEntry p q := by
  unfold shiftTab
  apply Tab.get_ofFn
  · norm_num
  · intro p q
    have := abs_shiftEntry p q
    have hB' : (5 : ℤ) < B := by exact_mod_cast hB
    omega
  · exact shiftEntry_supp
  · intro p hp q; exact shiftEntry_shift p q (Or.inl hp)
  · intro p hp q; exact shiftEntry_shift p q (Or.inr (by push_cast at hp; omega))

theorem projTab_get (B : ℕ) (hB : 1 < B) (p q : ℤ) :
    (projTab B).get p q = projEntry p q := by
  unfold projTab
  apply Tab.get_ofFn
  · norm_num
  · intro p q
    have hB' : (1 : ℤ) < B := by exact_mod_cast hB
    unfold projEntry; split_ifs <;> simp <;> omega
  · intro p q h
    unfold projEntry; rw [if_neg]; rintro ⟨rfl, -⟩; apply h; simp
  · intro p hp q
    unfold projEntry
    by_cases h : p = q
    · subst h; rw [if_pos ⟨rfl, by omega⟩, if_pos ⟨rfl, by omega⟩]
    · rw [if_neg (by omega), if_neg (by tauto)]
  · intro p hp q
    push_cast at hp
    unfold projEntry
    by_cases h : p = q
    · subst h; rw [if_pos ⟨rfl, by omega⟩, if_pos ⟨rfl, by omega⟩]
    · rw [if_neg (by omega), if_neg (by tauto)]

end LatticeFracture.Cert

namespace LatticeFracture.Period

open LatticeFracture.Cert

variable {B : ℕ}

theorem shift_apply (hB : 5 < B) (x : E) (p : ℤ) :
    shiftOp B x p
      = ∑ j ∈ Finset.range 4, ((shiftEntry p (p + j) : ℤ) : ℝ) / 5 * x (p + j) := by
  simp only [shiftOp, op, KOp_apply, kact, sem, show (shiftTab B).len = 4 from rfl,
    show (shiftTab B).off = 0 from rfl, shiftTab_get B hB]
  norm_num

/-- The shift keeps the constant coordinate. -/
theorem shift_apply_zero (hB : 5 < B) (x : E) : shiftOp B x 0 = x 0 := by
  rw [shift_apply hB]
  simp only [shiftEntry_zero]
  have := sum_delta 5 0 0 4 5 x (fun _ => by norm_num)
  simp only [zero_add] at this ⊢
  rw [this]; norm_num

/-- The shift moves atom `n + 1` to atom `n` with the weight `3/5`. -/
theorem shift_apply_idx (hB : 5 < B) (x : E) (n c : ℤ) (hc : c = 0 ∨ c = 1) :
    shiftOp B x (idxOf n c) = 3 / 5 * x (idxOf (n + 1) c) := by
  rw [shift_apply hB]
  simp only [shiftEntry_idx _ _ _ hc]
  rw [sum_delta 3 (idxOf (n + 1) c) (idxOf n c) 4 5 x
    (fun _ => by unfold idxOf; rcases hc with rfl | rfl <;> split_ifs <;> omega)]
  norm_num

/-- The projection removes the constant coordinate. -/
theorem proj_apply (hB : 1 < B) (x : E) (p : ℤ) :
    projOp B x p = if p = 0 then 0 else x p := by
  simp only [projOp, op, KOp_apply, kact, sem, show (projTab B).len = 1 from rfl,
    show (projTab B).off = 0 from rfl, projTab_get B hB, Finset.sum_range_one]
  unfold projEntry
  split_ifs with h1 h2 h2
  · exact absurd h1.2 (by simp [h2])
  · simp
  · simp
  · exfalso; apply h1; exact ⟨by simp, h2⟩

end LatticeFracture.Period

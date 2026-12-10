/-
Specification of the generator table: its entries, and its action on a state, which is the
right-hand side of the lattice equations of motion in weighted coordinates.
-/
import LatticeFracture.Period.FlowSound

namespace LatticeFracture.Cert

theorem idxOf_ne_zero (n c : ℤ) (hc : c = 0 ∨ c = 1) : idxOf n c ≠ 0 := by
  unfold idxOf; split_ifs <;> omega

theorem atomOf_idxOf (n c : ℤ) (hc : c = 0 ∨ c = 1) : atomOf (idxOf n c) = n := by
  unfold idxOf atomOf; split_ifs <;> omega

theorem compOf_idxOf (n c : ℤ) (hc : c = 0 ∨ c = 1) : compOf (idxOf n c) = c := by
  unfold idxOf compOf; split_ifs <;> omega

theorem idx_cases (p : ℤ) : p = 0 ∨ ∃ n c, (c = 0 ∨ c = 1) ∧ p = idxOf n c := by
  by_cases h : p = 0
  · exact Or.inl h
  · refine Or.inr ⟨atomOf p, compOf p, ?_, ?_⟩
    · unfold compOf; split_ifs <;> omega
    · unfold idxOf atomOf compOf; split_ifs <;> omega

theorem genEntry_zero (ns q : ℤ) : genEntry ns 0 q = 0 := by simp [genEntry]

theorem genEntry_u (ns n q : ℤ) :
    genEntry ns (idxOf n 0) q = if q = idxOf n 1 then 300 else 0 := by
  unfold genEntry
  simp only [atomOf_idxOf n 0 (Or.inl rfl), compOf_idxOf n 0 (Or.inl rfl)]
  rw [if_neg (idxOf_ne_zero n 0 (Or.inl rfl))]
  simp

/-- The four terms of the acceleration row. -/
def cR (ns n : ℤ) : ℤ := if ns ≤ n then 180 else 45
def cD (ns n : ℤ) : ℤ :=
  -((if ns ≤ n then 300 else 75) + (if ns ≤ n - 1 then 300 else 75) + (if 1 ≤ n then 30 else 0))
def cL (ns n : ℤ) : ℤ := if ns ≤ n - 1 then 500 else 125
def cO (ns n : ℤ) : ℤ := if n = ns then (if ns = -2 then -81 else if ns = -1 then -135 else if ns = 0 then -225 else 0) else 0
def gR (ns n q : ℤ) : ℤ := if q = idxOf (n + 1) 0 then cR ns n else 0
def gD (ns n q : ℤ) : ℤ := if q = idxOf n 0 then cD ns n else 0
def gL (ns n q : ℤ) : ℤ := if q = idxOf (n - 1) 0 then cL ns n else 0
def gO (ns n q : ℤ) : ℤ := if q = 0 then cO ns n else 0

theorem genEntry_v (ns n q : ℤ) :
    genEntry ns (idxOf n 1) q = gR ns n q + gD ns n q + gL ns n q + gO ns n q := by
  unfold genEntry gR gD gL gO cR cD cL cO
  simp only [atomOf_idxOf n 1 (Or.inr rfl), compOf_idxOf n 1 (Or.inr rfl)]
  rw [if_neg (idxOf_ne_zero n 1 (Or.inr rfl))]
  simp only [one_ne_zero, if_false]
  congr 1
  split_ifs <;> first | rfl | omega

theorem abs_gR (ns n q : ℤ) : |gR ns n q| ≤ 180 := by
  unfold gR cR; split_ifs <;> simp
theorem abs_gD (ns n q : ℤ) : |gD ns n q| ≤ 630 := by
  unfold gD cD; split_ifs <;> simp
theorem abs_gL (ns n q : ℤ) : |gL ns n q| ≤ 500 := by
  unfold gL cL; split_ifs <;> simp
theorem abs_gO (ns n q : ℤ) : |gO ns n q| ≤ 225 := by
  unfold gO cO; split_ifs <;> simp

theorem abs_genEntry (ns p q : ℤ) : |genEntry ns p q| ≤ 1535 := by
  rcases idx_cases p with rfl | ⟨n, c, rfl | rfl, rfl⟩
  · simp [genEntry_zero]
  · rw [genEntry_u]; split_ifs <;> simp
  · rw [genEntry_v]
    have h1 := abs_gR ns n q
    have h2 := abs_gD ns n q
    have h3 := abs_gL ns n q
    have h4 := abs_gO ns n q
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem genEntry_supp (ns : ℤ) (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (p q : ℤ)
    (h : ¬(p + -4 ≤ q ∧ q < p + -4 + (8 : ℕ))) : genEntry ns p q = 0 := by
  rcases idx_cases p with rfl | ⟨n, c, rfl | rfl, rfl⟩
  · simp [genEntry_zero]
  · rw [genEntry_u, if_neg]
    intro hq; apply h; subst hq
    unfold idxOf; split_ifs <;> omega
  · rw [genEntry_v]
    have e1 : gR ns n q = 0 := by
      unfold gR; rw [if_neg]
      intro hq; apply h; subst hq
      unfold idxOf; split_ifs <;> omega
    have e2 : gD ns n q = 0 := by
      unfold gD; rw [if_neg]
      intro hq; apply h; subst hq
      unfold idxOf; split_ifs <;> omega
    have e3 : gL ns n q = 0 := by
      unfold gL; rw [if_neg]
      intro hq; apply h; subst hq
      unfold idxOf; split_ifs <;> omega
    have e4 : gO ns n q = 0 := by
      unfold gO cO
      by_cases hq : q = 0
      · rw [if_pos hq]
        by_cases hn : n = ns
        · exfalso; apply h; subst hq hn
          rcases hns with rfl | rfl | rfl <;> simp [idxOf]
        · rw [if_neg hn]
      · rw [if_neg hq]
    rw [e1, e2, e3, e4]; rfl

set_option maxHeartbeats 2000000 in
theorem genEntry_shift (ns : ℤ) (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (p q : ℤ) (hp : p < -10 ∨ 8 ≤ p) :
    genEntry ns (p + 2) (q + 2) = genEntry ns p q := by
  rcases idx_cases p with rfl | ⟨n, c, hc, rfl⟩
  · omega
  · have hn : n ≤ -6 ∨ 3 ≤ n := by
      unfold idxOf at hp; split_ifs at hp <;> omega
    have e : idxOf n c + 2 = idxOf (n + 1) c := by
      unfold idxOf; split_ifs <;> omega
    rw [e]
    rcases hc with rfl | rfl
    · rw [genEntry_u, genEntry_u]
      unfold idxOf; split_ifs <;> omega
    · rw [genEntry_v, genEntry_v]
      have e1 : gR ns (n + 1) (q + 2) = gR ns n q := by
        unfold gR cR idxOf; rcases hns with rfl | rfl | rfl <;> split_ifs <;> omega
      have e2 : gD ns (n + 1) (q + 2) = gD ns n q := by
        unfold gD cD idxOf; rcases hns with rfl | rfl | rfl <;> split_ifs <;> omega
      have e3 : gL ns (n + 1) (q + 2) = gL ns n q := by
        unfold gL cL idxOf; rcases hns with rfl | rfl | rfl <;> split_ifs <;> omega
      have e4 : gO ns (n + 1) (q + 2) = gO ns n q := by
        have h1 : cO ns (n + 1) = 0 := by
          unfold cO; rw [if_neg (by rcases hns with rfl | rfl | rfl <;> omega)]
        have h2 : cO ns n = 0 := by
          unfold cO; rw [if_neg (by rcases hns with rfl | rfl | rfl <;> omega)]
        unfold gO; rw [h1, h2]; simp
      rw [e1, e2, e3, e4]

/-- **Entries of the generator table.** -/
theorem genTab_get (B : ℕ) (hB : 1535 < B) (ns : ℤ) (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (p q : ℤ) :
    (genTab B ns).get p q = genEntry ns p q := by
  unfold genTab
  apply Tab.get_ofFn
  · norm_num
  · intro p q
    have := abs_genEntry ns p q
    have hB' : (1535 : ℤ) < B := by exact_mod_cast hB
    omega
  · exact genEntry_supp ns hns
  · intro p hp q; exact genEntry_shift ns hns p q (Or.inl hp)
  · intro p hp q; exact genEntry_shift ns hns p q (Or.inr (by push_cast at hp; omega))

end LatticeFracture.Cert

namespace LatticeFracture.Period

open LatticeFracture.Cert

theorem sum_delta (c q₀ s : ℤ) (len : ℕ) (g : ℝ) (x : ℤ → ℝ)
    (h : c ≠ 0 → s ≤ q₀ ∧ q₀ < s + len) :
    ∑ j ∈ Finset.range len, (((if s + (j : ℤ) = q₀ then c else 0 : ℤ) : ℝ)) / g * x (s + j)
      = (c : ℝ) / g * x q₀ := by
  by_cases hc : c = 0
  · subst hc; simp
  · obtain ⟨h1, h2⟩ := h hc
    obtain ⟨j₀, rfl⟩ : ∃ j₀ : ℕ, q₀ = s + j₀ := ⟨(q₀ - s).toNat, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      rw [if_neg (by omega)]; simp
    · intro hj
      exact absurd (Finset.mem_range.mpr (by omega)) hj

variable {B : ℕ} {ns : ℤ}

theorem gen_apply (hB : 1535 < B) (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (x : E) (p : ℤ) :
    op (genTab B ns) 300 x p
      = ∑ j ∈ Finset.range 8, ((genEntry ns p (p + -4 + j) : ℤ) : ℝ) / 300 * x (p + -4 + j) := by
  simp only [op, KOp_apply, kact, sem, show (genTab B ns).len = 8 from rfl,
    show (genTab B ns).off = -4 from rfl, genTab_get B hB ns hns]
  norm_num

/-- The constant coordinate does not move. -/
theorem gen_apply_zero (hB : 1535 < B) (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (x : E) :
    op (genTab B ns) 300 x 0 = 0 := by
  rw [gen_apply hB hns]
  simp [genEntry_zero]

/-- Displacement rows: the derivative of the weighted displacement is the weighted velocity. -/
theorem gen_apply_u (hB : 1535 < B) (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (x : E) (n : ℤ) :
    op (genTab B ns) 300 x (idxOf n 0) = x (idxOf n 1) := by
  rw [gen_apply hB hns]
  simp only [genEntry_u]
  rw [sum_delta 300 (idxOf n 1) (idxOf n 0 + -4) 8 300 x
    (fun _ => by unfold idxOf; split_ifs <;> omega)]
  norm_num

/-- Velocity rows: the weighted lattice force. -/
theorem gen_apply_v (hB : 1535 < B) (hns : ns = -2 ∨ ns = -1 ∨ ns = 0) (x : E) (n : ℤ) :
    op (genTab B ns) 300 x (idxOf n 1)
      = (cR ns n : ℝ) / 300 * x (idxOf (n + 1) 0) + (cD ns n : ℝ) / 300 * x (idxOf n 0)
        + (cL ns n : ℝ) / 300 * x (idxOf (n - 1) 0) + (cO ns n : ℝ) / 300 * x 0 := by
  rw [gen_apply hB hns]
  simp only [genEntry_v, Int.cast_add, add_div, add_mul, Finset.sum_add_distrib]
  unfold gR gD gL gO
  rw [sum_delta (cR ns n) (idxOf (n + 1) 0) (idxOf n 1 + -4) 8 300 x
      (fun _ => by unfold idxOf; split_ifs <;> omega),
    sum_delta (cD ns n) (idxOf n 0) (idxOf n 1 + -4) 8 300 x
      (fun _ => by unfold idxOf; split_ifs <;> omega),
    sum_delta (cL ns n) (idxOf (n - 1) 0) (idxOf n 1 + -4) 8 300 x
      (fun _ => by unfold idxOf; split_ifs <;> omega),
    sum_delta (cO ns n) 0 (idxOf n 1 + -4) 8 300 x (fun h => by
      have : n = ns := by
        by_contra hne; apply h; unfold cO; rw [if_neg hne]
      subst this
      rcases hns with rfl | rfl | rfl <;> simp [idxOf])]

end LatticeFracture.Period

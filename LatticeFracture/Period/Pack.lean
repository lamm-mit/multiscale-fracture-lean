/-
Packed integer rows for kernel-checked table arithmetic (computer-assisted part of the
supersonic crack proof).  A row of natural numbers is stored as one number in base `B`;
a product of a row with a block of rows is then a handful of big multiplications
(Kronecker substitution), which the Lean kernel evaluates with GMP.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace LatticeFracture.Cert

/-- Digit `m` of `n` in base `B`. -/
def dig (B n m : ℕ) : ℕ := n / B ^ m % B

/-- Value of a digit list in base `B`. -/
def pkN (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => x + B * pkN B l

/-- The first `k` digits of `n` in base `B`. -/
def dgN (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => (n % B) :: dgN B k (n / B)

theorem dig_pkN (B : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < B) (m : ℕ) :
    dig B (pkN B l) m = l.getD m 0 := by
  induction l generalizing m with
  | nil => simp [dig, pkN]
  | cons x l ih =>
    have hx : x < B := h x (by simp)
    have hB : 0 < B := by omega
    cases m with
    | zero => simp [dig, pkN, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ m =>
      have := ih (fun y hy => h y (by simp [hy])) m
      simp only [List.getD_cons_succ]
      rw [← this]
      unfold dig
      simp only [pkN]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt hx, zero_add]

theorem length_dgN (B k n : ℕ) : (dgN B k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [dgN, ih]

theorem getD_dgN (B : ℕ) {k m : ℕ} (n : ℕ) (hm : m < k) : (dgN B k n).getD m 0 = dig B n m := by
  induction k generalizing n m with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => simp [dgN, dig]
    | succ m =>
      simp only [dgN, List.getD_cons_succ]
      rw [ih (n / B) (by omega)]
      unfold dig
      rw [pow_succ', Nat.div_div_eq_div_mul]

theorem mem_dgN_lt {B : ℕ} (hB : 0 < B) (k n x : ℕ) (hx : x ∈ dgN B k n) : x < B := by
  induction k generalizing n with
  | zero => simp [dgN] at hx
  | succ k ih =>
    simp only [dgN, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ hB
    · exact ih _ hx

theorem pkN_dgN {B : ℕ} (hB : 0 < B) (k n : ℕ) (h : n < B ^ k) : pkN B (dgN B k n) = n := by
  induction k generalizing n with
  | zero => simp at h; simp [dgN, pkN, h]
  | succ k ih =>
    simp only [dgN, pkN]
    rw [ih (n / B) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at h))]
    exact Nat.mod_add_div n B

theorem dig_lt {B : ℕ} (hB : 0 < B) (n m : ℕ) : dig B n m < B := Nat.mod_lt _ hB

/-- Entrywise sum of two lists (the longer one determines the length). -/
def addL : List ℕ → List ℕ → List ℕ
  | [], l => l
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

theorem getD_addL (u v : List ℕ) (m : ℕ) : (addL u v).getD m 0 = u.getD m 0 + v.getD m 0 := by
  induction u generalizing v m with
  | nil => simp [addL]
  | cons x xs ih =>
    cases v with
    | nil => simp [addL]
    | cons y ys =>
      cases m with
      | zero => simp [addL]
      | succ m => simpa [addL] using ih ys m

theorem pkN_addL (B : ℕ) (u v : List ℕ) : pkN B (addL u v) = pkN B u + pkN B v := by
  induction u generalizing v with
  | nil => simp [addL, pkN]
  | cons x xs ih =>
    cases v with
    | nil => simp [addL, pkN]
    | cons y ys => simp only [addL, pkN, ih]; ring

theorem pkN_map_mul (B x : ℕ) (b : List ℕ) : pkN B (b.map (x * ·)) = x * pkN B b := by
  induction b with
  | nil => simp [pkN]
  | cons y ys ih => simp only [List.map_cons, pkN, ih]; ring

theorem getD_map_mul (x : ℕ) (b : List ℕ) (m : ℕ) :
    (b.map (x * ·)).getD m 0 = x * b.getD m 0 := by
  induction b generalizing m with
  | nil => simp
  | cons y ys ih =>
    cases m with
    | zero => simp
    | succ m => simpa using ih m

/-- Row `a` times the block of rows `bs` (row `j` of the block shifted by `j`). -/
def convN : List ℕ → List (List ℕ) → List ℕ
  | x :: a, b :: bs => addL (b.map (x * ·)) (0 :: convN a bs)
  | [], _ => []
  | _ :: _, [] => []

/-- The same product on packed rows. -/
def horN (B : ℕ) : List ℕ → List ℕ → ℕ
  | x :: a, r :: rs => x * r + B * horN B a rs
  | [], _ => 0
  | _ :: _, [] => 0

theorem horN_eq (B : ℕ) (a : List ℕ) (bs : List (List ℕ)) :
    horN B a (bs.map (pkN B)) = pkN B (convN a bs) := by
  induction a generalizing bs with
  | nil => simp [horN, convN, pkN]
  | cons x a ih =>
    cases bs with
    | nil => simp [horN, convN, pkN]
    | cons b bs =>
      simp only [List.map_cons, horN, convN, pkN_addL, pkN_map_mul, pkN, ih, zero_add]

theorem getD_convN (a : List ℕ) (bs : List (List ℕ)) (m : ℕ) :
    (convN a bs).getD m 0
      = ∑ j ∈ Finset.range (m + 1), a.getD j 0 * (bs.getD j []).getD (m - j) 0 := by
  induction a generalizing bs m with
  | nil => simp [convN]
  | cons x a ih =>
    cases bs with
    | nil => simp [convN]
    | cons b bs =>
      simp only [convN, getD_addL]
      have hmap : (b.map (x * ·)).getD m 0 = x * b.getD m 0 := getD_map_mul x b m
      rw [hmap, Finset.sum_range_succ']
      cases m with
      | zero => simp
      | succ m =>
        simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.sub_zero, Nat.succ_sub_succ]
        rw [ih bs m, add_comm]

theorem getD_convN_le (a : List ℕ) (bs : List (List ℕ)) (Ma Mb : ℕ)
    (ha : ∀ x ∈ a, x ≤ Ma) (hb : ∀ b ∈ bs, ∀ y ∈ b, y ≤ Mb) (m : ℕ) :
    (convN a bs).getD m 0 ≤ a.length * (Ma * Mb) := by
  induction a generalizing bs m with
  | nil => simp [convN]
  | cons x a ih =>
    cases bs with
    | nil => simp [convN]
    | cons b bs =>
      simp only [convN, getD_addL]
      have hmap : (b.map (x * ·)).getD m 0 = x * b.getD m 0 := getD_map_mul x b m
      have hbm : b.getD m 0 ≤ Mb := by
        rw [List.getD_eq_getElem?_getD]
        cases h : b[m]? with
        | none => simp
        | some y => simpa using hb b (by simp) y (List.mem_of_getElem? h)
      have h1 : x * b.getD m 0 ≤ Ma * Mb := Nat.mul_le_mul (ha x (by simp)) hbm
      have h2 : (0 :: convN a bs).getD m 0 ≤ a.length * (Ma * Mb) := by
        cases m with
        | zero => simp
        | succ m =>
          simpa using ih bs (fun y hy => ha y (by simp [hy])) (fun c hc => hb c (by simp [hc])) m
      rw [hmap]
      simp only [List.length_cons]
      calc x * b.getD m 0 + (0 :: convN a bs).getD m 0 ≤ Ma * Mb + a.length * (Ma * Mb) :=
            add_le_add h1 h2
        _ = (a.length + 1) * (Ma * Mb) := by ring

end LatticeFracture.Cert

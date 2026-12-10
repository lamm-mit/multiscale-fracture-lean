/-
Integer tables with translation-invariant ends: banded kernels on ℤ whose rows are given by a
finite list and repeat with period 2 below and above it.  Products are computed on packed rows
and proved to be the kernel product.
-/
import LatticeFracture.Period.Pack
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs

namespace LatticeFracture.Cert

/-- Entry `m` of a packed signed row (positive part, negative part), zero beyond `len`. -/
def rowZg (B len : ℕ) (r : ℕ × ℕ) (m : ℕ) : ℤ :=
  if m < len then (dig B r.1 m : ℤ) - dig B r.2 m else 0

theorem getD_dgN' (B k n m : ℕ) : (dgN B k n).getD m 0 = if m < k then dig B n m else 0 := by
  split_ifs with h
  · exact getD_dgN B n h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_dgN]; omega)]; rfl

theorem dig_zero (B m : ℕ) : dig B 0 m = 0 := by simp [dig]

theorem getD_map_dgN (B lb : ℕ) (f : ℕ × ℕ → ℕ) (hf : f (0, 0) = 0) (bs : List (ℕ × ℕ)) (j i : ℕ) :
    ((bs.map fun r => dgN B lb (f r)).getD j []).getD i 0
      = if i < lb then dig B (f (bs.getD j (0, 0))) i else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : bs[j]? with
  | none => simp [hf, dig_zero]
  | some r => simpa [List.getD_eq_getElem?_getD] using getD_dgN' B lb (f r) i

/-- Paired Horner product: `(Σ a_j B^j r_j.1, Σ a_j B^j r_j.2)`. -/
def horN2 (B : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ × ℕ
  | x :: a, r :: rs => let h := horN2 B a rs; (x * r.1 + B * h.1, x * r.2 + B * h.2)
  | [], _ => (0, 0)
  | _ :: _, [] => (0, 0)

theorem horN2_fst (B : ℕ) (a : List ℕ) (rs : List (ℕ × ℕ)) :
    (horN2 B a rs).1 = horN B a (rs.map Prod.fst) := by
  induction a generalizing rs with
  | nil => simp [horN2, horN]
  | cons x a ih => cases rs with
    | nil => simp [horN2, horN]
    | cons r rs => simp [horN2, horN, ih]

theorem horN2_snd (B : ℕ) (a : List ℕ) (rs : List (ℕ × ℕ)) :
    (horN2 B a rs).2 = horN B a (rs.map Prod.snd) := by
  induction a generalizing rs with
  | nil => simp [horN2, horN]
  | cons x a ih => cases rs with
    | nil => simp [horN2, horN]
    | cons r rs => simp [horN2, horN, ih]

/-- Signed packed row `a` (with `la` entries) times a block of signed packed rows. -/
def rowMul (B la : ℕ) (a : ℕ × ℕ) (bs : List (ℕ × ℕ)) : ℕ × ℕ :=
  let u := horN2 B (dgN B la a.1) bs
  let v := horN2 B (dgN B la a.2) bs
  (u.1 + v.2, u.2 + v.1)

/-- Digits of a bitwise AND in a base that is a power of two. -/
theorem dig_and (b x y j : ℕ) :
    dig (2 ^ b) (x &&& y) j = dig (2 ^ b) x j &&& dig (2 ^ b) y j := by
  unfold dig
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem pkN_lt {B : ℕ} (hB : 0 < B) (l : List ℕ) (h : ∀ x ∈ l, x < B) :
    pkN B l < B ^ l.length := by
  induction l with
  | nil => simp [pkN]
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    simp only [pkN, List.length_cons, pow_succ]
    nlinarith

/-- Packed row of ones. -/
def rep (B len : ℕ) : ℕ := (B ^ len - 1) / (B - 1)

theorem pkN_replicate_one (m len : ℕ) :
    pkN (m + 1) (List.replicate len 1) * m = (m + 1) ^ len - 1 := by
  induction len with
  | zero => simp [pkN]
  | succ n ih =>
    simp only [List.replicate_succ, pkN]
    have h1 : 1 ≤ (m + 1) ^ n := Nat.one_le_pow _ _ (by omega)
    have : (1 + (m + 1) * pkN (m + 1) (List.replicate n 1)) * m
        = m + (m + 1) * (pkN (m + 1) (List.replicate n 1) * m) := by ring
    rw [this, ih, pow_succ]
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h1
    rw [hq, Nat.add_sub_cancel_left]
    have e : (1 + q) * (m + 1) = (m + (m + 1) * q) + 1 := by ring
    rw [e, Nat.add_sub_cancel]

theorem mul_rep {B : ℕ} (hB : 1 < B) (len M : ℕ) :
    M * rep B len = pkN B (List.replicate len M) := by
  obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, by omega⟩
  have h := pkN_replicate_one m len
  have hr : rep (m + 1) len = pkN (m + 1) (List.replicate len 1) := by
    unfold rep
    rw [Nat.add_sub_cancel, ← h]
    exact Nat.mul_div_cancel _ (by omega)
  rw [hr, ← pkN_map_mul]
  simp

/-- Size check by a mask: `B` is a power of two and both parts of `r` are bitwise below the
row with all digits `M`.  Then all digits are at most `M` and there are at most `len` of them. -/
def rowOK (B len M : ℕ) (r : ℕ × ℕ) : Bool :=
  decide (B = 2 ^ B.log2) && decide (M < B) && decide (1 < B) && (r.1 &&& M * rep B len == r.1)
    && (r.2 &&& M * rep B len == r.2)

private theorem mask_spec {b len M x : ℕ} (hM : M < 2 ^ b)
    (h : x &&& pkN (2 ^ b) (List.replicate len M) = x) :
    (∀ z ∈ dgN (2 ^ b) len x, z ≤ M) ∧ x < (2 ^ b) ^ len := by
  have hB : 0 < 2 ^ b := by positivity
  have hrep : ∀ z ∈ List.replicate len M, z < 2 ^ b := by
    intro z hz; rw [List.eq_of_mem_replicate hz]; exact hM
  constructor
  · intro z hz
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [length_dgN] at hm
    have e : (dgN (2 ^ b) len x)[m] = (dgN (2 ^ b) len x).getD m 0 := by
      simp [List.getD_eq_getElem?_getD, hm, length_dgN]
    rw [e, getD_dgN _ x hm, ← h, dig_and, dig_pkN _ _ hrep]
    refine le_trans Nat.and_le_right ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hm]
  · have h1 : x ≤ pkN (2 ^ b) (List.replicate len M) := by
      rw [← h]; exact Nat.and_le_right
    have h2 := pkN_lt hB _ hrep
    rw [List.length_replicate] at h2
    omega

theorem rowOK_spec {B len M : ℕ} {r : ℕ × ℕ} (h : rowOK B len M r = true) :
    (∀ x ∈ dgN B len r.1, x ≤ M) ∧ (∀ x ∈ dgN B len r.2, x ≤ M) ∧ r.1 < B ^ len ∧ r.2 < B ^ len := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hB, hM⟩, hB1⟩, h1⟩, h2⟩ := h
  rw [mul_rep hB1] at h1 h2
  rw [hB] at hM h1 h2 ⊢
  have a1 := mask_spec hM h1
  have a2 := mask_spec hM h2
  exact ⟨a1.1, a2.1, a1.2, a2.2⟩

private theorem mem_getD {l : List ℕ} {x : ℕ} (hx : x ∈ l) : ∃ m, l.getD m 0 = x := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨m, by simp [List.getD_eq_getElem?_getD, hm]⟩

private theorem horN_dgN {B lb : ℕ} (hB : 0 < B) (f : ℕ × ℕ → ℕ) (ap : List ℕ) (bs : List (ℕ × ℕ))
    (hb : ∀ r ∈ bs, f r < B ^ lb) :
    horN B ap (bs.map f) = pkN B (convN ap (bs.map fun r => dgN B lb (f r))) := by
  rw [← horN_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  exact (pkN_dgN hB lb (f r) (hb r hr)).symm

private theorem dig_conv {B la lb Ma Mb : ℕ} (hB : la * (Ma * Mb) * 2 < B) (f g : ℕ × ℕ → ℕ)
    (hf : f (0, 0) = 0) (hg : g (0, 0) = 0)
    (x y : ℕ) (bs : List (ℕ × ℕ))
    (hx : ∀ z ∈ dgN B la x, z ≤ Ma) (hy : ∀ z ∈ dgN B la y, z ≤ Ma)
    (hbf : ∀ r ∈ bs, (∀ z ∈ dgN B lb (f r), z ≤ Mb) ∧ f r < B ^ lb)
    (hbg : ∀ r ∈ bs, (∀ z ∈ dgN B lb (g r), z ≤ Mb) ∧ g r < B ^ lb) (m : ℕ) :
    dig B (horN B (dgN B la x) (bs.map f) + horN B (dgN B la y) (bs.map g)) m
      = ∑ j ∈ Finset.range (m + 1),
          ((if j < la then dig B x j else 0) * (if m - j < lb then dig B (f (bs.getD j (0, 0))) (m - j) else 0)
          + (if j < la then dig B y j else 0) * (if m - j < lb then dig B (g (bs.getD j (0, 0))) (m - j) else 0)) := by
  have hB0 : 0 < B := by omega
  rw [horN_dgN hB0 f _ bs fun r hr => (hbf r hr).2, horN_dgN hB0 g _ bs fun r hr => (hbg r hr).2,
    ← pkN_addL, dig_pkN, getD_addL, getD_convN, getD_convN, ← Finset.sum_add_distrib]
  · apply Finset.sum_congr rfl
    intro j _
    rw [getD_dgN', getD_dgN', getD_map_dgN B lb f hf, getD_map_dgN B lb g hg]
  · intro z hz
    obtain ⟨i, rfl⟩ := mem_getD hz
    rw [getD_addL]
    have h1 := getD_convN_le (dgN B la x) (bs.map fun r => dgN B lb (f r)) Ma Mb hx
      (by intro b hb; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb; exact (hbf r hr).1) i
    have h2 := getD_convN_le (dgN B la y) (bs.map fun r => dgN B lb (g r)) Ma Mb hy
      (by intro b hb; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb; exact (hbg r hr).1) i
    rw [length_dgN] at h1 h2
    omega

theorem rowZ_rowMul {B la lb Ma Mb : ℕ} (hB : la * (Ma * Mb) * 2 < B) (a : ℕ × ℕ)
    (bs : List (ℕ × ℕ)) (ha : rowOK B la Ma a = true) (hb : ∀ r ∈ bs, rowOK B lb Mb r = true)
    (m : ℕ) :
    (dig B (rowMul B la a bs).1 m : ℤ) - dig B (rowMul B la a bs).2 m
      = ∑ j ∈ Finset.range (m + 1), rowZg B la a j * rowZg B lb (bs.getD j (0, 0)) (m - j) := by
  obtain ⟨ha1, ha2, -, -⟩ := rowOK_spec ha
  have hb' := fun r hr => rowOK_spec (hb r hr)
  have e1 := dig_conv hB Prod.fst Prod.snd rfl rfl a.1 a.2 bs ha1 ha2
    (fun r hr => ⟨(hb' r hr).1, (hb' r hr).2.2.1⟩) (fun r hr => ⟨(hb' r hr).2.1, (hb' r hr).2.2.2⟩) m
  have e2 := dig_conv hB Prod.snd Prod.fst rfl rfl a.1 a.2 bs ha1 ha2
    (fun r hr => ⟨(hb' r hr).2.1, (hb' r hr).2.2.2⟩) (fun r hr => ⟨(hb' r hr).1, (hb' r hr).2.2.1⟩) m
  simp only [rowMul, horN2_fst, horN2_snd]
  rw [e1, e2]
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold rowZg
  push_cast
  split_ifs <;> simp <;> ring

/-- A banded integer kernel on ℤ: rows `lo, lo+1, …` are tabulated (packed, `len` entries
starting at column `p + off`), rows below and above repeat with period 2. -/
structure Tab where
  B : ℕ
  len : ℕ
  off : ℤ
  lo : ℤ
  rows : List (ℕ × ℕ)
  deriving DecidableEq

namespace Tab

/-- Position in the table of the row used for index `p`. -/
def idx (T : Tab) (p : ℤ) : ℕ :=
  if p < T.lo then ((p - T.lo) % 2).toNat
  else if p < T.lo + T.rows.length then (p - T.lo).toNat
  else T.rows.length - 1 - ((p - (T.lo + T.rows.length - 1)) % 2).toNat

def row (T : Tab) (p : ℤ) : ℕ × ℕ := T.rows.getD (T.idx p) (0, 0)

/-- The kernel entry at `(p, q)`. -/
def get (T : Tab) (p q : ℤ) : ℤ :=
  if 0 ≤ q - p - T.off then rowZg T.B T.len (T.row p) (q - p - T.off).toNat else 0

theorem idx_lt (T : Tab) (h2 : 2 ≤ T.rows.length) (p : ℤ) : T.idx p < T.rows.length := by
  unfold idx; split_ifs <;> omega

theorem idx_below (T : Tab) (h2 : 2 ≤ T.rows.length) {p : ℤ} (hp : p < T.lo) :
    T.idx (p + 2) = T.idx p := by
  unfold idx; split_ifs <;> omega

theorem idx_above (T : Tab) (h2 : 2 ≤ T.rows.length) {p : ℤ}
    (hp : T.lo + T.rows.length ≤ p + 2) : T.idx (p + 2) = T.idx p := by
  unfold idx; split_ifs <;> omega

theorem idx_mid (T : Tab) {p : ℤ} (h1 : T.lo ≤ p) (h2 : p < T.lo + T.rows.length) :
    T.idx p = (p - T.lo).toNat := by
  unfold idx; split_ifs <;> omega

theorem get_below (T : Tab) (h2 : 2 ≤ T.rows.length) {p : ℤ} (hp : p < T.lo) (q : ℤ) :
    T.get (p + 2) (q + 2) = T.get p q := by
  unfold get row
  rw [T.idx_below h2 hp, show q + 2 - (p + 2) - T.off = q - p - T.off by ring]

theorem get_above (T : Tab) (h2 : 2 ≤ T.rows.length) {p : ℤ}
    (hp : T.lo + T.rows.length ≤ p + 2) (q : ℤ) : T.get (p + 2) (q + 2) = T.get p q := by
  unfold get row
  rw [T.idx_above h2 hp, show q + 2 - (p + 2) - T.off = q - p - T.off by ring]

/-- Size check: at least two rows, all digits at most `M`, no overflow. -/
def ok (T : Tab) (M : ℕ) : Bool := decide (2 ≤ T.rows.length) && T.rows.all (rowOK T.B T.len M)

theorem ok_len {T : Tab} {M : ℕ} (h : T.ok M = true) : 2 ≤ T.rows.length := by
  simp [ok] at h; exact h.1

theorem ok_row {T : Tab} {M : ℕ} (h : T.ok M = true) (p : ℤ) :
    rowOK T.B T.len M (T.row p) = true := by
  have h2 := ok_len h
  simp only [ok, Bool.and_eq_true, List.all_eq_true] at h
  apply h.2
  unfold row
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (T.idx_lt h2 p)]
  exact List.getElem_mem _

/-- Rows `lo, …, lo + n - 1` of the kernel. -/
def rowsFrom (T : Tab) (lo : ℤ) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun i : ℕ => T.row (lo + (i : ℤ))

theorem getD_rowsFrom (T : Tab) (lo : ℤ) {n i : ℕ} (hi : i < n) :
    (T.rowsFrom lo n).getD i (0, 0) = T.row (lo + (i : ℤ)) := by
  unfold rowsFrom
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem length_rowsFrom (T : Tab) (lo : ℤ) (n : ℕ) : (T.rowsFrom lo n).length = n := by
  simp [rowsFrom]

theorem mem_rowsFrom {T : Tab} {lo : ℤ} {n : ℕ} {r : ℕ × ℕ} (h : r ∈ T.rowsFrom lo n) :
    ∃ p, r = T.row p := by
  simp only [rowsFrom, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h
  exact ⟨_, rfl⟩

end Tab

/-- Each row of the first list times the block of the second list starting at the same place. -/
def mulRows (B la : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | a :: as, b :: bs => rowMul B la a (b :: bs) :: mulRows B la as bs
  | [], _ => []
  | _ :: _, [] => []

theorem length_mulRows (B la : ℕ) (as bs : List (ℕ × ℕ)) :
    (mulRows B la as bs).length = min as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [mulRows]
  | cons a as ih => cases bs with
    | nil => simp [mulRows]
    | cons b bs => simp [mulRows, ih]

theorem getD_mulRows (B la : ℕ) (as bs : List (ℕ × ℕ)) (i : ℕ) (ha : i < as.length)
    (hb : i < bs.length) :
    (mulRows B la as bs).getD i (0, 0) = rowMul B la (as.getD i (0, 0)) (bs.drop i) := by
  induction as generalizing bs i with
  | nil => simp at ha
  | cons a as ih => cases bs with
    | nil => simp at hb
    | cons b bs =>
      cases i with
      | zero => simp [mulRows]
      | succ i =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at ha hb
        simpa [mulRows] using ih bs i ha hb

namespace Tab

/-- Product kernel, tabulated on rows `lo, …, lo + n - 1`. -/
def mul (A C : Tab) (lo : ℤ) (n : ℕ) : Tab where
  B := A.B
  len := A.len + C.len - 1
  off := A.off + C.off
  lo := lo
  rows := mulRows A.B A.len (A.rowsFrom lo n) (C.rowsFrom (lo + A.off) (n + A.len))

/-- Side conditions under which `mul` is the kernel product. -/
def mulOK (A C : Tab) (lo : ℤ) (n Ma Mc : ℕ) : Bool :=
  A.ok Ma && C.ok Mc && decide (A.B = C.B) && decide (A.len * (Ma * Mc) * 2 < A.B) && decide (2 ≤ n)
    && decide (lo ≤ A.lo) && decide (lo + A.off + A.len ≤ C.lo + 1)
    && decide (A.lo + A.rows.length ≤ lo + n) && decide (C.lo + C.rows.length ≤ lo + n + A.off)

/-- Two kernels that agree on a window of rows and are 2-periodic outside it agree everywhere. -/
theorem ext_of_inv {F G : ℤ → ℤ → ℤ} (lo : ℤ) (n : ℕ) (hn : 2 ≤ n)
    (hFlo : ∀ p, p < lo → ∀ q, F (p + 2) (q + 2) = F p q)
    (hGlo : ∀ p, p < lo → ∀ q, G (p + 2) (q + 2) = G p q)
    (hFhi : ∀ p, lo + n ≤ p + 2 → ∀ q, F (p + 2) (q + 2) = F p q)
    (hGhi : ∀ p, lo + n ≤ p + 2 → ∀ q, G (p + 2) (q + 2) = G p q)
    (hwin : ∀ p, lo ≤ p → p < lo + n → ∀ q, F p q = G p q) : ∀ p q, F p q = G p q := by
  have down : ∀ k : ℕ, ∀ p, lo - 2 * k ≤ p → p < lo + n → ∀ q, F p q = G p q := by
    intro k
    induction k with
    | zero => intro p h1 h2 q; exact hwin p (by simpa using h1) h2 q
    | succ k ih =>
      intro p h1 h2 q
      by_cases hp : lo ≤ p
      · exact hwin p hp h2 q
      · have hp := not_le.mp hp
        rw [← hFlo p hp q, ← hGlo p hp q]
        exact ih (p + 2) (by push_cast at h1; linarith) (by omega) (q + 2)
  have up : ∀ k : ℕ, ∀ p, p < lo + n + 2 * k → ∀ q, F p q = G p q := by
    intro k
    induction k with
    | zero =>
      intro p h2 q
      exact down (lo - p).toNat p (by omega) (by simpa using h2) q
    | succ k ih =>
      intro p h2 q
      by_cases hp : p < lo + n
      · exact down (lo - p).toNat p (by omega) hp q
      · have hp := not_lt.mp hp
        have e1 := hFhi (p - 2) (by omega) (q - 2)
        have e2 := hGhi (p - 2) (by omega) (q - 2)
        rw [show p - 2 + 2 = p by ring, show q - 2 + 2 = q by ring] at e1 e2
        rw [e1, e2]
        exact ih (p - 2) (by push_cast at h2; linarith) (q - 2)
  intro p q
  exact up (p - lo).toNat p (by omega) q

theorem get_off (T : Tab) (p : ℤ) (j : ℕ) :
    T.get p (p + T.off + j) = rowZg T.B T.len (T.row p) j := by
  unfold get
  rw [show p + T.off + (j : ℤ) - p - T.off = (j : ℤ) by ring]
  simp

theorem rowZg_of_le {B len : ℕ} (r : ℕ × ℕ) {m : ℕ} (h : len ≤ m) : rowZg B len r m = 0 := by
  unfold rowZg; rw [if_neg (by omega)]

/-- **The table product is the kernel product.** -/
theorem get_mul {A C : Tab} {lo : ℤ} {n Ma Mc : ℕ} (h : mulOK A C lo n Ma Mc = true) (p q : ℤ) :
    (A.mul C lo n).get p q
      = ∑ j ∈ Finset.range A.len, A.get p (p + A.off + j) * C.get (p + A.off + j) q := by
  simp only [mulOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA, hC⟩, hB⟩, hBig⟩, hn⟩, hlo1⟩, hlo2⟩, hhi1⟩, hhi2⟩ := h
  have hA2 := ok_len hA
  have hC2 := ok_len hC
  have hlen : (A.mul C lo n).rows.length = n := by
    simp [mul, length_mulRows, length_rowsFrom]
  have hlo : (A.mul C lo n).lo = lo := rfl
  refine ext_of_inv (F := (A.mul C lo n).get)
    (G := fun p q => ∑ j ∈ Finset.range A.len, A.get p (p + A.off + j) * C.get (p + A.off + j) q)
    lo n hn ?_ ?_ ?_ ?_ ?_ p q
  · intro p hp q
    exact get_below _ (by rw [hlen]; exact hn) (by rw [hlo]; exact hp) q
  · intro p hp q
    apply Finset.sum_congr rfl
    intro j hj
    have hj := Finset.mem_range.mp hj
    rw [show p + 2 + A.off + (j : ℤ) = (p + A.off + j) + 2 by ring, A.get_below hA2 (by omega),
      C.get_below hC2 (by omega)]
  · intro p hp q
    exact get_above _ (by rw [hlen]; exact hn) (by rw [hlo, hlen]; exact hp) q
  · intro p hp q
    apply Finset.sum_congr rfl
    intro j hj
    rw [show p + 2 + A.off + (j : ℤ) = (p + A.off + j) + 2 by ring, A.get_above hA2 (by omega),
      C.get_above hC2 (by omega)]
  · intro p hp1 hp2 q
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, p = lo + i := ⟨(p - lo).toNat, by omega⟩
    have hi : i < n := by omega
    have hrow : (A.mul C lo n).row (lo + i)
        = rowMul A.B A.len (A.row (lo + i)) ((C.rowsFrom (lo + A.off) (n + A.len)).drop i) := by
      unfold row
      rw [idx_mid _ (by rw [hlo]; omega) (by rw [hlo, hlen]; omega), hlo,
        show (lo + (i : ℤ) - lo).toNat = i by simp]
      show (mulRows A.B A.len (A.rowsFrom lo n) (C.rowsFrom (lo + A.off) (n + A.len))).getD i (0, 0) = _
      rw [getD_mulRows _ _ _ _ i (by rw [length_rowsFrom]; exact hi)
        (by rw [length_rowsFrom]; omega), getD_rowsFrom _ _ hi]
      rfl
    have hdrop : ∀ j, j < A.len →
        ((C.rowsFrom (lo + A.off) (n + A.len)).drop i).getD j (0, 0) = C.row (lo + i + A.off + j) := by
      intro j hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
        getD_rowsFrom _ _ (by omega)]
      congr 1
      push_cast
      ring
    have hspec := fun m => rowZ_rowMul (lb := C.len) (Ma := Ma) (Mb := Mc) hBig (A.row (lo + i))
      ((C.rowsFrom (lo + A.off) (n + A.len)).drop i) (ok_row hA _)
      (by
        intro r hr
        obtain ⟨p', rfl⟩ := mem_rowsFrom (List.mem_of_mem_drop hr)
        rw [hB]
        exact ok_row hC p') m
    show (if 0 ≤ q - (lo + i) - (A.off + C.off) then
        rowZg A.B (A.len + C.len - 1) ((A.mul C lo n).row (lo + i))
          (q - (lo + i) - (A.off + C.off)).toNat else 0) = _
    simp only [get_off]
    have hCget : ∀ j : ℕ, C.get (lo + i + A.off + j) q
        = if 0 ≤ q - (lo + i) - (A.off + C.off) - j then
            rowZg A.B C.len (C.row (lo + i + A.off + j)) (q - (lo + i) - (A.off + C.off) - j).toNat
          else 0 := by
      intro j
      unfold get
      rw [show q - (lo + (i : ℤ) + A.off + j) - C.off = q - (lo + i) - (A.off + C.off) - j by ring, hB]
    simp only [hCget]
    generalize q - (lo + (i : ℤ)) - (A.off + C.off) = m
    by_cases hm : 0 ≤ m
    · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [if_pos hm, Int.toNat_natCast]
      set a : ℕ → ℤ := fun j => rowZg A.B A.len (A.row (lo + i)) j with ha
      set hf : ℕ → ℤ := fun j => a j * (if j ≤ m' then
          rowZg A.B C.len (C.row (lo + i + A.off + j)) (m' - j) else 0) with hhf
      have hR : ∑ j ∈ Finset.range A.len, a j * (if 0 ≤ (m' : ℤ) - j then
            rowZg A.B C.len (C.row (lo + i + A.off + j)) ((m' : ℤ) - j).toNat else 0)
          = ∑ j ∈ Finset.range A.len, hf j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [hhf]
        by_cases hjm : j ≤ m'
        · rw [if_pos hjm, if_pos (by omega), Int.toNat_sub]
        · rw [if_neg hjm, if_neg (by omega)]
      rw [hR]
      by_cases hL : m' < A.len + C.len - 1
      · unfold rowZg
        rw [if_pos hL, hrow, hspec m']
        have hLs : ∑ j ∈ Finset.range (m' + 1), rowZg A.B A.len (A.row (lo + i)) j *
              rowZg A.B C.len
                (((C.rowsFrom (lo + A.off) (n + A.len)).drop i).getD j (0, 0)) (m' - j)
            = ∑ j ∈ Finset.range (m' + 1), hf j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj := Finset.mem_range.mp hj
          simp only [hhf, ha]
          rw [if_pos (by omega)]
          by_cases hjl : j < A.len
          · rw [hdrop j hjl]
          · rw [rowZg_of_le _ (by omega), zero_mul, zero_mul]
        rw [hLs]
        have e1 : ∑ j ∈ Finset.range (m' + 1), hf j = ∑ j ∈ Finset.range (m' + 1 + A.len), hf j := by
          apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
          intro j _ hj
          simp only [Finset.mem_range] at hj
          simp only [hhf]
          rw [if_neg (by omega), mul_zero]
        have e2 : ∑ j ∈ Finset.range A.len, hf j = ∑ j ∈ Finset.range (m' + 1 + A.len), hf j := by
          apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
          intro j _ hj
          simp only [Finset.mem_range] at hj
          simp only [hhf, ha]
          rw [rowZg_of_le _ (by omega), zero_mul]
        rw [e1, e2]
      · rw [rowZg_of_le _ (by omega)]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        have hj := Finset.mem_range.mp hj
        simp only [hhf]
        by_cases hjm : j ≤ m'
        · rw [if_pos hjm, rowZg_of_le _ (by omega), mul_zero]
        · rw [if_neg hjm, mul_zero]
    · rw [if_neg hm]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (by omega), mul_zero]

end Tab

end LatticeFracture.Cert

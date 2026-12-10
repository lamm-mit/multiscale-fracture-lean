/-
Further table operations: digit-sum norm, linear combinations on packed rows, negation,
identity, change of window.  Specifications are exact statements about the integer kernels.
-/
import LatticeFracture.Period.Tab
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs

namespace LatticeFracture.Cert

/-! ### Digit sums -/

theorem sum_dgN (B k n : ℕ) : (dgN B k n).sum = ∑ j ∈ Finset.range k, dig B n j := by
  induction k generalizing n with
  | zero => simp [dgN]
  | succ k ih =>
    rw [Finset.sum_range_succ', dgN, List.sum_cons, ih, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      unfold dig
      rw [pow_succ', Nat.div_div_eq_div_mul]
    · simp [dig]

/-- Distance of two naturals. -/
def ndist (a b : ℕ) : ℕ := a - b + (b - a)

theorem ndist_cast (a b : ℕ) : ((ndist a b : ℕ) : ℤ) = |(a : ℤ) - b| := by
  unfold ndist
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

theorem sum_zipWith_dgN (f : ℕ → ℕ → ℕ) (B k n n' : ℕ) :
    (List.zipWith f (dgN B k n) (dgN B k n')).sum
      = ∑ j ∈ Finset.range k, f (dig B n j) (dig B n' j) := by
  induction k generalizing n n' with
  | zero => simp [dgN]
  | succ k ih =>
    rw [Finset.sum_range_succ', dgN, dgN, List.zipWith_cons_cons, List.sum_cons, ih, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      unfold dig
      rw [pow_succ', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    · simp [dig]

/-- Absolute row sum of a packed row. -/
def rowSum (B len : ℕ) (r : ℕ × ℕ) : ℕ :=
  (List.zipWith ndist (dgN B len r.1) (dgN B len r.2)).sum

theorem sum_abs_rowZg_le (B len : ℕ) (r : ℕ × ℕ) :
    ∑ j ∈ Finset.range len, |rowZg B len r j| ≤ (rowSum B len r : ℤ) := by
  unfold rowSum
  rw [sum_zipWith_dgN]
  push_cast
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j hj
  unfold rowZg
  rw [if_pos (Finset.mem_range.mp hj), ndist_cast]

theorem rowSum_zero (B len : ℕ) : rowSum B len (0, 0) = 0 := by
  unfold rowSum
  rw [sum_zipWith_dgN]
  simp [dig_zero, ndist]

namespace Tab

/-- Maximal digit sum over the tabulated rows: bounds every absolute row sum of the kernel. -/
def nrm (T : Tab) : ℕ := (T.rows.map (rowSum T.B T.len)).foldr max 0

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem rowSum_row_le (T : Tab) (p : ℤ) : rowSum T.B T.len (T.row p) ≤ T.nrm := by
  unfold row
  rw [List.getD_eq_getElem?_getD]
  cases h : T.rows[T.idx p]? with
  | none => simp [rowSum_zero]
  | some r =>
    simp only [Option.getD_some]
    exact le_foldr_max (List.mem_map.mpr ⟨r, List.mem_of_getElem? h, rfl⟩)

theorem sum_abs_get_le (T : Tab) (p : ℤ) :
    ∑ j ∈ Finset.range T.len, |T.get p (p + T.off + j)| ≤ (T.nrm : ℤ) := by
  simp only [get_off]
  exact le_trans (sum_abs_rowZg_le _ _ _) (by exact_mod_cast T.rowSum_row_le p)

theorem get_eq_zero (T : Tab) (p q : ℤ) (h : ¬(p + T.off ≤ q ∧ q < p + T.off + T.len)) :
    T.get p q = 0 := by
  unfold get
  split_ifs with h0
  · exact rowZg_of_le _ (by omega)
  · rfl

/-! ### Negation -/

def neg (T : Tab) : Tab := { T with rows := T.rows.map Prod.swap }

theorem get_neg (T : Tab) (p q : ℤ) : T.neg.get p q = -T.get p q := by
  have hrow : T.neg.row p = (T.row p).swap := by
    unfold row
    have : T.neg.idx p = T.idx p := by simp [idx, neg]
    rw [this]
    show (T.rows.map Prod.swap).getD _ _ = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases T.rows[T.idx p]? <;> rfl
  unfold get
  rw [hrow]
  simp only [show T.neg.off = T.off from rfl, show T.neg.B = T.B from rfl,
    show T.neg.len = T.len from rfl]
  split_ifs
  · unfold rowZg
    split_ifs <;> simp
  · simp

/-! ### Change of window -/

/-- The same kernel tabulated on rows `lo, …, lo + n - 1`. -/
def widen (T : Tab) (lo : ℤ) (n : ℕ) : Tab := { T with lo := lo, rows := T.rowsFrom lo n }

theorem get_widen (T : Tab) (lo : ℤ) (n : ℕ) (h2 : 2 ≤ T.rows.length) (hn : 2 ≤ n)
    (hlo : lo ≤ T.lo) (hhi : T.lo + T.rows.length ≤ lo + n) (p q : ℤ) :
    (T.widen lo n).get p q = T.get p q := by
  have hlen : (T.widen lo n).rows.length = n := length_rowsFrom _ _ _
  refine ext_of_inv (F := (T.widen lo n).get) (G := T.get) lo n hn ?_ ?_ ?_ ?_ ?_ p q
  · intro p hp q
    exact get_below _ (by rw [hlen]; exact hn) hp q
  · intro p hp q
    exact T.get_below h2 (by omega) q
  · intro p hp q
    exact get_above _ (by rw [hlen]; exact hn) (by rw [hlen]; exact hp) q
  · intro p hp q
    exact T.get_above h2 (by omega) q
  · intro p hp1 hp2 q
    have hrow : (T.widen lo n).row p = T.row p := by
      unfold row
      rw [idx_mid _ hp1 (by rw [hlen]; exact hp2)]
      show (T.rowsFrom lo n).getD (p - lo).toNat (0, 0) = _
      rw [getD_rowsFrom _ _ (by omega)]
      congr 2
      omega
    unfold get
    rw [hrow]
    rfl

end Tab

/-! ### Linear combinations on packed rows -/

theorem pkN_replicate_append (B d : ℕ) (l : List ℕ) :
    pkN B (List.replicate d 0 ++ l) = pkN B l * B ^ d := by
  induction d with
  | zero => simp
  | succ d ih => simp only [List.replicate_succ, List.cons_append, pkN, ih, pow_succ]; ring

theorem getD_replicate_append (d : ℕ) (l : List ℕ) (m : ℕ) :
    (List.replicate d 0 ++ l).getD m 0 = if d ≤ m then l.getD (m - d) 0 else 0 := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    cases m with
    | zero => simp [List.replicate_succ]
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.getD_cons_succ, ih,
        Nat.add_le_add_iff_right, Nat.add_sub_add_right]

theorem getD_le_of_forall {l : List ℕ} {M : ℕ} (h : ∀ z ∈ l, z ≤ M) (m : ℕ) : l.getD m 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[m]? with
  | none => simp
  | some y => simpa using h y (List.mem_of_getElem? e)

theorem getElem_eq_getD (l : List ℕ) (i : ℕ) (hi : i < l.length) : l[i] = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem dig_lin {B lx lh Mx Mh a c : ℕ} (d x h : ℕ) (hx : x < B ^ lx) (hh : h < B ^ lh)
    (hMx : ∀ z ∈ dgN B lx x, z ≤ Mx) (hMh : ∀ z ∈ dgN B lh h, z ≤ Mh) (hB : a * Mx + c * Mh < B)
    (m : ℕ) :
    dig B (a * x + c * h * B ^ d) m
      = a * (if m < lx then dig B x m else 0)
        + c * (if d ≤ m then (if m - d < lh then dig B h (m - d) else 0) else 0) := by
  have hB0 : 0 < B := by omega
  have e : a * x + c * h * B ^ d
      = pkN B (addL ((dgN B lx x).map (a * ·)) ((List.replicate d 0 ++ dgN B lh h).map (c * ·))) := by
    rw [pkN_addL, pkN_map_mul, pkN_map_mul, pkN_replicate_append, pkN_dgN hB0 _ _ hx,
      pkN_dgN hB0 _ _ hh]
    ring
  have hv : ∀ i, (List.replicate d 0 ++ dgN B lh h).getD i 0 ≤ Mh := by
    intro i
    rw [getD_replicate_append]
    split_ifs
    · exact getD_le_of_forall hMh _
    · exact Nat.zero_le _
  rw [e, dig_pkN, getD_addL, getD_map_mul, getD_map_mul, getD_replicate_append, getD_dgN']
  · congr 2
    split_ifs
    · exact getD_dgN' _ _ _ _ |>.trans (by simp [*])
    · exact getD_dgN' _ _ _ _ |>.trans (by simp [*])
    · rfl
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [getElem_eq_getD _ _ hi, getD_addL, getD_map_mul, getD_map_mul]
    have h1 := Nat.mul_le_mul_left a (getD_le_of_forall hMx i)
    have h2 := Nat.mul_le_mul_left c (hv i)
    omega

/-- `a·x + c·(h shifted by d places)` on packed signed rows. -/
def rowLin (B a c d : ℕ) (x h : ℕ × ℕ) : ℕ × ℕ :=
  (a * x.1 + c * h.1 * B ^ d, a * x.2 + c * h.2 * B ^ d)

theorem getD_zipWith_rowLin (B a c d : ℕ) (l l' : List (ℕ × ℕ)) (hl : l.length = l'.length)
    (i : ℕ) :
    (List.zipWith (rowLin B a c d) l l').getD i (0, 0)
      = rowLin B a c d (l.getD i (0, 0)) (l'.getD i (0, 0)) := by
  induction l generalizing l' i with
  | nil =>
    cases l' with
    | nil => simp [rowLin]
    | cons _ _ => simp at hl
  | cons x l ih =>
    cases l' with
    | nil => simp at hl
    | cons y l' =>
      cases i with
      | zero => simp
      | succ i => simpa using ih l' (by simpa using hl) i

namespace Tab

/-- `a·X + c·H` (same rows, the frame of `H` inside the frame of `X`). -/
def lin (a : ℕ) (X : Tab) (c : ℕ) (H : Tab) : Tab :=
  { X with rows := List.zipWith (rowLin X.B a c (H.off - X.off).toNat) X.rows H.rows }

def linOK (a : ℕ) (X : Tab) (c : ℕ) (H : Tab) (Mx Mh : ℕ) : Bool :=
  X.ok Mx && H.ok Mh && decide (X.B = H.B) && decide (X.lo = H.lo)
    && decide (X.rows.length = H.rows.length) && decide (X.off ≤ H.off)
    && decide (H.off + H.len ≤ X.off + X.len) && decide (a * Mx + c * Mh < X.B)

theorem get_lin {a c : ℕ} {X H : Tab} {Mx Mh : ℕ} (h : linOK a X c H Mx Mh = true) (p q : ℤ) :
    (lin a X c H).get p q = a * X.get p q + c * H.get p q := by
  simp only [linOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hX, hH⟩, hB⟩, hlo⟩, hlen⟩, ho1⟩, ho2⟩, hBig⟩ := h
  have hXr := rowOK_spec (ok_row hX p)
  have hHr := rowOK_spec (ok_row hH p)
  have hidx : H.idx p = X.idx p := by simp [idx, hlo, hlen]
  have hidx' : (lin a X c H).idx p = X.idx p := by simp [idx, lin, hlen]
  have hrow : (lin a X c H).row p
      = rowLin X.B a c (H.off - X.off).toNat (X.row p) (H.row p) := by
    unfold row
    rw [hidx', hidx]
    exact getD_zipWith_rowLin _ _ _ _ _ _ hlen _
  obtain ⟨d, hd⟩ : ∃ d : ℕ, H.off = X.off + d := ⟨(H.off - X.off).toNat, by omega⟩
  have hdn : (H.off - X.off).toNat = d := by omega
  unfold get
  rw [hrow, hdn]
  simp only [show (lin a X c H).off = X.off from rfl, show (lin a X c H).B = X.B from rfl,
    show (lin a X c H).len = X.len from rfl]
  rw [show q - p - H.off = q - p - X.off - d by rw [hd]; ring]
  generalize q - p - X.off = m
  by_cases hm : 0 ≤ m
  · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp only [if_pos hm, Int.toNat_natCast]
    have hc : (if 0 ≤ (m' : ℤ) - d then rowZg H.B H.len (H.row p) ((m' : ℤ) - d).toNat else 0)
        = if d ≤ m' then rowZg H.B H.len (H.row p) (m' - d) else 0 := by
      by_cases h2 : d ≤ m'
      · rw [if_pos (by omega), if_pos h2, Int.toNat_sub]
      · rw [if_neg (by omega), if_neg h2]
    rw [hc]
    unfold rowZg rowLin
    simp only
    rw [dig_lin d _ _ hXr.2.2.1 (by rw [hB]; exact hHr.2.2.1) hXr.1 (by rw [hB]; exact hHr.1) hBig,
      dig_lin d _ _ hXr.2.2.2 (by rw [hB]; exact hHr.2.2.2) hXr.2.1 (by rw [hB]; exact hHr.2.1) hBig]
    simp only [← hB]
    split_ifs <;> first | omega | (push_cast; ring)
  · simp only [if_neg hm]
    rw [if_neg (by omega)]; simp

/-! ### Identity -/

/-- The identity kernel on rows `lo, …, lo + n - 1`. -/
def one (B : ℕ) (lo : ℤ) (n : ℕ) : Tab :=
  { B := B, len := 1, off := 0, lo := lo, rows := List.replicate n (1, 0) }

theorem get_one {B : ℕ} (hB : 1 < B) (lo : ℤ) {n : ℕ} (hn : 2 ≤ n) (p q : ℤ) :
    (one B lo n).get p q = if p = q then 1 else 0 := by
  have hrow : (one B lo n).row p = (1, 0) := by
    unfold row
    have := (one B lo n).idx_lt (by simp [one]; exact hn) p
    simp only [one, List.length_replicate] at this
    simp [one, List.getD_eq_getElem?_getD, List.getElem?_replicate, this]
  unfold get
  rw [hrow]
  simp only [show (one B lo n).off = 0 from rfl, show (one B lo n).B = B from rfl,
    show (one B lo n).len = 1 from rfl, sub_zero]
  unfold rowZg
  by_cases h : p = q
  · subst h
    simp [dig, Nat.mod_eq_of_lt hB]
  · rw [if_neg h]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

end Tab

/-! ### Fast norms: digit sums as remainders modulo `B - 1`, with a normalised witness -/

theorem pkN_mod (m : ℕ) (l : List ℕ) : pkN (m + 1) l % m = l.sum % m := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [pkN, List.sum_cons]
    have : x + (m + 1) * pkN (m + 1) l = (x + pkN (m + 1) l) + m * pkN (m + 1) l := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.add_mod, ih, ← Nat.add_mod]

theorem digsum_eq {B len x : ℕ} (hB : 1 < B) (hx : x < B ^ len)
    (hs : ∑ j ∈ Finset.range len, dig B x j < B - 1) :
    x % (B - 1) = ∑ j ∈ Finset.range len, dig B x j := by
  obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, by omega⟩
  have h := pkN_mod m (dgN (m + 1) len x)
  rw [pkN_dgN (by omega) len x hx, sum_dgN] at h
  rw [Nat.add_sub_cancel] at hs ⊢
  rw [h]
  exact Nat.mod_eq_of_lt hs

/-- Sum of the digit sums of the two parts, read off as remainders. -/
def rowSumF (B : ℕ) (r : ℕ × ℕ) : ℕ := r.1 % (B - 1) + r.2 % (B - 1)

private theorem mem_dgN_of_lt {B len x j : ℕ} (hj : j < len) : dig B x j ∈ dgN B len x := by
  rw [← getD_dgN B x hj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_dgN]; exact hj)]
  exact List.getElem_mem _

/-- If `r.1 + w.2 = w.1 + r.2` and there are no carries, the absolute row sum of `r` is at most
the digit sum of the witness `w`. -/
theorem rowSum_le_witness {B len Mt Mw : ℕ} {r w : ℕ × ℕ} (hr : rowOK B len Mt r = true)
    (hw : rowOK B len Mw w = true) (hid : r.1 + w.2 = w.1 + r.2) (h1 : Mt + Mw < B)
    (h2 : len * Mw < B - 1) : rowSum B len r ≤ rowSumF B w := by
  obtain ⟨r1, r2, r3, r4⟩ := rowOK_spec hr
  obtain ⟨w1, w2, w3, w4⟩ := rowOK_spec hw
  have hB : 1 < B := by omega
  have key : ∀ j, j < len → dig B r.1 j + dig B w.2 j = dig B w.1 j + dig B r.2 j := by
    intro j hj
    have e1 := dig_lin (a := 1) (c := 1) 0 r.1 w.2 r3 w4 r1 w2 (by omega) j
    have e2 := dig_lin (a := 1) (c := 1) 0 w.1 r.2 w3 r4 w1 r2 (by omega) j
    simp only [one_mul, pow_zero, mul_one, Nat.zero_le, if_true, Nat.sub_zero, if_pos hj] at e1 e2
    rw [← e1, ← e2, hid]
  have hsum : ∀ (x : ℕ), (∀ z ∈ dgN B len x, z ≤ Mw) →
      ∑ j ∈ Finset.range len, dig B x j ≤ len * Mw := by
    intro x hx
    calc ∑ j ∈ Finset.range len, dig B x j ≤ ∑ _j ∈ Finset.range len, Mw :=
          Finset.sum_le_sum fun j hj => hx _ (mem_dgN_of_lt (Finset.mem_range.mp hj))
      _ = len * Mw := by simp
  unfold rowSum rowSumF
  rw [sum_zipWith_dgN, digsum_eq hB w3 (by have := hsum w.1 w1; omega),
    digsum_eq hB w4 (by have := hsum w.2 w2; omega), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have := key j (Finset.mem_range.mp hj)
  unfold ndist
  omega

namespace Tab

/-- Fast norm of a (normalised) table. -/
def nrmF (T : Tab) : ℕ := (T.rows.map (rowSumF T.B)).foldr max 0

/-- `W` is a witness for the norm of `T`: same shape, entrywise the same signed values. -/
def nrmOK (T W : Tab) (Mt Mw : ℕ) : Bool :=
  T.ok Mt && W.ok Mw && decide (T.B = W.B) && decide (T.len = W.len)
    && decide (T.rows.length = W.rows.length) && decide (Mt + Mw < T.B)
    && decide (T.len * Mw < T.B - 1)
    && (List.zipWith (fun r w : ℕ × ℕ => r.1 + w.2 == w.1 + r.2) T.rows W.rows).all id

theorem foldr_max_le {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, x ≤ c) : l.foldr max 0 ≤ c := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldr_cons]
    exact max_le (h y (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem nrm_le_nrmF {T W : Tab} {Mt Mw : ℕ} (h : nrmOK T W Mt Mw = true) : T.nrm ≤ W.nrmF := by
  simp only [nrmOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hT, hW⟩, hB⟩, hlen⟩, hrows⟩, h1⟩, h2⟩, hall⟩ := h
  unfold nrm
  apply foldr_max_le
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hi' : i < W.rows.length := by omega
  have hTr : rowOK T.B T.len Mt T.rows[i] = true := by
    simp only [ok, Bool.and_eq_true, List.all_eq_true] at hT
    exact hT.2 _ (List.getElem_mem _)
  have hWr : rowOK T.B T.len Mw W.rows[i] = true := by
    simp only [ok, Bool.and_eq_true, List.all_eq_true] at hW
    rw [hB, hlen]
    exact hW.2 _ (List.getElem_mem _)
  have hid : T.rows[i].1 + W.rows[i].2 = W.rows[i].1 + T.rows[i].2 := by
    rw [List.all_eq_true] at hall
    have := hall (T.rows[i].1 + W.rows[i].2 == W.rows[i].1 + T.rows[i].2)
      (List.mem_iff_getElem.mpr ⟨i, by simp [hi, hi'], by simp⟩)
    simpa using this
  refine le_trans (rowSum_le_witness hTr hWr hid h1 h2) ?_
  unfold nrmF
  rw [hB]
  exact le_foldr_max (List.mem_map.mpr ⟨W.rows[i], List.getElem_mem _, rfl⟩)

end Tab

/-! ### Change of base -/

/-- Re-pack a row in another base. -/
def rebaseRow (B B' len : ℕ) (r : ℕ × ℕ) : ℕ × ℕ :=
  (pkN B' (dgN B len r.1), pkN B' (dgN B len r.2))

theorem rowZg_rebaseRow {B B' len M : ℕ} {r : ℕ × ℕ} (h : rowOK B len M r = true) (hM : M < B')
    (m : ℕ) : rowZg B' len (rebaseRow B B' len r) m = rowZg B len r m := by
  obtain ⟨h1, h2, -, -⟩ := rowOK_spec h
  unfold rowZg rebaseRow
  split_ifs with hm
  · rw [dig_pkN B' _ (fun x hx => lt_of_le_of_lt (h1 x hx) hM),
      dig_pkN B' _ (fun x hx => lt_of_le_of_lt (h2 x hx) hM), getD_dgN B r.1 hm, getD_dgN B r.2 hm]
  · rfl

namespace Tab

/-- The same kernel in another base. -/
def rebase (T : Tab) (B' : ℕ) : Tab :=
  { T with B := B', rows := T.rows.map (rebaseRow T.B B' T.len) }

theorem get_rebase {T : Tab} {M B' : ℕ} (h : T.ok M = true) (hM : M < B') (p q : ℤ) :
    (T.rebase B').get p q = T.get p q := by
  have h2 := ok_len h
  have hidx : (T.rebase B').idx p = T.idx p := by simp [idx, rebase]
  have hrow : (T.rebase B').row p = rebaseRow T.B B' T.len (T.row p) := by
    unfold row
    rw [hidx]
    have hi := T.idx_lt h2 p
    simp only [rebase, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  unfold get
  rw [hrow]
  show (if 0 ≤ q - p - T.off then rowZg B' T.len _ _ else 0) = _
  split_ifs
  · exact rowZg_rebaseRow (ok_row h p) hM _
  · rfl

end Tab

end LatticeFracture.Cert

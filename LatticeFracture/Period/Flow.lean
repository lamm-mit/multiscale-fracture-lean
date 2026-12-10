/-
Computational part of the flow certificate: generator table of the weighted lattice with
prescribed bond stiffness, rounding, and the Horner recursion for the Taylor polynomial of the
flow, with error bookkeeping in ℚ.  Everything here is evaluated by the kernel.
-/
import LatticeFracture.Period.TabOps

namespace LatticeFracture.Cert

/-- Pack a list of signed entries. -/
def packZ (B : ℕ) (l : List ℤ) : ℕ × ℕ :=
  (pkN B (l.map Int.toNat), pkN B (l.map fun v => (-v).toNat))

namespace Tab

/-- Tabulate an integer kernel on rows `lo, …, lo + n - 1` and columns `p + off + j`, `j < len`. -/
def ofFn (B : ℕ) (f : ℤ → ℤ → ℤ) (off : ℤ) (len : ℕ) (lo : ℤ) (n : ℕ) : Tab where
  B := B
  len := len
  off := off
  lo := lo
  rows := (List.range n).map fun i : ℕ =>
    packZ B ((List.range len).map fun j : ℕ => f (lo + i) (lo + i + off + j))

end Tab

/-- Smallest number of the form `2^m - 1` above `M`. -/
def up (M : ℕ) : ℕ := 2 ^ (M.log2 + 1) - 1

/-- Split a row of biased digits `v + 2^t` (`|v| < 2^t`) into positive and negative parts,
by bit operations on the whole row. -/
def splitRow (t ones Q : ℕ) : ℕ × ℕ :=
  let sb := 2 ^ t * ones
  let s := Q &&& sb
  let s' := sb - s
  (Q &&& ((s >>> t) * (2 ^ t - 1)), s' - (Q &&& ((s' >>> t) * (2 ^ t - 1))))

/-- Divide a packed signed row by `c` with rounding, keeping `len'` entries from position `d`;
the result is normalised with entries below `2^t`.  Whole-row arithmetic (`b` bits per digit);
`kq` is the precision of the reciprocal when `c` is not a power of two. -/
def rndRow (B b c kq t d len' ones : ℕ) (y : ℕ × ℕ) : ℕ × ℕ :=
  let cut := B ^ len'
  let p := (y.1 >>> (b * d)) % cut
  let n := (y.2 >>> (b * d)) % cut
  let W := p + (c * 2 ^ t + c / 2) * ones - n
  let Q := if c = 2 ^ c.log2 then (W >>> c.log2) &&& ((2 ^ (b - c.log2) - 1) * ones)
    else ((W * ((2 ^ kq + c - 1) / c)) >>> kq) &&& ((2 ^ (b - kq) - 1) * ones)
  splitRow t ones Q

namespace Tab

/-- Entrywise division by `c` with rounding and restriction to the frame `(off', len')`.
No correctness statement is needed: the result is always compared with the exact table. -/
def rnd (T : Tab) (c t : ℕ) (off' : ℤ) (len' : ℕ) : Tab where
  B := T.B
  len := len'
  off := off'
  lo := T.lo
  rows := T.rows.map
    (rndRow T.B T.B.log2 c (c.log2 + t + 3) t (off' - T.off).toNat len' (rep T.B len'))

/-- Normalised copy of a table with entries below `2^t` (unverified; used as a witness for
the norm). -/
def nrmW (T : Tab) (t : ℕ) : Tab :=
  { T with rows := T.rows.map fun r =>
      splitRow t (rep T.B T.len) (r.1 + 2 ^ t * rep T.B T.len - r.2) }

/-- Constant multiple of the identity. -/
def cst (B : ℕ) (v : ℕ) (lo : ℤ) (n : ℕ) : Tab :=
  { B := B, len := 1, off := 0, lo := lo, rows := List.replicate n (v, 0) }

end Tab

theorem getD_map_range {α : Type} (F : ℕ → α) (d : α) (n i : ℕ) (hi : i < n) :
    ((List.range n).map F).getD i d = F i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

namespace Tab

theorem get_ofFn (B : ℕ) (f : ℤ → ℤ → ℤ) (off : ℤ) (len : ℕ) (lo : ℤ) (n : ℕ) (hn : 2 ≤ n)
    (hB : ∀ p q, |f p q| < B) (hsupp : ∀ p q, ¬(p + off ≤ q ∧ q < p + off + len) → f p q = 0)
    (hlo : ∀ p, p < lo → ∀ q, f (p + 2) (q + 2) = f p q)
    (hhi : ∀ p, lo + n ≤ p + 2 → ∀ q, f (p + 2) (q + 2) = f p q) (p q : ℤ) :
    (ofFn B f off len lo n).get p q = f p q := by
  have hlen : (ofFn B f off len lo n).rows.length = n := by simp [ofFn]
  refine ext_of_inv (F := (ofFn B f off len lo n).get) (G := f) lo n hn ?_ hlo ?_ hhi ?_ p q
  · intro p hp q
    exact get_below _ (by rw [hlen]; exact hn) hp q
  · intro p hp q
    exact get_above _ (by rw [hlen]; exact hn) (by rw [hlen]; exact hp) q
  · intro p hp1 hp2 q
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, p = lo + i := ⟨(p - lo).toNat, by omega⟩
    have hi : i < n := by omega
    have hrow : (ofFn B f off len lo n).row (lo + i)
        = packZ B ((List.range len).map fun j : ℕ => f (lo + i) (lo + i + off + j)) := by
      unfold row
      rw [idx_mid _ (by show lo ≤ lo + (i : ℤ); omega) (by rw [hlen]; show lo + (i : ℤ) < lo + n; omega)]
      show ((List.range n).map _).getD (lo + (i : ℤ) - lo).toNat (0, 0) = _
      rw [show (lo + (i : ℤ) - lo).toNat = i by simp, getD_map_range _ _ _ _ hi]
    unfold get
    rw [hrow]
    show (if 0 ≤ q - (lo + i) - off then rowZg B len _ (q - (lo + i) - off).toNat else 0) = _
    by_cases hm : 0 ≤ q - (lo + i) - off
    · obtain ⟨m, hm'⟩ := Int.eq_ofNat_of_zero_le hm
      rw [if_pos hm, hm', Int.toNat_natCast]
      unfold rowZg
      by_cases hml : m < len
      · rw [if_pos hml]
        unfold packZ
        simp only
        have hBnd : ∀ (g : ℤ → ℕ), (∀ v : ℤ, |v| < B → g v < B) →
            ∀ x ∈ ((List.range len).map fun j : ℕ => f (lo + i) (lo + i + off + j)).map g, x < B := by
          intro g hg x hx
          simp only [List.mem_map] at hx
          obtain ⟨v, ⟨j, -, rfl⟩, rfl⟩ := hx
          exact hg _ (hB _ _)
        rw [dig_pkN B _ (hBnd Int.toNat (fun v hv => by rw [abs_lt] at hv; omega)),
          dig_pkN B _ (hBnd (fun v => (-v).toNat) (fun v hv => by rw [abs_lt] at hv; omega)),
          List.map_map, List.map_map, getD_map_range _ _ _ _ hml, getD_map_range _ _ _ _ hml]
        simp only [Function.comp]
        rw [show lo + (i : ℤ) + off + m = q by omega]
        omega
      · rw [if_neg hml]
        exact (hsupp _ _ (by omega)).symm
    · rw [if_neg hm]
      exact (hsupp _ _ (by omega)).symm

theorem get_cst {B v : ℕ} (hv : v < B) (lo : ℤ) {n : ℕ} (hn : 2 ≤ n) (p q : ℤ) :
    (cst B v lo n).get p q = if p = q then (v : ℤ) else 0 := by
  have hrow : (cst B v lo n).row p = (v, 0) := by
    unfold row
    have := (cst B v lo n).idx_lt (by simp [cst]; exact hn) p
    simp only [cst, List.length_replicate] at this
    simp [cst, List.getD_eq_getElem?_getD, List.getElem?_replicate, this]
  unfold get
  rw [hrow]
  simp only [show (cst B v lo n).off = 0 from rfl, show (cst B v lo n).B = B from rfl,
    show (cst B v lo n).len = 1 from rfl, sub_zero]
  unfold rowZg
  by_cases h : p = q
  · subst h
    simp [dig, Nat.mod_eq_of_lt hv]
  · rw [if_neg h]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

end Tab

/-! ### The lattice generator in weighted coordinates

Scalar index `p`: atoms `n ≤ -1` occupy `p = 2n + c`, the index `p = 0` is a constant
coordinate carrying the offset force, atoms `n ≥ 0` occupy `p = 2n + 1 + c`; `c = 0` is the
weighted displacement and `c = 1` the weighted velocity.  Weight `ω = 5/3`, `k = 1`, `k₁ = 1/4`,
`kp = 1/10`; all entries are multiplied by 300. -/

def idxOf (n c : ℤ) : ℤ := if n ≤ -1 then 2 * n + c else 2 * n + 1 + c

def atomOf (p : ℤ) : ℤ := if p ≤ -1 then p / 2 else (p - 1) / 2

def compOf (p : ℤ) : ℤ := if p ≤ -1 then p % 2 else (p - 1) % 2

/-- Generator entry (times 300); bonds `n ≥ ns` are stiff, glue on atoms `n ≥ 1`. -/
def genEntry (ns : ℤ) (p q : ℤ) : ℤ :=
  if p = 0 then 0
  else
    let n := atomOf p
    if compOf p = 0 then (if q = idxOf n 1 then 300 else 0)
    else
      (if q = idxOf (n + 1) 0 then (if ns ≤ n then 180 else 45) else 0)
      + (if q = idxOf n 0 then
          -((if ns ≤ n then 300 else 75) + (if ns ≤ n - 1 then 300 else 75) + (if 1 ≤ n then 30 else 0))
         else 0)
      + (if q = idxOf (n - 1) 0 then (if ns ≤ n - 1 then 500 else 125) else 0)
      + (if q = 0 ∧ n = ns then (if ns = -2 then -81 else if ns = -1 then -135 else if ns = 0 then -225 else 0) else 0)

/-- Generator table. -/
def genTab (B : ℕ) (ns : ℤ) : Tab := Tab.ofFn B (genEntry ns) (-4) 8 (-10) 20

/-- State of the Horner recursion: current table, error bound for it, side conditions so far. -/
structure HState where
  H : Tab
  err : ℚ
  ok : Bool

/-- One Horner step `H ↦ 1 + (a / (b j)) · A · H` at scale `S`, where `A = G / g`; the new
table is rounded to the frame `(offH, lenH)` with entries below `2^tH`, and the exact defect
(entries below `2^tD`) is added to the error. -/
def hornerStep (G : Tab) (g a b S : ℕ) (offH : ℤ) (lenH : ℕ) (MG tH tD : ℕ) (α : ℚ) (j : ℕ)
    (st : HState) : HState :=
  let lo := st.H.lo - (G.off + G.len - 1)
  let n := st.H.rows.length + G.len - 1
  let X := G.mul st.H lo n
  let c := g * b * j
  let I := Tab.cst G.B 1 lo n
  let Y := Tab.lin a X (c * S) I
  let H' := Y.rnd c tH offH lenH
  let D := Tab.lin 1 Y c H'.neg
  let W := D.nrmW tD
  let MH := 2 ^ tH - 1
  let MX := up (G.len * (MG * MH))
  let MY := up (a * MX + c * S)
  { H := H'
    err := (a : ℚ) / (b * j) * α * st.err + (W.nrmF : ℚ) / (c * S)
    ok := st.ok && G.mulOK st.H lo n MG MH && Tab.linOK a X (c * S) I MX 1
      && Tab.linOK 1 Y c H'.neg MY MH && D.nrmOK W (up (MY + c * MH)) (2 ^ tD - 1) }

/-- `k` Horner steps for degree `J`, starting from the identity. -/
def horner (G : Tab) (g a b S : ℕ) (offH : ℤ) (lenH : ℕ) (MG tH tD : ℕ) (α : ℚ) (J : ℕ) :
    ℕ → HState
  | 0 => { H := Tab.ofFn G.B (fun p q => if p = q then (S : ℤ) else 0) offH lenH G.lo G.rows.length,
           err := 0, ok := true }
  | k + 1 => hornerStep G g a b S offH lenH MG tH tD α (J - k)
      (horner G g a b S offH lenH MG tH tD α J k)

end LatticeFracture.Cert

/-
Computational part of the product chain: rounded products of tables with error bookkeeping,
automatic choice of the frame, shift table.  Evaluated by the kernel.
-/
import LatticeFracture.Period.Flow

namespace LatticeFracture.Cert

/-- A table together with a bound for its distance to the operator it approximates. -/
structure AState where
  T : Tab
  err : ℚ
  ok : Bool

namespace Tab

/-- Frame (relative offset, length) of the columns that contain an entry of size at least
`2^h` in some tabulated row (none: frame of length 1 at the start).  Whole-row bit operations. -/
def autoFrame (T : Tab) (h : ℕ) : ℤ × ℕ :=
  let b := T.B.log2
  let mk := (T.B - 2 ^ h) * rep T.B T.len
  let U := T.rows.foldr (fun r acc => ((r.1 ||| r.2) &&& mk) ||| acc) 0
  if U = 0 then (T.off, 1)
  else
    let lead := (U ^^^ (U - 1)).log2 / b
    let last := U.log2 / b
    (T.off + lead, last - lead + 1)

/-- Restriction to a frame inside the frame of the table (unverified). -/
def crop (T : Tab) (off' : ℤ) (len' : ℕ) : Tab where
  B := T.B
  len := len'
  off := off'
  lo := T.lo
  rows := T.rows.map fun r =>
    ((r.1 >>> (T.B.log2 * (off' - T.off).toNat)) % T.B ^ len',
     (r.2 >>> (T.B.log2 * (off' - T.off).toNat)) % T.B ^ len')

end Tab

/-- Rounded product `A ⋆ C / c`; entries of `A`, `C`, and of the result are below `2^tA`,
`2^tC`, `2^tR`; columns of the result with all entries below `2^h` are dropped.  The scale of
the result is `SA * SC / c`. -/
def mulStep (c h : ℕ) (SA SC : ℕ) (tA tC tR : ℕ) (a b : AState) : AState :=
  let A := a.T
  let C := b.T
  let lo := min A.lo (C.lo - (A.off + A.len - 1))
  let hi := max (A.lo + A.rows.length) (C.lo + C.rows.length - A.off)
  let n := (hi - lo).toNat
  let X := A.mul C lo n
  let R0 := X.rnd c tR X.off X.len
  let fr := R0.autoFrame h
  let R := R0.crop fr.1 fr.2
  let D := Tab.lin 1 X c R.neg
  let tD := c.log2 + h + 2
  let W := D.nrmW tD
  let MA := 2 ^ tA - 1
  let MC := 2 ^ tC - 1
  let MR := 2 ^ tR - 1
  let MX := up (A.len * (MA * MC))
  { T := R
    err := a.err * ((C.nrmF : ℚ) / SC + b.err) + (A.nrmF : ℚ) / SA * b.err
      + (W.nrmF : ℚ) / (SA * SC)
    ok := a.ok && b.ok && A.mulOK C lo n MA MC && Tab.linOK 1 X c R.neg MX MR
      && D.nrmOK W (up (MX + c * MR)) (2 ^ tD - 1) && A.nrmOK A MA MA && C.nrmOK C MC MC }

/-- Shift entry (times 5): the new atom `m` is the old atom `m + 1` with weight `3/5`; the
constant coordinate is kept. -/
def shiftEntry (p q : ℤ) : ℤ :=
  if p = 0 then (if q = 0 then 5 else 0)
  else if q = idxOf (atomOf p + 1) (compOf p) then 3 else 0

def shiftTab (B : ℕ) : Tab := Tab.ofFn B shiftEntry 0 4 (-8) 16

/-- Projection that removes the constant coordinate. -/
def projEntry (p q : ℤ) : ℤ := if p = q ∧ p ≠ 0 then 1 else 0

def projTab (B : ℕ) : Tab := Tab.ofFn B projEntry 0 1 (-4) 8

end LatticeFracture.Cert

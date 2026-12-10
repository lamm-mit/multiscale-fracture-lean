/-
Computable part of the sign certificate.  The orbit is followed over one period by Taylor
steps in time that only use the lattice equations on a window of atoms (the window shrinks
with every application of the generator); the state is a list of scaled integers.  On every
substep, linear functionals of the state (bond strains, strain rates, second differences) are
enclosed by means of their Taylor coefficients in time.
-/
import LatticeFracture.Period.BracketDefs

namespace LatticeFracture.Cert

/-! ### Functionals -/

/-- A linear functional of the state: finitely many (index, coefficient) pairs. -/
abbrev Fn := List (ℤ × ℚ)

/-- Norm of the functional. -/
def Fn.L (f : Fn) : ℚ := (f.map fun pc => |pc.2|).sum

/-- Weight `(3/5)ⁿ`. -/
def wq (n : ℤ) : ℚ := if 0 ≤ n then (3 / 5) ^ n.toNat else (5 / 3) ^ (-n).toNat

/-- Strain of bond `n`. -/
def eF (n : ℤ) : Fn := [(idxOf (n + 1) 0, wq (n + 1)), (idxOf n 0, -wq n)]
/-- Strain rate of bond `n`. -/
def dF (n : ℤ) : Fn := [(idxOf (n + 1) 1, wq (n + 1)), (idxOf n 1, -wq n)]
/-- Second difference at atom `n`. -/
def ddF (n : ℤ) : Fn :=
  [(idxOf (n + 1) 0, wq (n + 1)), (idxOf n 0, -2 * wq n), (idxOf (n - 1) 0, wq (n - 1))]

/-- The checks on every substep: functional, lower bound, upper bound. -/
def checks : List (Fn × ℚ × ℚ) :=
  [(eF (-1), -1000, 1), (eF 0, -1000, 1), (eF 1, -1000, 1), (eF 2, -1000, 1), (eF 3, -1000, 1),
   (eF 4, -1000, 1), (eF 5, -1000, 1), (eF 6, -1000, 1), (eF 7, -1000, 1), (eF 8, -1000, 1),
   (eF 9, -1000, 1), (eF 10, -1000, 1), (eF 11, -1000, 1),
   (dF (-2), 0, 1000), (eF (-3), 103 / 100, 1000),
   (ddF (-4), -1 / 50, 1 / 50), (ddF (-3), -1 / 50, 1 / 50)]

/-! ### Window lists -/

/-- Triples of neighbours with the atom number of the middle one: element `k` is
`(lo + 1 + k, W[k], W[k+1], W[k+2])`. -/
def win (lo : ℤ) (W : List (ℤ × ℤ)) : List (ℤ × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  List.zipWith (fun (k : ℕ) t => (lo + 1 + (k : ℤ), t)) (List.range (W.length - 2))
    (List.zipWith (fun a bc => (a, bc)) W (List.zipWith Prod.mk (W.drop 1) (W.drop 2)))

/-- Numerator of the acceleration of atom `t.1` (times 300); `d` is the constant coordinate. -/
def accN (ns d : ℤ) (t : ℤ × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  cR ns t.1 * t.2.2.2.1 + cD ns t.1 * t.2.2.1.1 + cL ns t.1 * t.2.1.1 + cO ns t.1 * d

/-- The generator on a window, exactly, at 300 times the scale. -/
def stL (ns d : ℤ) (lo : ℤ) (W : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  (win lo W).map fun t => (300 * t.2.2.1.2, accN ns d t)

/-- `y + (a / bm) · A w` on a window, rounded down to the scale `S`. -/
def advL (ns S a bm : ℤ) (lo : ℤ) (Ys W : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  List.zipWith (fun y t => (y.1 + a * t.2.2.1.2 / bm, y.2 + a * accN ns S t / (300 * bm)))
    Ys (win lo W)

/-- Horner recursion for the Taylor polynomial: `k` factors remain, `i` are done. -/
def horL (ns S a b : ℤ) (Y : List (ℤ × ℤ)) : ℕ → ℕ → ℤ → List (ℤ × ℤ) → List (ℤ × ℤ)
  | 0, _, _, W => W
  | k + 1, i, lo, W =>
      horL ns S a b Y k (i + 1) (lo + 1) (advL ns S a (b * (k + 1 : ℕ)) lo (Y.drop (i + 1)) W)

/-- Error recursion of the Horner scheme. -/
def herr (e da s : ℚ) (J : ℕ) : ℕ → ℚ
  | 0 => e
  | i + 1 => e + da / ((J - i : ℕ) : ℚ) * herr e da s J i + s

/-- Round up to 30 decimals. -/
def rup (q : ℚ) : ℚ := ((q.num * 10 ^ 30 / q.den + 1 : ℤ) : ℚ) / 10 ^ 30

/-- State of the certificate: window, values, pointwise error, global norm bound. -/
structure LState where
  lo : ℤ
  L : List (ℤ × ℤ)
  e : ℚ
  N : ℚ

def Lalpha : ℚ := 437 / 100
def LJ : ℕ := 8

/-- One time step `a / b` with the generator of phase `ns`. -/
def LState.next (ns : ℤ) (S a b : ℕ) (v : LState) : LState where
  lo := v.lo + LJ
  L := horL ns S a b v.L LJ 0 v.lo v.L
  e := rup (herr v.e ((a : ℚ) / b * Lalpha) (1 / S) LJ LJ
    + 2 * ((a : ℚ) / b * Lalpha) ^ (LJ + 1) / (LJ + 1).factorial * v.N)
  N := rup ((1 + (a : ℚ) / b * Lalpha + ((a : ℚ) / b * Lalpha) ^ 2) * v.N)

def LState.chain (ns : ℤ) (S a b : ℕ) (v : LState) : ℕ → LState
  | 0 => v
  | i + 1 => (LState.chain ns S a b v i).next ns S a b

/-! ### Enclosures on a substep -/

/-- Exact generator powers on a window: level `j` has scale `300ʲ S`. -/
def lev (ns S : ℤ) (lo : ℤ) (L : List (ℤ × ℤ)) : ℕ → List (ℤ × ℤ)
  | 0 => L
  | j + 1 => stL ns (if j = 0 then S else 0) (lo + j) (lev ns S lo L j)

def lsc (S : ℕ) : ℕ → ℕ
  | 0 => S
  | j + 1 => 300 * lsc S j

/-- Entry of a window list at the index `p`. -/
def look (lo : ℤ) (L : List (ℤ × ℤ)) (p : ℤ) : ℤ :=
  if compOf p = 0 then (L.getD (atomOf p - lo).toNat (0, 0)).1
  else (L.getD (atomOf p - lo).toNat (0, 0)).2

def evL (f : Fn) (lo : ℤ) (L : List (ℤ × ℤ)) : ℚ :=
  (f.map fun pc => pc.2 * (look lo L pc.1 : ℚ)).sum

/-- The functional only uses atoms `lo ≤ n < lo + n`. -/
def inWin (f : Fn) (lo : ℤ) (n : ℕ) : Bool :=
  f.all fun pc => decide (pc.1 ≠ 0 ∧ lo ≤ atomOf pc.1 ∧ atomOf pc.1 < lo + n)

/-- Taylor coefficient of `f` along the flow from the window list `L`. -/
def lq (ns : ℤ) (S : ℕ) (lo : ℤ) (L : List (ℤ × ℤ)) (f : Fn) (j : ℕ) : ℚ :=
  evL f (lo + j) (lev ns S lo L j) / ((lsc S j : ℚ) * j.factorial)

def lvar (ns : ℤ) (S : ℕ) (lo : ℤ) (L : List (ℤ × ℤ)) (D : ℚ) (f : Fn) (r : ℚ) : ℚ :=
  |lq ns S lo L f 1| * D + |lq ns S lo L f 2| * D ^ 2 + |lq ns S lo L f 3| * D ^ 3
    + |lq ns S lo L f 4| * D ^ 4 + |lq ns S lo L f 5| * D ^ 5 + f.L * r

/-- Window of the enclosure computations. -/
def wlo : ℤ := -10
def wn : ℕ := 28

def LState.sub (v : LState) : List (ℤ × ℤ) := (v.L.drop (wlo - v.lo).toNat).take wn

/-- All checks on one substep of length at most `D`. -/
def livOK (ns : ℤ) (S : ℕ) (D K : ℚ) (v : LState) (cks : List (Fn × ℚ × ℚ)) : Bool :=
  decide (v.lo ≤ wlo) && decide (v.sub.length = wn) && decide (3 / 2 * v.N ≤ K)
    && cks.all fun c => inWin c.1 (wlo + 5) (wn - 10)
      && decide (c.2.1 ≤ lq ns S wlo v.sub c.1 0
          - lvar ns S wlo v.sub D c.1 (13 / 10 * v.e + v.N / 1400000))
      && decide (lq ns S wlo v.sub c.1 0
          + lvar ns S wlo v.sub D c.1 (13 / 10 * v.e + v.N / 1400000) ≤ c.2.2)

/-! ### The certificate -/

structure SCert where
  V : Tab
  S : ℕ
  a1 : ℕ
  b1 : ℕ
  a2 : ℕ
  b2 : ℕ
  h : ℚ
  eps0 : ℚ
  lo0 : ℤ
  n0 : ℕ

namespace SCert

def D1 : ℚ := 57 / 1000
def D2 : ℚ := 53 / 1000
def K : ℚ := 250

/-- Window list of the approximate fixed point. -/
def initL (c : SCert) : List (ℤ × ℤ) :=
  (List.range c.n0).map fun k : ℕ =>
    (c.V.rsum (idxOf (c.lo0 + k) 0), c.V.rsum (idxOf (c.lo0 + k) 1))

def init (c : SCert) : LState := ⟨c.lo0, c.initL, c.eps0, (c.V.rsMax : ℚ) / c.S + c.eps0⟩

def vA (c : SCert) (i : ℕ) : LState := LState.chain (-2) c.S c.a1 c.b1 c.init i

/-- State at the switch: end of phase A with the uncertainty of the switch time. -/
def vS (c : SCert) : LState :=
  ⟨(c.vA 4).lo, (c.vA 4).L, (c.vA 4).e + 2 * (c.h * Lalpha) * (c.vA 4).N,
    (1 + 2 * (c.h * Lalpha)) * (c.vA 4).N⟩

def vB (c : SCert) (i : ℕ) : LState := LState.chain (-1) c.S c.a2 c.b2 c.vS i

def ok (c : SCert) : Bool :=
  c.V.vecOK PCert.MV && decide (0 < c.S ∧ 0 < c.b1 ∧ 0 < c.b2 ∧ 0 ≤ c.h)
    && decide (c.h * Lalpha ≤ 1 / 2)
    && decide ((c.a1 : ℚ) / c.b1 + c.h ≤ D1) && decide ((c.a2 : ℚ) / c.b2 + c.h ≤ D2)
    && ((List.range 4).all fun i => livOK (-2) c.S D1 K (c.vA i) checks)
    && ((List.range 16).all fun i => livOK (-1) c.S D2 K (c.vB i) checks)

end SCert

/-- The certificate for the bracket of switch times. -/
def Cs : SCert :=
  { V := Vc, S := 2 ^ 64, a1 := 2230450067886, b1 := 4 * 10 ^ 13,
    a2 := 20 * 10 ^ 13 - 19 * 2230450067886, b2 := 19 * 10 ^ 13 * 16,
    h := 2 / 10 ^ 10, eps0 := 1 / 10 ^ 12, lo0 := -170, n0 := 348 }

end LatticeFracture.Cert

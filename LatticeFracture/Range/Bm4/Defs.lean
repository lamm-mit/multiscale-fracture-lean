/-
The certificates of the box `Bm4` of periods: centre `1070495877757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9341430183` to `0.9341500238`).  Line
certificates at the switch times `935082365091 / 10^12` and `935083365091 / 10^12` of the centre, with the
direction `(-20188268, 21526268) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.Bm4.LData
import LatticeFracture.Range.Bm4.L4Data
import LatticeFracture.Range.Bm4.L5Data
import LatticeFracture.Range.Bm4.Vm0
import LatticeFracture.Range.Bm4.Vm1
import LatticeFracture.Range.Bm4.Vm2
import LatticeFracture.Range.Bm4.Vm3
import LatticeFracture.Range.Bm4.Vp0
import LatticeFracture.Range.Bm4.Vp1
import LatticeFracture.Range.Bm4.Vp2
import LatticeFracture.Range.Bm4.Vp3

namespace LatticeFracture.Range.Bm4

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 935142929895 135348933862, Vm0⟩
def Nm1 : RPCert := ⟨par 935102553359 135391986398, Vm1⟩
def Nm2 : RPCert := ⟨par 935062176823 135435038934, Vm2⟩
def Nm3 : RPCert := ⟨par 935021800287 135478091470, Vm3⟩
def Np0 : RPCert := ⟨par 935143929895 135347933862, Vp0⟩
def Np1 : RPCert := ⟨par 935103553359 135390986398, Vp1⟩
def Np2 : RPCert := ⟨par 935063176823 135434038934, Vp2⟩
def Np3 : RPCert := ⟨par 935022800287 135477091470, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 935082365091 / 10 ^ 12, t21 := 135413512666 / 10 ^ 12, κq := -20188268 / 10 ^ 12,
    κp := 21526268 / 10 ^ 12, m := 1 - 87094 / 10 ^ 12, bx := 1, br := 201 / 10 ^ 17, be := 367828 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10403 / 10 ^ 9, c2 := 706 / 10 ^ 13, c3 := 138 / 10 ^ 17 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 935083365091 / 10 ^ 12, t21 := 135412512666 / 10 ^ 12, κq := -20188268 / 10 ^ 12,
    κp := 21526268 / 10 ^ 12, m := 1 + 86552 / 10 ^ 12, bx := 1, br := 201 / 10 ^ 17, be := 367828 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10403 / 10 ^ 9, c2 := 706 / 10 ^ 13, c3 := 138 / 10 ^ 17 }

def Q : RCPar :=
  { toRPar := par 935082365091 135413512666, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := Bm4.L0,
    e1 := Bm4.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2184040446 / 10 ^ 9, 2028231812 / 10 ^ 9, 1656123850 / 10 ^ 9, 1388555835 / 10 ^ 9, 1232507422 / 10 ^ 9, 876011 / 10 ^ 6, 398589 / 10 ^ 6]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 427, sa := 45166093247, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 1534 / 10 ^ 2, ν2 := 1814 / 10 ^ 3,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.Bm4

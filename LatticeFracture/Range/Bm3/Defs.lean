/-
The certificates of the box `Bm3` of periods: centre `1070503905757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9341360130` to `0.9341430183`).  Line
certificates at the switch times `934961246671 / 10^12` and `934962246671 / 10^12` of the centre, with the
direction `(-20184540, 21522540) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.Bm3.LData
import LatticeFracture.Range.Bm3.L4Data
import LatticeFracture.Range.Bm3.L5Data
import LatticeFracture.Range.Bm3.Vm0
import LatticeFracture.Range.Bm3.Vm1
import LatticeFracture.Range.Bm3.Vm2
import LatticeFracture.Range.Bm3.Vm3
import LatticeFracture.Range.Bm3.Vp0
import LatticeFracture.Range.Bm3.Vp1
import LatticeFracture.Range.Bm3.Vp2
import LatticeFracture.Range.Bm3.Vp3

namespace LatticeFracture.Range.Bm3

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 935021800291 135478091466, Vm0⟩
def Nm1 : RPCert := ⟨par 934981431211 135521136546, Vm1⟩
def Nm2 : RPCert := ⟨par 934941062131 135564181626, Vm2⟩
def Nm3 : RPCert := ⟨par 934900693051 135607226706, Vm3⟩
def Np0 : RPCert := ⟨par 935022800291 135477091466, Vp0⟩
def Np1 : RPCert := ⟨par 934982431211 135520136546, Vp1⟩
def Np2 : RPCert := ⟨par 934942062131 135563181626, Vp2⟩
def Np3 : RPCert := ⟨par 934901693051 135606226706, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 934961246671 / 10 ^ 12, t21 := 135542659086 / 10 ^ 12, κq := -20184540 / 10 ^ 12,
    κp := 21522540 / 10 ^ 12, m := 1 - 87099 / 10 ^ 12, bx := 1, br := 201 / 10 ^ 17, be := 367825 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10403 / 10 ^ 9, c2 := 706 / 10 ^ 13, c3 := 138 / 10 ^ 17 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 934962246671 / 10 ^ 12, t21 := 135541659086 / 10 ^ 12, κq := -20184540 / 10 ^ 12,
    κp := 21522540 / 10 ^ 12, m := 1 + 86558 / 10 ^ 12, bx := 1, br := 201 / 10 ^ 17, be := 367825 / 10 ^ 5,
    bs := 226 / 10 ^ 12, c1 := 10403 / 10 ^ 9, c2 := 706 / 10 ^ 13, c3 := 138 / 10 ^ 17 }

def Q : RCPar :=
  { toRPar := par 934961246671 135542659086, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := Bm3.L0,
    e1 := Bm3.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2184035897 / 10 ^ 9, 2028237399 / 10 ^ 9, 1656123914 / 10 ^ 9, 1388544614 / 10 ^ 9, 1232544341 / 10 ^ 9, 876082 / 10 ^ 6, 398705 / 10 ^ 6]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 427, sa := 45209137083, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 1533 / 10 ^ 2, ν2 := 1815 / 10 ^ 3,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.Bm3

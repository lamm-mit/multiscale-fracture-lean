/-
The certificates of the box `Bm2` of periods: centre `1070511933757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9341290077` to `0.9341360130`).  Line
certificates at the switch times `934840150615 / 10^12` and `934841150615 / 10^12` of the centre, with the
direction `(-20180812, 21518812) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.Bm2.LData
import LatticeFracture.Range.Bm2.L4Data
import LatticeFracture.Range.Bm2.L5Data
import LatticeFracture.Range.Bm2.Vm0
import LatticeFracture.Range.Bm2.Vm1
import LatticeFracture.Range.Bm2.Vm2
import LatticeFracture.Range.Bm2.Vm3
import LatticeFracture.Range.Bm2.Vp0
import LatticeFracture.Range.Bm2.Vp1
import LatticeFracture.Range.Bm2.Vp2
import LatticeFracture.Range.Bm2.Vp3

namespace LatticeFracture.Range.Bm2

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 934900693051 135607226706, Vm0⟩
def Nm1 : RPCert := ⟨par 934860331427 135650264330, Vm1⟩
def Nm2 : RPCert := ⟨par 934819969803 135693301954, Vm2⟩
def Nm3 : RPCert := ⟨par 934779608179 135736339578, Vm3⟩
def Np0 : RPCert := ⟨par 934901693051 135606226706, Vp0⟩
def Np1 : RPCert := ⟨par 934861331427 135649264330, Vp1⟩
def Np2 : RPCert := ⟨par 934820969803 135692301954, Vp2⟩
def Np3 : RPCert := ⟨par 934780608179 135735339578, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 934840150615 / 10 ^ 12, t21 := 135671783142 / 10 ^ 12, κq := -20180812 / 10 ^ 12,
    κp := 21518812 / 10 ^ 12, m := 1 - 87104 / 10 ^ 12, bx := 1, br := 200 / 10 ^ 17, be := 367822 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10402 / 10 ^ 9, c2 := 706 / 10 ^ 13, c3 := 138 / 10 ^ 17 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 934841150615 / 10 ^ 12, t21 := 135670783142 / 10 ^ 12, κq := -20180812 / 10 ^ 12,
    κp := 21518812 / 10 ^ 12, m := 1 + 86563 / 10 ^ 12, bx := 1, br := 200 / 10 ^ 17, be := 367822 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10402 / 10 ^ 9, c2 := 706 / 10 ^ 13, c3 := 138 / 10 ^ 17 }

def Q : RCPar :=
  { toRPar := par 934840150615 135671783142, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := Bm2.L0,
    e1 := Bm2.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2184031523 / 10 ^ 9, 2028243095 / 10 ^ 9, 1656122742 / 10 ^ 9, 1388531772 / 10 ^ 9, 1232574819 / 10 ^ 9, 876138 / 10 ^ 6, 398790 / 10 ^ 6]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 427, sa := 45252173465, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 1533 / 10 ^ 2, ν2 := 1816 / 10 ^ 3,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.Bm2

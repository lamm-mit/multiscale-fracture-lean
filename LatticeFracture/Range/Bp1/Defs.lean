/-
The certificates of the box `Bp1` of periods: centre `1070536017757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9341079925` to `0.9341149975`).  Line
certificates at the switch times `934476996572 / 10^12` and `934477996572 / 10^12` of the centre, with the
direction `(-20169638, 21507638) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.Bp1.LData
import LatticeFracture.Range.Bp1.L4Data
import LatticeFracture.Range.Bp1.L5Data
import LatticeFracture.Range.Bp1.Vm0
import LatticeFracture.Range.Bp1.Vm1
import LatticeFracture.Range.Bp1.Vm2
import LatticeFracture.Range.Bp1.Vm3
import LatticeFracture.Range.Bp1.Vp0
import LatticeFracture.Range.Bp1.Vp1
import LatticeFracture.Range.Bp1.Vp2
import LatticeFracture.Range.Bp1.Vp3

namespace LatticeFracture.Range.Bp1

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 934537505486 135994498271, Vm0⟩
def Nm1 : RPCert := ⟨par 934497166210 136037513547, Vm1⟩
def Nm2 : RPCert := ⟨par 934456826934 136080528823, Vm2⟩
def Nm3 : RPCert := ⟨par 934416487658 136123544099, Vm3⟩
def Np0 : RPCert := ⟨par 934538505486 135993498271, Vp0⟩
def Np1 : RPCert := ⟨par 934498166210 136036513547, Vp1⟩
def Np2 : RPCert := ⟨par 934457826934 136079528823, Vp2⟩
def Np3 : RPCert := ⟨par 934417487658 136122544099, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 934476996572 / 10 ^ 12, t21 := 136059021185 / 10 ^ 12, κq := -20169638 / 10 ^ 12,
    κp := 21507638 / 10 ^ 12, m := 1 - 87120 / 10 ^ 12, bx := 1, br := 199 / 10 ^ 17, be := 367813 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10401 / 10 ^ 9, c2 := 705 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 934477996572 / 10 ^ 12, t21 := 136058021185 / 10 ^ 12, κq := -20169638 / 10 ^ 12,
    κp := 21507638 / 10 ^ 12, m := 1 + 86579 / 10 ^ 12, bx := 1, br := 199 / 10 ^ 17, be := 367813 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10401 / 10 ^ 9, c2 := 705 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Q : RCPar :=
  { toRPar := par 934476996572 136059021185, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := Bp1.L0,
    e1 := Bp1.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2184018499 / 10 ^ 9, 2028260688 / 10 ^ 9, 1656120551 / 10 ^ 9, 1388496643 / 10 ^ 9, 1232678282 / 10 ^ 9, 876336 / 10 ^ 6, 399102 / 10 ^ 6]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 427, sa := 45381237914, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 1531 / 10 ^ 2, ν2 := 1819 / 10 ^ 3,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.Bp1

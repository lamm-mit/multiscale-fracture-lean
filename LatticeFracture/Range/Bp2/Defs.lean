/-
The certificates of the box `Bp2` of periods: centre `1070544045757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9341009877` to `0.9341079925`).  Line
certificates at the switch times `934355989910 / 10^12` and `934356989910 / 10^12` of the centre, with the
direction `(-20165916, 21503916) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.Bp2.LData
import LatticeFracture.Range.Bp2.L4Data
import LatticeFracture.Range.Bp2.L5Data
import LatticeFracture.Range.Bp2.Vm0
import LatticeFracture.Range.Bp2.Vm1
import LatticeFracture.Range.Bp2.Vm2
import LatticeFracture.Range.Bp2.Vm3
import LatticeFracture.Range.Bp2.Vp0
import LatticeFracture.Range.Bp2.Vp1
import LatticeFracture.Range.Bp2.Vp2
import LatticeFracture.Range.Bp2.Vp3

namespace LatticeFracture.Range.Bp2

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 934416487658 136123544099, Vm0⟩
def Nm1 : RPCert := ⟨par 934376155826 136166551931, Vm1⟩
def Nm2 : RPCert := ⟨par 934335823994 136209559763, Vm2⟩
def Nm3 : RPCert := ⟨par 934295492162 136252567595, Vm3⟩
def Np0 : RPCert := ⟨par 934417487658 136122544099, Vp0⟩
def Np1 : RPCert := ⟨par 934377155826 136165551931, Vp1⟩
def Np2 : RPCert := ⟨par 934336823994 136208559763, Vp2⟩
def Np3 : RPCert := ⟨par 934296492162 136251567595, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 934355989910 / 10 ^ 12, t21 := 136188055847 / 10 ^ 12, κq := -20165916 / 10 ^ 12,
    κp := 21503916 / 10 ^ 12, m := 1 - 87126 / 10 ^ 12, bx := 1, br := 199 / 10 ^ 17, be := 367809 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10401 / 10 ^ 9, c2 := 705 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 934356989910 / 10 ^ 12, t21 := 136187055847 / 10 ^ 12, κq := -20165916 / 10 ^ 12,
    κp := 21503916 / 10 ^ 12, m := 1 + 86585 / 10 ^ 12, bx := 1, br := 199 / 10 ^ 17, be := 367809 / 10 ^ 5,
    bs := 226 / 10 ^ 12, c1 := 10401 / 10 ^ 9, c2 := 705 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Q : RCPar :=
  { toRPar := par 934355989910 136188055847, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := Bp2.L0,
    e1 := Bp2.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2184014116 / 10 ^ 9, 2028266374 / 10 ^ 9, 1656119251 / 10 ^ 9, 1388482920 / 10 ^ 9, 1232706855 / 10 ^ 9, 876390 / 10 ^ 6, 399181 / 10 ^ 6]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 427, sa := 45424244505, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 1531 / 10 ^ 2, ν2 := 1820 / 10 ^ 3,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.Bp2

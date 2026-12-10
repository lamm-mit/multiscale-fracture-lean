/-
The certificates of the box `Bp7` of periods: centre `1070584185757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9340659651` to `0.9340729694`).  Line
certificates at the switch times `933751291443 / 10^12` and `933752291443 / 10^12` of the centre, with the
direction `(-20147320, 21485320) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.Bp7.LData
import LatticeFracture.Range.Bp7.L4Data
import LatticeFracture.Range.Bp7.L5Data
import LatticeFracture.Range.Bp7.Vm0
import LatticeFracture.Range.Bp7.Vm1
import LatticeFracture.Range.Bp7.Vm2
import LatticeFracture.Range.Bp7.Vm3
import LatticeFracture.Range.Bp7.Vp0
import LatticeFracture.Range.Bp7.Vp1
import LatticeFracture.Range.Bp7.Vp2
import LatticeFracture.Range.Bp7.Vp3

namespace LatticeFracture.Range.Bp7

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 933811733403 136768438354, Vm0⟩
def Nm1 : RPCert := ⟨par 933771438763 136811408994, Vm1⟩
def Nm2 : RPCert := ⟨par 933731144123 136854379634, Vm2⟩
def Nm3 : RPCert := ⟨par 933690849483 136897350274, Vm3⟩
def Np0 : RPCert := ⟨par 933812733403 136767438354, Vp0⟩
def Np1 : RPCert := ⟨par 933772438763 136810408994, Vp1⟩
def Np2 : RPCert := ⟨par 933732144123 136853379634, Vp2⟩
def Np3 : RPCert := ⟨par 933691849483 136896350274, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 933751291443 / 10 ^ 12, t21 := 136832894314 / 10 ^ 12, κq := -20147320 / 10 ^ 12,
    κp := 21485320 / 10 ^ 12, m := 1 - 87152 / 10 ^ 12, bx := 1, br := 199 / 10 ^ 17, be := 367794 / 10 ^ 5,
    bs := 226 / 10 ^ 12, c1 := 10398 / 10 ^ 9, c2 := 704 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 933752291443 / 10 ^ 12, t21 := 136831894314 / 10 ^ 12, κq := -20147320 / 10 ^ 12,
    κp := 21485320 / 10 ^ 12, m := 1 + 86612 / 10 ^ 12, bx := 1, br := 199 / 10 ^ 17, be := 367794 / 10 ^ 5,
    bs := 226 / 10 ^ 12, c1 := 10398 / 10 ^ 9, c2 := 704 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Q : RCPar :=
  { toRPar := par 933751291443 136832894314, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := Bp7.L0,
    e1 := Bp7.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2183991991 / 10 ^ 9, 2028295123 / 10 ^ 9, 1656116205 / 10 ^ 9, 1388424376 / 10 ^ 9, 1232879951 / 10 ^ 9, 876723 / 10 ^ 6, 399705 / 10 ^ 6]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 428, sa := 45639165866, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 1531 / 10 ^ 2, ν2 := 1825 / 10 ^ 3,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.Bp7

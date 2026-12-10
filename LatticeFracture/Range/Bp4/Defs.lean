/-
The certificates of the box `Bp4` of periods: centre `1070560101757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9340869783` to `0.9340939830`).  Line
certificates at the switch times `934114043575 / 10^12` and `934115043575 / 10^12` of the centre, with the
direction `(-20158474, 21496474) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.Bp4.LData
import LatticeFracture.Range.Bp4.L4Data
import LatticeFracture.Range.Bp4.L5Data
import LatticeFracture.Range.Bp4.Vm0
import LatticeFracture.Range.Bp4.Vm1
import LatticeFracture.Range.Bp4.Vm2
import LatticeFracture.Range.Bp4.Vm3
import LatticeFracture.Range.Bp4.Vp0
import LatticeFracture.Range.Bp4.Vp1
import LatticeFracture.Range.Bp4.Vp2
import LatticeFracture.Range.Bp4.Vp3

namespace LatticeFracture.Range.Bp4

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 934174518997 136381568760, Vm0⟩
def Nm1 : RPCert := ⟨par 934134202049 136424561708, Vm1⟩
def Nm2 : RPCert := ⟨par 934093885101 136467554656, Vm2⟩
def Nm3 : RPCert := ⟨par 934053568153 136510547604, Vm3⟩
def Np0 : RPCert := ⟨par 934175518997 136380568760, Vp0⟩
def Np1 : RPCert := ⟨par 934135202049 136423561708, Vp1⟩
def Np2 : RPCert := ⟨par 934094885101 136466554656, Vp2⟩
def Np3 : RPCert := ⟨par 934054568153 136509547604, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 934114043575 / 10 ^ 12, t21 := 136446058182 / 10 ^ 12, κq := -20158474 / 10 ^ 12,
    κp := 21496474 / 10 ^ 12, m := 1 - 87136 / 10 ^ 12, bx := 1, br := 198 / 10 ^ 17, be := 367803 / 10 ^ 5,
    bs := 226 / 10 ^ 12, c1 := 10400 / 10 ^ 9, c2 := 704 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 934115043575 / 10 ^ 12, t21 := 136445058182 / 10 ^ 12, κq := -20158474 / 10 ^ 12,
    κp := 21496474 / 10 ^ 12, m := 1 + 86596 / 10 ^ 12, bx := 1, br := 198 / 10 ^ 17, be := 367803 / 10 ^ 5,
    bs := 226 / 10 ^ 12, c1 := 10400 / 10 ^ 9, c2 := 704 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Q : RCPar :=
  { toRPar := par 934114043575 136446058182, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := Bp4.L0,
    e1 := Bp4.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2184005237 / 10 ^ 9, 2028277699 / 10 ^ 9, 1656117904 / 10 ^ 9, 1388458704 / 10 ^ 9, 1232773894 / 10 ^ 9, 876517 / 10 ^ 6, 399379 / 10 ^ 6]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 427, sa := 45510235361, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 1531 / 10 ^ 2, ν2 := 1822 / 10 ^ 3,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.Bp4

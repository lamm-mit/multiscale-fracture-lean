/-
The certificates of the box `Bp5` of periods: centre `1070568129757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9340799738` to `0.9340869783`).  Line
certificates at the switch times `933993103888 / 10^12` and `933994103888 / 10^12` of the centre, with the
direction `(-20154755, 21492755) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.Bp5.LData
import LatticeFracture.Range.Bp5.L4Data
import LatticeFracture.Range.Bp5.L5Data
import LatticeFracture.Range.Bp5.Vm0
import LatticeFracture.Range.Bp5.Vm1
import LatticeFracture.Range.Bp5.Vm2
import LatticeFracture.Range.Bp5.Vm3
import LatticeFracture.Range.Bp5.Vp0
import LatticeFracture.Range.Bp5.Vp1
import LatticeFracture.Range.Bp5.Vp2
import LatticeFracture.Range.Bp5.Vp3

namespace LatticeFracture.Range.Bp5

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 934053568153 136510547604, Vm0⟩
def Nm1 : RPCert := ⟨par 934013258643 136553533114, Vm1⟩
def Nm2 : RPCert := ⟨par 933972949133 136596518624, Vm2⟩
def Nm3 : RPCert := ⟨par 933932639623 136639504134, Vm3⟩
def Np0 : RPCert := ⟨par 934054568153 136509547604, Vp0⟩
def Np1 : RPCert := ⟨par 934014258643 136552533114, Vp1⟩
def Np2 : RPCert := ⟨par 933973949133 136595518624, Vp2⟩
def Np3 : RPCert := ⟨par 933933639623 136638504134, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 933993103888 / 10 ^ 12, t21 := 136575025869 / 10 ^ 12, κq := -20154755 / 10 ^ 12,
    κp := 21492755 / 10 ^ 12, m := 1 - 87141 / 10 ^ 12, bx := 1, br := 198 / 10 ^ 17, be := 367800 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10399 / 10 ^ 9, c2 := 704 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 933994103888 / 10 ^ 12, t21 := 136574025869 / 10 ^ 12, κq := -20154755 / 10 ^ 12,
    κp := 21492755 / 10 ^ 12, m := 1 + 86601 / 10 ^ 12, bx := 1, br := 198 / 10 ^ 17, be := 367800 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10399 / 10 ^ 9, c2 := 704 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Q : RCPar :=
  { toRPar := par 933993103888 136575025869, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := Bp5.L0,
    e1 := Bp5.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2184000881 / 10 ^ 9, 2028283552 / 10 ^ 9, 1656116732 / 10 ^ 9, 1388446041 / 10 ^ 9, 1232804613 / 10 ^ 9, 876573 / 10 ^ 6, 399465 / 10 ^ 6]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 427, sa := 45553219631, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 1531 / 10 ^ 2, ν2 := 1823 / 10 ^ 3,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.Bp5

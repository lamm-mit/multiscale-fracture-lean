/-
The certificates of the box `B0` of periods: centre `1070527989757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9341149975` to `0.9341220025`).  Line
certificates at the switch times `934598025600 / 10^12` and `934599025600 / 10^12` of the centre, with the
direction `(-20173430, 21511430) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.B0.LData
import LatticeFracture.Range.B0.L4Data
import LatticeFracture.Range.B0.L5Data
import LatticeFracture.Range.B0.Vm0
import LatticeFracture.Range.B0.Vm1
import LatticeFracture.Range.B0.Vm2
import LatticeFracture.Range.B0.Vm3
import LatticeFracture.Range.B0.Vp0
import LatticeFracture.Range.B0.Vp1
import LatticeFracture.Range.B0.Vp2
import LatticeFracture.Range.B0.Vp3

namespace LatticeFracture.Range.B0

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 934658545890 135865429867, Vm0⟩
def Nm1 : RPCert := ⟨par 934618199030 135908452727, Vm1⟩
def Nm2 : RPCert := ⟨par 934577852170 135951475587, Vm2⟩
def Nm3 : RPCert := ⟨par 934537505310 135994498447, Vm3⟩
def Np0 : RPCert := ⟨par 934659545890 135864429867, Vp0⟩
def Np1 : RPCert := ⟨par 934619199030 135907452727, Vp1⟩
def Np2 : RPCert := ⟨par 934578852170 135950475587, Vp2⟩
def Np3 : RPCert := ⟨par 934538505310 135993498447, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 934598025600 / 10 ^ 12, t21 := 135929964157 / 10 ^ 12, κq := -20173430 / 10 ^ 12,
    κp := 21511430 / 10 ^ 12, m := 1 - 87122 / 10 ^ 12, bx := 1, br := 2 / 10 ^ 15, be := 367815 / 10 ^ 5,
    bs := 25 / 10 ^ 11, c1 := 104 / 10 ^ 7, c2 := 71 / 10 ^ 12, c3 := 14 / 10 ^ 16 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 934599025600 / 10 ^ 12, t21 := 135928964157 / 10 ^ 12, κq := -20173430 / 10 ^ 12,
    κp := 21511430 / 10 ^ 12, m := 1 + 86569 / 10 ^ 12, bx := 1, br := 2 / 10 ^ 15, be := 367815 / 10 ^ 5,
    bs := 25 / 10 ^ 11, c1 := 104 / 10 ^ 7, c2 := 71 / 10 ^ 12, c3 := 14 / 10 ^ 16 }

def Q : RCPar :=
  { toRPar := par 934598025600 135929964157, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := B0.L0,
    e1 := B0.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2184022827 / 10 ^ 9, 2028254560 / 10 ^ 9, 1656120847 / 10 ^ 9, 1388506916 / 10 ^ 9, 1232640374 / 10 ^ 9, 8763 / 10 ^ 4, 399 / 10 ^ 3]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 427, sa := 45338223960, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 154 / 10, ν2 := 182 / 100,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.B0

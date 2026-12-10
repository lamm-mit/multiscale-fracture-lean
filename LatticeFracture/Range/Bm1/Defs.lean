/-
The certificates of the box `Bm1` of periods: centre `1070519961757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9341220025` to `0.9341290077`).  Line
certificates at the switch times `934719076918 / 10^12` and `934720076918 / 10^12` of the centre, with the
direction `(-20177087, 21515087) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.Bm1.LData
import LatticeFracture.Range.Bm1.L4Data
import LatticeFracture.Range.Bm1.L5Data
import LatticeFracture.Range.Bm1.Vm0
import LatticeFracture.Range.Bm1.Vm1
import LatticeFracture.Range.Bm1.Vm2
import LatticeFracture.Range.Bm1.Vm3
import LatticeFracture.Range.Bm1.Vp0
import LatticeFracture.Range.Bm1.Vp1
import LatticeFracture.Range.Bm1.Vp2
import LatticeFracture.Range.Bm1.Vp3

namespace LatticeFracture.Range.Bm1

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 934779608179 135736339578, Vm0⟩
def Nm1 : RPCert := ⟨par 934739254005 135779369752, Vm1⟩
def Nm2 : RPCert := ⟨par 934698899831 135822399926, Vm2⟩
def Nm3 : RPCert := ⟨par 934658545657 135865430100, Vm3⟩
def Np0 : RPCert := ⟨par 934780608179 135735339578, Vp0⟩
def Np1 : RPCert := ⟨par 934740254005 135778369752, Vp1⟩
def Np2 : RPCert := ⟨par 934699899831 135821399926, Vp2⟩
def Np3 : RPCert := ⟨par 934659545657 135864430100, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 934719076918 / 10 ^ 12, t21 := 135800884839 / 10 ^ 12, κq := -20177087 / 10 ^ 12,
    κp := 21515087 / 10 ^ 12, m := 1 - 87110 / 10 ^ 12, bx := 1, br := 199 / 10 ^ 17, be := 367819 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10402 / 10 ^ 9, c2 := 705 / 10 ^ 13, c3 := 138 / 10 ^ 17 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 934720076918 / 10 ^ 12, t21 := 135799884839 / 10 ^ 12, κq := -20177087 / 10 ^ 12,
    κp := 21515087 / 10 ^ 12, m := 1 + 86569 / 10 ^ 12, bx := 1, br := 199 / 10 ^ 17, be := 367819 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10402 / 10 ^ 9, c2 := 705 / 10 ^ 13, c3 := 138 / 10 ^ 17 }

def Q : RCPar :=
  { toRPar := par 934719076918 135800884839, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := Bm1.L0,
    e1 := Bm1.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2184027286 / 10 ^ 9, 2028249027 / 10 ^ 9, 1656121761 / 10 ^ 9, 1388519639 / 10 ^ 9, 1232607440 / 10 ^ 9, 876201 / 10 ^ 6, 398889 / 10 ^ 6]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 427, sa := 45295202397, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 1532 / 10 ^ 2, ν2 := 1817 / 10 ^ 3,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.Bm1

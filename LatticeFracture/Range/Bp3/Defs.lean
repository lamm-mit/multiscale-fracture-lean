/-
The certificates of the box `Bp3` of periods: centre `1070552073757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9340939830` to `0.9341009877`).  Line
certificates at the switch times `934235005580 / 10^12` and `934236005580 / 10^12` of the centre, with the
direction `(-20162194, 21500194) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.Bp3.LData
import LatticeFracture.Range.Bp3.L4Data
import LatticeFracture.Range.Bp3.L5Data
import LatticeFracture.Range.Bp3.Vm0
import LatticeFracture.Range.Bp3.Vm1
import LatticeFracture.Range.Bp3.Vm2
import LatticeFracture.Range.Bp3.Vm3
import LatticeFracture.Range.Bp3.Vp0
import LatticeFracture.Range.Bp3.Vp1
import LatticeFracture.Range.Bp3.Vp2
import LatticeFracture.Range.Bp3.Vp3

namespace LatticeFracture.Range.Bp3

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 934295492162 136252567595, Vm0⟩
def Nm1 : RPCert := ⟨par 934255167774 136295567983, Vm1⟩
def Nm2 : RPCert := ⟨par 934214843386 136338568371, Vm2⟩
def Nm3 : RPCert := ⟨par 934174518998 136381568759, Vm3⟩
def Np0 : RPCert := ⟨par 934296492162 136251567595, Vp0⟩
def Np1 : RPCert := ⟨par 934256167774 136294567983, Vp1⟩
def Np2 : RPCert := ⟨par 934215843386 136337568371, Vp2⟩
def Np3 : RPCert := ⟨par 934175518998 136380568759, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 934235005580 / 10 ^ 12, t21 := 136317068177 / 10 ^ 12, κq := -20162194 / 10 ^ 12,
    κp := 21500194 / 10 ^ 12, m := 1 - 87131 / 10 ^ 12, bx := 1, br := 197 / 10 ^ 17, be := 367806 / 10 ^ 5,
    bs := 226 / 10 ^ 12, c1 := 10400 / 10 ^ 9, c2 := 705 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 934236005580 / 10 ^ 12, t21 := 136316068177 / 10 ^ 12, κq := -20162194 / 10 ^ 12,
    κp := 21500194 / 10 ^ 12, m := 1 + 86590 / 10 ^ 12, bx := 1, br := 197 / 10 ^ 17, be := 367806 / 10 ^ 5,
    bs := 227 / 10 ^ 12, c1 := 10400 / 10 ^ 9, c2 := 705 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Q : RCPar :=
  { toRPar := par 934235005580 136317068177, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := Bp3.L0,
    e1 := Bp3.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2184009601 / 10 ^ 9, 2028272143 / 10 ^ 9, 1656119267 / 10 ^ 9, 1388472407 / 10 ^ 9, 1232744800 / 10 ^ 9, 876464 / 10 ^ 6, 399300 / 10 ^ 6]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 427, sa := 45467243652, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 1531 / 10 ^ 2, ν2 := 1821 / 10 ^ 3,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.Bp3

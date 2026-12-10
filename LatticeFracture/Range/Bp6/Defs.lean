/-
The certificates of the box `Bp6` of periods: centre `1070576157757 / 10^12`, half-width
`4014000 / 10^12` (crack speeds from `0.9340729694` to `0.9340799738`).  Line
certificates at the switch times `933872186513 / 10^12` and `933873186513 / 10^12` of the centre, with the
direction `(-20151037, 21489037) / 10^12` of the two phase durations per unit of the parameter.
-/
import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.BoxTip
import LatticeFracture.Range.Bp6.LData
import LatticeFracture.Range.Bp6.L4Data
import LatticeFracture.Range.Bp6.L5Data
import LatticeFracture.Range.Bp6.Vm0
import LatticeFracture.Range.Bp6.Vm1
import LatticeFracture.Range.Bp6.Vm2
import LatticeFracture.Range.Bp6.Vm3
import LatticeFracture.Range.Bp6.Vp0
import LatticeFracture.Range.Bp6.Vp1
import LatticeFracture.Range.Bp6.Vp2
import LatticeFracture.Range.Bp6.Vp3

namespace LatticeFracture.Range.Bp6

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the phase durations `a1 / 10¹²` and `a2 / 10¹²`: phase A in `2⁴` substeps,
phase B in `2²` substeps, no tolerance. -/
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }

def Nm0 : RPCert := ⟨par 933932639624 136639504133, Vm0⟩
def Nm1 : RPCert := ⟨par 933892337550 136682482207, Vm1⟩
def Nm2 : RPCert := ⟨par 933852035476 136725460281, Vm2⟩
def Nm3 : RPCert := ⟨par 933811733402 136768438355, Vm3⟩
def Np0 : RPCert := ⟨par 933933639624 136638504133, Vp0⟩
def Np1 : RPCert := ⟨par 933893337550 136681482207, Vp1⟩
def Np2 : RPCert := ⟨par 933853035476 136724460281, Vp2⟩
def Np3 : RPCert := ⟨par 933812733402 136767438355, Vp3⟩

def Lm : LCert :=
  { n0 := Nm0, n1 := Nm1, n2 := Nm2, n3 := Nm3,
    τ1 := 933872186513 / 10 ^ 12, t21 := 136703971244 / 10 ^ 12, κq := -20151037 / 10 ^ 12,
    κp := 21489037 / 10 ^ 12, m := 1 - 87147 / 10 ^ 12, bx := 1, br := 198 / 10 ^ 17, be := 367797 / 10 ^ 5,
    bs := 226 / 10 ^ 12, c1 := 10399 / 10 ^ 9, c2 := 704 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Lp : LCert :=
  { n0 := Np0, n1 := Np1, n2 := Np2, n3 := Np3,
    τ1 := 933873186513 / 10 ^ 12, t21 := 136702971244 / 10 ^ 12, κq := -20151037 / 10 ^ 12,
    κp := 21489037 / 10 ^ 12, m := 1 + 86607 / 10 ^ 12, bx := 1, br := 198 / 10 ^ 17, be := 367797 / 10 ^ 5,
    bs := 226 / 10 ^ 12, c1 := 10399 / 10 ^ 9, c2 := 704 / 10 ^ 13, c3 := 137 / 10 ^ 17 }

def Q : RCPar :=
  { toRPar := par 933872186513 136703971244, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := Bp6.L0,
    e1 := Bp6.e0 }

/-- Bounds for the norms of the powers `2^k`, `k ≤ 6`, of the linear period map. -/
def Qb : List ℚ := [2183996427 / 10 ^ 9, 2028289069 / 10 ^ 9, 1656116401 / 10 ^ 9, 1388434344 / 10 ^ 9, 1232840857 / 10 ^ 9, 876644 / 10 ^ 6, 399578 / 10 ^ 6]

def Bx : BCert :=
  { Lm := Lm, Lp := Lp,
    C0 := 427, sa := 45596196465, sb := 10 ^ 12, θ := 612 / 1000, ν1 := 1531 / 10 ^ 2, ν2 := 1824 / 10 ^ 3,
    μ := 36 / 10 ^ 5 }

end LatticeFracture.Range.Bp6

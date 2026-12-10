/-
The certificates for the crack speed `9341185/10^7` (period `T = 2000000/1868237`), which is
1.868237 times the sound speed of the soft chain: contraction near the switch time
`0.9345985256`, point certificates at the ends `0.9345985252`, `0.9345985260` and the centre
of the bracket of switch times, and the sign certificate (17 substeps in phase A, 3 in phase B).
-/
import LatticeFracture.Range.Box
import LatticeFracture.Range.P0.LData
import LatticeFracture.Range.P0.VmData
import LatticeFracture.Range.P0.VpData
import LatticeFracture.Range.P0.VcData

namespace LatticeFracture.Range.P0

open LatticeFracture.Cert LatticeFracture.Range

/-- Parameters for the switch time `tn / 10¹⁰`, valid within `h`: phase A in `2⁴` substeps,
phase B (duration `T - τ`) in `2²` substeps. -/
def parAt (tn : ℕ) (h : ℚ) : RPar where
  B := 2 ^ 256
  S := 2 ^ 64
  ns := -1
  kA := 4
  kB := 2
  a1 := tn
  b1 := 16 * 10 ^ 10
  a2 := 2000000 * 10 ^ 10 - 1868237 * tn
  b2 := 1868237 * 10 ^ 10 * 4
  h := h

def Q0 : RCPar :=
  { toRPar := parAt 9345985256 (4 / 10 ^ 9), B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := L0,
    e1 := e0 }

def Cm : RPCert := ⟨parAt 9345985252 0, Vm⟩
def Cp : RPCert := ⟨parAt 9345985260 0, Vp⟩
def Cc : RPCert := ⟨parAt 9345985256 0, Vc⟩

def Cs : RSCert :=
  { V := Vc, S := 2 ^ 64, nA := 17, nB := 3, a1 := 9345985256, b1 := 17 * 10 ^ 10,
    a2 := 2000000 * 10 ^ 10 - 1868237 * 9345985256, b2 := 1868237 * 10 ^ 10 * 3,
    h := 4 / 10 ^ 10, eps0 := 1 / 10 ^ 11, lo0 := -170, n0 := 348 }

end LatticeFracture.Range.P0

/-
The three point certificates: both ends of the bracket of switch times (exact switch time,
`h = 0`) and the whole bracket (centre, `h = 2·10⁻¹⁰`).
-/
import LatticeFracture.Period.VmData
import LatticeFracture.Period.VpData
import LatticeFracture.Period.VcData

namespace LatticeFracture.Cert

/-- Parameters for the switch time `tn / 10¹³`, valid within `h`. -/
def parAt (tn : ℕ) (h : ℚ) : Par where
  B := 2 ^ 256
  S := 2 ^ 64
  a1 := tn
  b1 := 4 * 10 ^ 13
  a2 := 20 * 10 ^ 13 - 19 * tn
  b2 := 19 * 10 ^ 13 * 16
  h := h

def Cm : PCert := ⟨parAt 2230450065886 0, Vm⟩
def Cp : PCert := ⟨parAt 2230450069886 0, Vp⟩
def Cc : PCert := ⟨parAt 2230450067886 (2 / 10 ^ 10), Vc⟩

end LatticeFracture.Cert

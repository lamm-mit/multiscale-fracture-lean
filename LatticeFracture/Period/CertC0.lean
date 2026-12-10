/-
Kernel-checked certificate at the centre of the bracket (exact switch time
`0.2230450067886`), with the second-order bound for all switch times within `2·10⁻¹⁰`:
the approximate fixed point `Vc` is within `10⁻¹²` of every periodic orbit of the bracket.
-/
import LatticeFracture.Period.CertC
import LatticeFracture.Period.SwitchPert

namespace LatticeFracture.Cert

def Cc0 : PCert := ⟨parAt 2230450067886 0, Vc⟩

set_option maxRecDepth 100000 in
theorem Cc0_cert : (Cc0.okB (2 / 10 ^ 10) && decide (Cc0.epsB (2 / 10 ^ 10) ≤ 1 / 10 ^ 12)) = true := by
  decide +kernel

end LatticeFracture.Cert

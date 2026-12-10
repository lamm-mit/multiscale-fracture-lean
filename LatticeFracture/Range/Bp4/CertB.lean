/-
Kernel check for box `Bp4`: the rational inequalities that link the certificates.
-/
import LatticeFracture.Range.Bp4.CertS3

namespace LatticeFracture.Range.Bp4

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Bx_okB : Bx.okB = true := by decide +kernel

end LatticeFracture.Range.Bp4

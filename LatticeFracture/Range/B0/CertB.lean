/-
Kernel check for box `B0`: the rational inequalities that link the certificates.
-/
import LatticeFracture.Range.B0.CertS3

namespace LatticeFracture.Range.B0

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Bx_okB : Bx.okB = true := by decide +kernel

end LatticeFracture.Range.B0

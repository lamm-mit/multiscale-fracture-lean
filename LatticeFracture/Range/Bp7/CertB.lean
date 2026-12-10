/-
Kernel check for box `Bp7`: the rational inequalities that link the certificates.
-/
import LatticeFracture.Range.Bp7.CertS3

namespace LatticeFracture.Range.Bp7

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Bx_okB : Bx.okB = true := by decide +kernel

end LatticeFracture.Range.Bp7

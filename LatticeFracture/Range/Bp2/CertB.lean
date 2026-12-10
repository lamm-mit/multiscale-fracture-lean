/-
Kernel check for box `Bp2`: the rational inequalities that link the certificates.
-/
import LatticeFracture.Range.Bp2.CertS3

namespace LatticeFracture.Range.Bp2

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Bx_okB : Bx.okB = true := by decide +kernel

end LatticeFracture.Range.Bp2

/-
Kernel check for box `Bm2`: the rational inequalities that link the certificates.
-/
import LatticeFracture.Range.Bm2.CertS3

namespace LatticeFracture.Range.Bm2

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Bx_okB : Bx.okB = true := by decide +kernel

end LatticeFracture.Range.Bm2

/-
Kernel check for box `Bm3`: the rational inequalities that link the certificates.
-/
import LatticeFracture.Range.Bm3.CertS3

namespace LatticeFracture.Range.Bm3

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Bx_okB : Bx.okB = true := by decide +kernel

end LatticeFracture.Range.Bm3

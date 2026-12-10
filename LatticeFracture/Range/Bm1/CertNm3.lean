/-
Kernel check for box `Bm1`: point certificate at node 3 of the lower line, with the bounds
used by the line certificate.
-/
import LatticeFracture.Range.Bm1.CertNm2

namespace LatticeFracture.Range.Bm1

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Nm3_ok : LCert.nodeOK Nm3 Lm.m Lm.bx Lm.br Lm.be Lm.bs = true := by
  decide +kernel

end LatticeFracture.Range.Bm1

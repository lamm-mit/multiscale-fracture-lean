/-
Kernel check for box `Bp6`: point certificate at node 2 of the lower line, with the bounds
used by the line certificate.
-/
import LatticeFracture.Range.Bp6.CertNm1

namespace LatticeFracture.Range.Bp6

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Nm2_ok : LCert.nodeOK Nm2 Lm.m Lm.bx Lm.br Lm.be Lm.bs = true := by
  decide +kernel

end LatticeFracture.Range.Bp6

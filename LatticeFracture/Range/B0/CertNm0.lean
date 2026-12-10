/-
Kernel check for box `B0`: point certificate at node 0 of the lower line, with the bounds
used by the line certificate.
-/
import LatticeFracture.Range.B0.CertQD

namespace LatticeFracture.Range.B0

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Nm0_ok : LCert.nodeOK Nm0 Lm.m Lm.bx Lm.br Lm.be Lm.bs = true := by
  decide +kernel

end LatticeFracture.Range.B0

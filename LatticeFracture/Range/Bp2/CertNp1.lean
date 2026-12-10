/-
Kernel check for box `Bp2`: point certificate at node 1 of the upper line, with the bounds
used by the line certificate.
-/
import LatticeFracture.Range.Bp2.CertNp0

namespace LatticeFracture.Range.Bp2

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Np1_ok : LCert.nodeOK Np1 Lp.m Lp.bx Lp.br Lp.be Lp.bs = true := by
  decide +kernel

end LatticeFracture.Range.Bp2

/-
Kernel check for box `Bp1`: point certificate at node 2 of the upper line, with the bounds
used by the line certificate.
-/
import LatticeFracture.Range.Bp1.CertNp1

namespace LatticeFracture.Range.Bp1

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Np2_ok : LCert.nodeOK Np2 Lp.m Lp.bx Lp.br Lp.be Lp.bs = true := by
  decide +kernel

end LatticeFracture.Range.Bp1

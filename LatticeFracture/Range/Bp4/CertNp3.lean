/-
Kernel check for box `Bp4`: point certificate at node 3 of the upper line, with the bounds
used by the line certificate.
-/
import LatticeFracture.Range.Bp4.CertNp2

namespace LatticeFracture.Range.Bp4

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Np3_ok : LCert.nodeOK Np3 Lp.m Lp.bx Lp.br Lp.be Lp.bs = true := by
  decide +kernel

end LatticeFracture.Range.Bp4

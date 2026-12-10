/-
Kernel check for box `Bm4`: point certificate at node 0 of the upper line, with the bounds
used by the line certificate.
-/
import LatticeFracture.Range.Bm4.CertNm3

namespace LatticeFracture.Range.Bm4

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Np0_ok : LCert.nodeOK Np0 Lp.m Lp.bx Lp.br Lp.be Lp.bs = true := by
  decide +kernel

end LatticeFracture.Range.Bm4

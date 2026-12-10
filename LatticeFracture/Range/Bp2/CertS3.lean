/-
Kernel check for box `Bp2`: sign certificate with tightened thresholds at node 3 of the lower
line.
-/
import LatticeFracture.Range.Bp2.CertS2

namespace LatticeFracture.Range.Bp2

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem S3_ok : (signCert Nm3 Bx.sa Bx.sb).okG (tighten Bx.μ rchecks) 249 = true := by
  decide +kernel

end LatticeFracture.Range.Bp2

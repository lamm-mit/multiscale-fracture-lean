/-
Kernel check for box `Bp5`: sign certificate with tightened thresholds at node 0 of the lower
line.
-/
import LatticeFracture.Range.Bp5.CertV

namespace LatticeFracture.Range.Bp5

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem S0_ok : (signCert Nm0 Bx.sa Bx.sb).okG (tighten Bx.μ rchecks) 249 = true := by
  decide +kernel

end LatticeFracture.Range.Bp5

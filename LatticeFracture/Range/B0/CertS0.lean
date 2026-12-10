/-
Kernel check for box `B0`: sign certificate with tightened thresholds at node 0 of the lower
line.
-/
import LatticeFracture.Range.B0.CertV

namespace LatticeFracture.Range.B0

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem S0_ok : (signCert Nm0 Bx.sa Bx.sb).okG (tighten Bx.μ rchecks) 249 = true := by
  decide +kernel

end LatticeFracture.Range.B0

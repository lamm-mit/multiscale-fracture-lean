/-
Kernel check for box `Bp4`: sign certificate with tightened thresholds at node 2 of the lower
line.
-/
import LatticeFracture.Range.Bp4.CertS1

namespace LatticeFracture.Range.Bp4

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem S2_ok : (signCert Nm2 Bx.sa Bx.sb).okG (tighten Bx.μ rchecks) 249 = true := by
  decide +kernel

end LatticeFracture.Range.Bp4

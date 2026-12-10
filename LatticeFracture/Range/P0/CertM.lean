/-
Kernel-checked point certificate at the lower end 0.9345985252 of the bracket of switch times:
the strain of the switching bond is below the threshold.
-/
import LatticeFracture.Range.P0.CertB

namespace LatticeFracture.Range.P0

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Cm_cert : (Cm.ok && decide (Cm.sv + Cm.sb ≤ 1)) = true := by decide +kernel

end LatticeFracture.Range.P0

/-
Kernel-checked point certificate at the upper end 0.9345985260 of the bracket of switch times:
the strain of the switching bond is above the threshold.
-/
import LatticeFracture.Range.P0.CertM

namespace LatticeFracture.Range.P0

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Cp_cert : (Cp.ok && decide (1 ≤ Cp.sv - Cp.sb)) = true := by decide +kernel

end LatticeFracture.Range.P0

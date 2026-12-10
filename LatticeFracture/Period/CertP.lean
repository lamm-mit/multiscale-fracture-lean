/-
Kernel-checked certificate at the upper end of the bracket, `τ₊ = 0.2230450069886`: the strain
of bond `-2` at the switch is above the threshold.
-/
import LatticeFracture.Period.CertM

namespace LatticeFracture.Cert

set_option maxRecDepth 100000 in
theorem Cp_cert : (Cp.ok && decide (1 < Cp.sv - Cp.sb)) = true := by decide +kernel

end LatticeFracture.Cert

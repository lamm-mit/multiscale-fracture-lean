/-
Kernel-checked certificate at the lower end of the bracket, `τ₋ = 0.2230450065886`: the strain
of bond `-2` at the switch is below the threshold.
-/
import LatticeFracture.Period.BracketDefs
import LatticeFracture.Period.Cert32B

namespace LatticeFracture.Cert

set_option maxRecDepth 100000 in
theorem Cm_cert : (Cm.ok && decide (Cm.sv + Cm.sb < 1)) = true := by decide +kernel

end LatticeFracture.Cert

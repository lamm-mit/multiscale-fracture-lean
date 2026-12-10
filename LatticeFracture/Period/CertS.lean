/-
Kernel check of the sign certificate.
-/
import LatticeFracture.Period.CertC0
import LatticeFracture.Period.LocDefs

namespace LatticeFracture.Cert

set_option maxRecDepth 100000 in
theorem Cs_ok : Cs.ok = true := by decide +kernel

end LatticeFracture.Cert

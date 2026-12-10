/-
Kernel check for box `Bp7`: bounds for the coefficients of the cubic interpolants of the node
vectors on the two lines.
-/
import LatticeFracture.Range.Bp7.CertNp3

namespace LatticeFracture.Range.Bp7

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Lm_okV : Lm.okV = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem Lp_okV : Lp.okV = true := by decide +kernel

end LatticeFracture.Range.Bp7

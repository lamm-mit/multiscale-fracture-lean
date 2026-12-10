/-
Kernel check for box `Bm3`: bounds for the coefficients of the cubic interpolants of the node
vectors on the two lines.
-/
import LatticeFracture.Range.Bm3.CertNp3

namespace LatticeFracture.Range.Bm3

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Lm_okV : Lm.okV = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem Lp_okV : Lp.okV = true := by decide +kernel

end LatticeFracture.Range.Bm3

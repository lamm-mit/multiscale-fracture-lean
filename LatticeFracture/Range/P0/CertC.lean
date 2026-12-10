/-
Kernel-checked certificate at the centre 0.9345985256 of the bracket, with the second-order
bound for all switch times within 4·10⁻¹⁰: the approximate fixed point `Vc` is within 10⁻¹¹ of
every periodic orbit of the bracket.
-/
import LatticeFracture.Range.P0.CertP

namespace LatticeFracture.Range.P0

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Cc_cert :
    (Cc.okB (4 / 10 ^ 10) && decide (Cc.epsB (4 / 10 ^ 10) ≤ 1 / 10 ^ 11)) = true := by
  decide +kernel

end LatticeFracture.Range.P0

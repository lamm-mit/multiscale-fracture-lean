/-
Kernel-checked certificate on the whole bracket (centre `0.2230450067886`, half-width
`2·10⁻¹⁰`): distance of the approximate fixed point `Vc` to the periodic orbit.
-/
import LatticeFracture.Period.CertP

namespace LatticeFracture.Cert

set_option maxRecDepth 100000 in
theorem Cc_cert : (Cc.ok && decide (Cc.eps ≤ 2 / 10 ^ 5)) = true := by decide +kernel

end LatticeFracture.Cert

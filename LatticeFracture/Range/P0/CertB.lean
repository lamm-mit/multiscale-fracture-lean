/-
Kernel-checked certificate, stage B (speed 9341185/10^7): five squarings of the coarse table.
32 periods of the linear period map contract in the weighted maximum norm.
-/
import LatticeFracture.Range.P0.CertA

namespace LatticeFracture.Range.P0

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Q0_okC : RCPar.okC Q0 = true := by decide +kernel

end LatticeFracture.Range.P0

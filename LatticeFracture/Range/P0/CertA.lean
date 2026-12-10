/-
Kernel-checked certificate, stage A (speed 9341185/10^7): the fine period-map table (base 2^256,
scale 2^64), valid for switch times within 4·10⁻⁹ of 0.9345985256, and its coarse copy `L0`.
-/
import LatticeFracture.Range.P0.Defs

namespace LatticeFracture.Range.P0

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Q0_okA : Q0.okA = true := by decide +kernel

end LatticeFracture.Range.P0

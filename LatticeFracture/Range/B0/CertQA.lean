/-
Kernel check for box `B0`: the coarse table of the linear period map at the centre of the
lower line is the rounded fine table.
-/
import LatticeFracture.Range.B0.Defs

namespace LatticeFracture.Range.B0

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Q_okA : Q.okA = true := by decide +kernel

end LatticeFracture.Range.B0

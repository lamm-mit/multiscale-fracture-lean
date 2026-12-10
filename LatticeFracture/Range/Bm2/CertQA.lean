/-
Kernel check for box `Bm2`: the coarse table of the linear period map at the centre of the
lower line is the rounded fine table.
-/
import LatticeFracture.Range.Bm2.Defs

namespace LatticeFracture.Range.Bm2

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Q_okA : Q.okA = true := by decide +kernel

end LatticeFracture.Range.Bm2

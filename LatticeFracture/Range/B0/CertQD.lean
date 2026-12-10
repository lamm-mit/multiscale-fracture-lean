/-
Kernel check for box `B0`: one squaring from the second checkpoint table, with the bound for
the norm of the 64th power of the linear period map.
-/
import LatticeFracture.Range.B0.CertQC

namespace LatticeFracture.Range.B0

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Q_okTop : okTop Q.SC L5 e5 (Qb.getD 6 0) = true := by decide +kernel

end LatticeFracture.Range.B0

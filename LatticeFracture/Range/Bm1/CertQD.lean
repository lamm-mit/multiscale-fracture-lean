/-
Kernel check for box `Bm1`: one squaring from the second checkpoint table, with the bound for
the norm of the 64th power of the linear period map.
-/
import LatticeFracture.Range.Bm1.CertQC

namespace LatticeFracture.Range.Bm1

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Q_okTop : okTop Q.SC L5 e5 (Qb.getD 6 0) = true := by decide +kernel

end LatticeFracture.Range.Bm1

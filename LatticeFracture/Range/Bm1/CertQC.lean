/-
Kernel check for box `Bm1`: one squaring from the first checkpoint table to the second, with
the bound for the norm of the 32nd power of the linear period map.
-/
import LatticeFracture.Range.Bm1.CertQB

namespace LatticeFracture.Range.Bm1

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Q_okS : okS Q.SC L4 e4 L5 e5 (Qb.getD 5 0) = true := by decide +kernel

end LatticeFracture.Range.Bm1

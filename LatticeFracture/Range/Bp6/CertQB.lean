/-
Kernel check for box `Bp6`: four squarings of the coarse table, with bounds for the norms of
the powers `2^k`, `k ≤ 4`, of the linear period map, and the checkpoint table.
-/
import LatticeFracture.Range.Bp6.CertQA

namespace LatticeFracture.Range.Bp6

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Q_okLo : RCPar.okLo Q Qb L4 e4 = true := by decide +kernel

end LatticeFracture.Range.Bp6

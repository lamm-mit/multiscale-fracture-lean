/-
Kernel-checked certificate, stage B: five squarings of the coarse table.  32 periods of the
linear period map contract in the weighted maximum norm.
-/
import LatticeFracture.Period.Cert32

namespace LatticeFracture.Cert

set_option maxRecDepth 100000 in
theorem Q0_okN : (Q0.okN 5 && Q0.okN 4 && Q0.okN 3 && Q0.okN 2 && Q0.okN 1 && Q0.okN 0
    && decide (Q0.nb 5 ≤ 807 / 1000)
    && decide (Q0.nb 0 ≤ 2197 / 1000 ∧ Q0.nb 1 ≤ 2018 / 1000 ∧ Q0.nb 2 ≤ 1672 / 1000
      ∧ Q0.nb 3 ≤ 1420 / 1000 ∧ Q0.nb 4 ≤ 1245 / 1000)) = true := by
  decide +kernel

end LatticeFracture.Cert

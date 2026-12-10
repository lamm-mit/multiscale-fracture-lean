/-
Kernel-checked sign certificate: the window inequalities on all 20 substeps of the period, and
the enclosure of the tip displacement.
-/
import LatticeFracture.Range.P0.CertC

namespace LatticeFracture.Range.P0

open LatticeFracture.Cert LatticeFracture.Range

set_option maxRecDepth 100000 in
theorem Cs_ok : Cs.ok = true := by decide +kernel

theorem Vc_tip :
    -65000019 * 2 ^ 64 < 10 ^ 8 * Vc.rsum 1 ∧ 10 ^ 8 * Vc.rsum 1 < -65000018 * 2 ^ 64 := by
  decide +kernel

end LatticeFracture.Range.P0

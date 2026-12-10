/-
Kernel-checked certificate, stage A: the fine period-map table (base `2^256`, scale `2^64`),
valid uniformly for switch times within 4·10⁻⁹ of 0.2230450068, and its coarse copy `L0`.
-/
import LatticeFracture.Period.Cert32Data

namespace LatticeFracture.Cert

/-- Parameters: substeps `τ/4` and `(T - τ)/16` with `τ₀ = 0.2230450068`, `T = 20/19`;
half-width `4·10⁻⁹` in the switch time. -/
def Q0 : CPar where
  B := 2 ^ 256
  S := 2 ^ 64
  a1 := 2230450068
  b1 := 40000000000
  a2 := 200000000000 - 19 * 2230450068
  b2 := 19 * 10000000000 * 16
  h := 4 / 10 ^ 9
  B' := 2 ^ 96
  SC := 2 ^ 24
  c := 2 ^ 40
  L := L0
  e1 := e0

set_option maxRecDepth 100000 in
theorem Q0_okA : Q0.okA = true := by decide +kernel

end LatticeFracture.Cert

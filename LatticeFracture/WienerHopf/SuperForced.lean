/-
# The supersonic tip solver as a `TipSolver`

With this instance the real-space theory of `GenForcedEq` applies to the supersonic tip:
for a bounded compactly supported forcing `f`, `Y = W + Z` solves

`b Y'' = k₁ Δ₂Y - k_p Y₊ + (k - k₁) Δ₂Y₊ + f`

(soft chain `k₁` behind, stiff chain `k` and glue ahead of the tip), off a finite set.
-/
import LatticeFracture.WienerHopf.SuperLinear
import LatticeFracture.WienerHopf.GenForcedEq

namespace LatticeFracture

open Complex MeasureTheory Set Filter Topology

variable {k k₁ b kp ζ₁ s Bt q0 : ℝ} {Lp Lm : ℂ → ℂ}

/-- The supersonic solver is a tip solver of the soft chain with zero viscosity. -/
theorem SupWH.tipSolver (W : SupWH k k₁ b kp ζ₁ s Bt q0 Lp Lm) (hK : k₁ ≤ k) :
    TipSolver k₁ b kp 0 (k - k₁) s (q0 * s ^ 2 / 16) (supP k₁ b ζ₁ Lp Lm) (supN k₁ b ζ₁ Lm)
      (fun Nf => Nf + 8 * (k - k₁) * supCp ζ₁ s Bt q0 Nf) (supCp ζ₁ s Bt q0)
      (supCn ζ₁ s Bt q0) :=
  ⟨W.hk₁, W.hb, W.hkp, le_rfl, sub_nonneg.mpr hK, W.hs, W.hsh, fun hF => W.pair hK hF⟩

end LatticeFracture

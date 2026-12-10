/-
# The speed interval `0.974 ≤ w/c ≤ 0.976`: location of the roots

For glue `k/10` and `0.948676 k ≤ b ≤ 0.952576 k` (that is `0.974² ≤ b/k ≤ 0.976²`):
`0.7616 < ξ₁ < 0.7932` and `1.2082 < ζ₁ < 1.2222`.
-/
import LatticeFracture.Analytic.RootBounds
import LatticeFracture.WienerHopf.SupKernel

namespace LatticeFracture

open Set Real

/-- The data of the speed interval around `w/c = 0.975`. -/
structure Piece975 (k b kp ξ₁ ζ₁ β : ℝ) : Prop where
  S : SupKData k b kp ξ₁ ζ₁ β
  hb1 : 948676 / 1000000 * k ≤ b
  hb2 : b ≤ 952576 / 1000000 * k

variable {k b kp ξ₁ ζ₁ β : ℝ}

theorem Piece975.xi_gt (P : Piece975 k b kp ξ₁ ζ₁ β) : 7616 / 10000 < ξ₁ := by
  have hk := P.S.kd.hk
  refine P.S.kd.xi_gt ?_
  have hc := cos_le_octic (x := 7616 / 10000) (by norm_num)
  have h2 := P.hb2
  norm_num at hc ⊢
  nlinarith

theorem Piece975.xi_lt (P : Piece975 k b kp ξ₁ ζ₁ β) : ξ₁ < 7932 / 10000 := by
  have hk := P.S.kd.hk
  refine P.S.kd.xi_lt (by norm_num) ?_
  have hc := cos_ge_sextic (x := 7932 / 10000) (by norm_num)
  have h1 := P.hb1
  norm_num at hc ⊢
  nlinarith

theorem Piece975.zeta_gt (P : Piece975 k b kp ξ₁ ζ₁ β) : 12082 / 10000 < ζ₁ := by
  have hk := P.S.kd.hk
  have hN := P.S.hN
  refine P.S.kd.zeta_gt ?_
  have hc := cos_le_octic (x := 12082 / 10000) (by norm_num)
  have h2 := P.hb2
  norm_num at hc ⊢
  nlinarith

theorem Piece975.zeta_lt (P : Piece975 k b kp ξ₁ ζ₁ β) : ζ₁ < 12222 / 10000 := by
  have hk := P.S.kd.hk
  have hN := P.S.hN
  refine P.S.kd.zeta_lt (by norm_num) ?_
  have hc := cos_ge_sextic (x := 12222 / 10000) (by norm_num)
  have h1 := P.hb1
  norm_num at hc ⊢
  nlinarith

end LatticeFracture

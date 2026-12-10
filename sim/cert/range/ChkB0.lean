import LatticeFracture.Range.B0.Defs
open LatticeFracture.Cert LatticeFracture.Range LatticeFracture.Range.B0
def fmt (q : ℚ) (s : ℕ) : String := toString (q * 10 ^ s).ceil ++ "e-" ++ toString s
def main : IO Unit := do
  for L in [Lm, Lp] do
    IO.println s!"okV {L.okV} okR {L.okR} c1 {fmt ((L.T1.rsMax : ℚ) / (48 * L.S)) 16} c2 {fmt ((L.T2.rsMax : ℚ) / (16 * L.S)) 16} c3 {fmt ((L.T3.rsMax : ℚ) / (48 * L.S)) 18}"
    IO.println s!"  res {fmt L.res 18} sdev {fmt L.sdev 14} Bz.r {fmt L.Bz.r 20} BG.r {fmt L.BG.r 20} Bz.sup {fmt L.Bz.sup 6} X.lip {fmt L.X.lip 10} N1 {fmt L.N1 8}"
  let c := Bx
  IO.println s!"okB {c.okB} dM {fmt c.dM 8} C0dM {fmt (c.C0 * c.dM) 6} rhs {fmt (1410 * (1 - c.C0 * c.dM)) 3} d {fmt c.d 10} epsL {fmt (c.Lm.epsL c.hb) 10} qm {fmt c.qm 10} bmax {fmt c.bmax 8}"
  IO.println s!"strain m {fmt (c.Lm.m + c.Lm.sdev + 8 / 3 * (BCert.NA c.Lm * (1410 * c.Lm.res)) - 1) 12} p {fmt (c.Lp.m - c.Lp.sdev - 8 / 3 * (BCert.NA c.Lp * (1410 * c.Lp.res)) - 1) 12}"
  IO.println s!"fl bmax {fmt (fl c.bmax) 5} fl θ {fmt (fl c.θ) 4} nodes {fmt (fl (c.Lm.τ1 + c.Lm.κq * (-3) - c.θ) * c.Lm.be) 4} {fmt (fl (c.Lm.τ1 + c.Lm.κq * 3 - c.θ) * c.Lm.be) 4}"
  IO.println s!"mu lhs {fmt (c.ν2 * ((1 + 2 * (c.qm * (437 / 100))) * (5 * (c.qm * (437 / 100)) ^ 2 * (c.ν1 * (c.Lm.bx + c.d)) + c.qm * (3 / 4) * ((c.Lm.bs + |c.Lm.m - 1|) + 8 / 3 * (c.ν1 * c.d) + 16 / 3 * (c.qm * (437 / 100)) * (c.ν1 * (c.Lm.bx + c.d))) + c.ν1 * c.d))) 8}"
#eval main

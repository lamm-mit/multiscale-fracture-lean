import LatticeFracture.Range.BoxLine
import LatticeFracture.Range.B0.LData
import LatticeFracture.Range.B0.Vm0
import LatticeFracture.Range.B0.Vm1
import LatticeFracture.Range.B0.Vm2
import LatticeFracture.Range.B0.Vm3
import LatticeFracture.Range.B0.Vp0
import LatticeFracture.Range.B0.Vp1
import LatticeFracture.Range.B0.Vp2
import LatticeFracture.Range.B0.Vp3
open LatticeFracture.Cert LatticeFracture.Range LatticeFracture.Range.B0
def par (a1 a2 : ℕ) : RPar :=
  { B := 2 ^ 256, S := 2 ^ 64, ns := -1, kA := 4, kB := 2, a1 := a1, b1 := 16 * 10 ^ 12,
    a2 := a2, b2 := 4 * 10 ^ 12, h := 0 }
def ns : List (String × RPCert) := [
  ("m0", ⟨par 934658545890 135865429867, Vm0⟩), ("m1", ⟨par 934618199030 135908452727, Vm1⟩),
  ("m2", ⟨par 934577852170 135951475587, Vm2⟩), ("m3", ⟨par 934537505310 135994498447, Vm3⟩),
  ("p0", ⟨par 934659545890 135864429867, Vp0⟩), ("p1", ⟨par 934619199030 135907452727, Vp1⟩),
  ("p2", ⟨par 934578852170 135950475587, Vp2⟩), ("p3", ⟨par 934538505310 135993498447, Vp3⟩)]
def fmt (q : ℚ) (s : ℕ) : String := toString (q * 10 ^ s).ceil ++ "e-" ++ toString s
def Q : RCPar := { toRPar := par 934598025600 135929964157, B' := 2 ^ 96, SC := 2 ^ 24, c := 2 ^ 40, L := B0.L0, e1 := B0.e0 }
def main : IO Unit := do
  for (nm, n) in ns do
    IO.println s!"{nm} ok {n.ok} xn {fmt n.xn 12} res {fmt n.res 22} e {fmt ((n.P.E1.T.nrmF : ℚ) / n.P.S + n.P.E1.err) 12} sv-1 {fmt (n.sv - 1) 20} e1xn {fmt (8 / 3 * (n.P.E1.err * n.xn)) 20}"
  IO.println s!"okA {Q.okA}"
  for k in List.range 8 do
    IO.println s!"k {k} okN {Q.okN k} nb {fmt (Q.nb k) 9}"
#eval main

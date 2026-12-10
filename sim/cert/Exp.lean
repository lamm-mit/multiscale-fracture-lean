import LatticeFracture.Period.Contract
open LatticeFracture.Cert
/-- Dump a table as text: header line, then one line per row with signed entries. -/
def dumpTab (T : Tab) : String :=
  s!"{T.len} {T.off} {T.lo} {T.rows.length}\n" ++
  String.intercalate "\n" (T.rows.map fun r =>
    String.intercalate " " ((List.range T.len).map fun j => toString (rowZg T.B T.len r j))) ++ "\n"
def mkPar (tn td hn : ℕ) : Par where   -- τ₀ = tn / td, h = hn / 10^13
  B := 2 ^ 256
  S := 2 ^ 64
  a1 := tn
  b1 := 4 * td
  a2 := 20 * td - 19 * tn
  b2 := 19 * td * 16
  h := (hn : ℚ) / 10 ^ 13
def run (tn td hn : ℕ) (tag : String) : IO Unit := do
  let P := mkPar tn td hn
  IO.FS.writeFile s!"/tmp/ktest/M_{tag}.txt" (dumpTab P.M.T)
  IO.FS.writeFile s!"/tmp/ktest/E1_{tag}.txt" (dumpTab P.E1.T)
  IO.println s!"{tag} okM {P.okM} errM {(P.M.err * 10^20).floor} errE1 {(P.E1.err * 10^20).floor} nrmE1 {((P.E1.T.nrmF : ℚ) / P.S * 10^6).floor} nrmM {((P.M.T.nrmF : ℚ) / P.S * 10^6).floor}"
#eval run 2230450068 10000000000 0 "c"
#eval run 2230450028 10000000000 0 "m"
#eval run 2230450108 10000000000 0 "p"

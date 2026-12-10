import LatticeFracture.Range.Resolvent
import LatticeFracture.Range.B0.LData
open LatticeFracture.Cert LatticeFracture.Range
def hex (n : ℕ) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
def tabSrc (T : Tab) : String :=
  "{ B := " ++ hex T.B ++ ", len := " ++ toString T.len ++ ", off := " ++ toString T.off ++
  ", lo := " ++ toString T.lo ++ ",\n    rows := [\n" ++
  String.intercalate ",\n" (T.rows.map fun r => "      (" ++ hex r.1 ++ ", " ++ hex r.2 ++ ")") ++ "] }"
def Q : RCPar where
  B := 2 ^ 256
  S := 2 ^ 64
  ns := -1
  kA := 4
  kB := 2
  a1 := 934598025600
  b1 := 16 * 10 ^ 12
  a2 := 135929964157
  b2 := 4 * 10 ^ 12
  h := 0
  B' := 2 ^ 96
  SC := 2 ^ 24
  c := 2 ^ 40
  L := B0.L0
  e1 := B0.e0
def fmt (q : ℚ) (s : ℕ) : String := toString (q * 10 ^ s).ceil ++ "e-" ++ toString s
def main : IO Unit := do
  let n4 := Q.N 4
  let e4n := (n4.err * 10^7).ceil
  IO.FS.writeFile "/root/work/LatticeFracture/LatticeFracture/Range/B0/L4Data.lean"
    ("/-\nGenerated data: checkpoint of the contraction certificate of box B0, the coarse table (scale 2^24,\nbase 2^96) of the 16th power of the linear period map.  It is checked against the chain of\nsquarings in `CertQB`.\n-/\nimport LatticeFracture.Range.Contract\n\nnamespace LatticeFracture.Range.B0\n\nopen LatticeFracture.Cert\n\ndef L4 : Tab :=\n  "
      ++ tabSrc n4.T ++ "\n\ndef e4 : ℚ := " ++ toString e4n ++ " / 10 ^ 7\n\nend LatticeFracture.Range.B0\n")
  IO.println s!"ok {n4.ok} err {fmt n4.err 9} rows {n4.T.rows.length} len {n4.T.len}"
  let s : AState := ⟨n4.T, e4n / 10 ^ 7, true⟩
  let n5 := sqN Q.SC s 1
  let e5n := (n5.err * 10^7).ceil
  IO.FS.writeFile "/root/work/LatticeFracture/LatticeFracture/Range/B0/L5Data.lean"
    ("/-\nGenerated data: second checkpoint of the contraction certificate of box B0, the coarse table\n(scale 2^24, base 2^96) of the 32nd power of the linear period map.  It is checked against the\nsquare of the first checkpoint in `CertQC`.\n-/\nimport LatticeFracture.Range.Contract\n\nnamespace LatticeFracture.Range.B0\n\nopen LatticeFracture.Cert\n\ndef L5 : Tab :=\n  "
      ++ tabSrc n5.T ++ "\n\ndef e5 : ℚ := " ++ toString e5n ++ " / 10 ^ 7\n\nend LatticeFracture.Range.B0\n")
  IO.println s!"n5 ok {n5.ok} err {fmt n5.err 9} nrmOK {n5.T.nrmOK n5.T (2 ^ 28 - 1) (2 ^ 28 - 1)} nb5 {fmt ((n5.T.nrmF : ℚ) / Q.SC + e5n / 10 ^ 7) 9}"
  let s5 : AState := ⟨n5.T, e5n / 10 ^ 7, true⟩
  IO.println s!"top {okTop Q.SC n5.T (e5n / 10 ^ 7) (399 / 1000)} nb6 {fmt (sqNb Q.SC s5 1) 9}"
#eval main

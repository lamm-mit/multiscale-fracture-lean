import LatticeFracture.Range.Contract
open LatticeFracture.Cert LatticeFracture.Range
def hex (n : ℕ) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
def tabSrc (T : Tab) : String :=
  "{ B := " ++ hex T.B ++ ", len := " ++ toString T.len ++ ", off := " ++ toString T.off ++
  ", lo := " ++ toString T.lo ++ ",\n    rows := [\n" ++
  String.intercalate ",\n" (T.rows.map fun r => "      (" ++ hex r.1 ++ ", " ++ hex r.2 ++ ")") ++ "] }"
def Qp : RCPar where
  B := 2 ^ 256
  S := 2 ^ 64
  ns := -1
  kA := 4
  kB := 2
  a1 := 9345985256
  b1 := 16 * 10 ^ 10
  a2 := 2000000 * 10 ^ 10 - 1868237 * 9345985256
  b2 := 1868237 * 10 ^ 10 * 4
  h := 4 / 10 ^ 9
  B' := 2 ^ 96
  SC := 2 ^ 24
  c := 2 ^ 40
  L := ⟨0, 0, 0, 0, []⟩
  e1 := 0
def main : IO Unit := do
  let n1 := Qp.N1
  let L := n1.T.rebase Qp.B'
  let e1n := (n1.err * 10^9).ceil
  IO.FS.writeFile "/root/work/LatticeFracture/LatticeFracture/Range/P0/LData.lean"
    ("/-\nGenerated data: coarse table (scale 2^24, base 2^96) of the linear period map for the\ncrack speed 9341185/10^7 at the switch time 0.9345985256.  It is checked against the fine\ncomputation in `CertA`.\n-/\nimport LatticeFracture.Range.Contract\n\nnamespace LatticeFracture.Range.P0\n\nopen LatticeFracture.Cert\n\ndef L0 : Tab :=\n  "
      ++ tabSrc L ++ "\n\ndef e0 : ℚ := " ++ toString e1n ++ " / 10 ^ 9\n\nend LatticeFracture.Range.P0\n")
  IO.println s!"ok {n1.ok} okM {Qp.okM} err {e1n} rows {L.rows.length} len {L.len} off {L.off} lo {L.lo}"
#eval main

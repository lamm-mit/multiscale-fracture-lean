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
  a1 := 934598025600
  b1 := 16 * 10 ^ 12
  a2 := 135929964157
  b2 := 4 * 10 ^ 12
  h := 0
  B' := 2 ^ 96
  SC := 2 ^ 24
  c := 2 ^ 40
  L := ⟨0, 0, 0, 0, []⟩
  e1 := 0
def main : IO Unit := do
  let n1 := Qp.N1
  let L := n1.T.rebase Qp.B'
  let e1n := (n1.err * 10^9).ceil
  IO.FS.writeFile "/root/work/LatticeFracture/LatticeFracture/Range/B0/LData.lean"
    ("/-\nGenerated data: coarse table (scale 2^24, base 2^96) of the linear period map for the\nphase durations 934598025600 / 10^12 and 135929964157 / 10^12 (centre of the lower line of box B0).  It is checked against the fine\ncomputation in `CertQA`.\n-/\nimport LatticeFracture.Range.Contract\n\nnamespace LatticeFracture.Range.B0\n\nopen LatticeFracture.Cert\n\ndef L0 : Tab :=\n  "
      ++ tabSrc L ++ "\n\ndef e0 : ℚ := " ++ toString e1n ++ " / 10 ^ 9\n\nend LatticeFracture.Range.B0\n")
  IO.println s!"ok {n1.ok} okM {Qp.okM} err {e1n} rows {L.rows.length} len {L.len} off {L.off} lo {L.lo}"
#eval main

import LatticeFracture.Period.Contract
open LatticeFracture.Cert
def hex (n : ℕ) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
def tabSrc (T : Tab) : String :=
  "{ B := " ++ hex T.B ++ ", len := " ++ toString T.len ++ ", off := " ++ toString T.off ++
  ", lo := " ++ toString T.lo ++ ",\n    rows := [\n" ++
  String.intercalate ",\n" (T.rows.map fun r => "      (" ++ hex r.1 ++ ", " ++ hex r.2 ++ ")") ++ "] }"
def Qp : CPar where
  B := 2 ^ 256
  S := 2 ^ 64
  a1 := 2230450068
  b1 := 40000000000
  a2 := 200000000000 - 19 * 2230450068
  b2 := 19 * 10000000000 * 16
  h := 1 / 10 ^ 9
  B' := 2 ^ 96
  SC := 2 ^ 24
  c := 2 ^ 40
  L := ⟨0, 0, 0, 0, []⟩
  e1 := 0
def main : IO Unit := do
  let n1 := Qp.N1
  let L := n1.T.rebase Qp.B'
  let e1n := (n1.err * 10^9).ceil
  IO.FS.writeFile "/root/work/LatticeFracture/LatticeFracture/Period/Cert32Data.lean"
    ("/-\nGenerated data: coarse table (scale 2^24, base 2^96) of the linear period map at\nτ₀ = 0.2230450068.  It is checked against the fine computation in `Cert32`.\n-/\nimport LatticeFracture.Period.Contract\n\nnamespace LatticeFracture.Cert\n\ndef L0 : Tab :=\n  "
      ++ tabSrc L ++ "\n\ndef e0 : ℚ := " ++ toString e1n ++ " / 10 ^ 9\n\nend LatticeFracture.Cert\n")
  IO.println s!"ok {n1.ok} okM {Qp.okM} err {e1n} rows {L.rows.length} len {L.len} off {L.off} lo {L.lo}"
#eval main

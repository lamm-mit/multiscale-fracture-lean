# Export period-map tables (Lean, general parameters) at switch times tn/td for the speed
# w = 9341185/10^7 (T = 2000000/1868237), switching bond -1, kA = 4, kB = 2.
import subprocess, os, sys
TN_, TD_ = 2000000, 1868237
EXP = '''import LatticeFracture.Range.Contract
open LatticeFracture.Cert LatticeFracture.Range
def dumpTab (T : Tab) : String :=
  s!"{T.len} {T.off} {T.lo} {T.rows.length}\\n" ++
  String.intercalate "\\n" (T.rows.map fun r =>
    String.intercalate " " ((List.range T.len).map fun j => toString (rowZg T.B T.len r j))) ++ "\\n"
def P : RPar where
  B := 2 ^ 256
  S := 2 ^ 64
  ns := -1
  kA := 4
  kB := 2
  a1 := TN
  b1 := 16 * TD
  a2 := 2000000 * TD - 1868237 * TN
  b2 := 1868237 * TD * 4
  h := 0
def main : IO Unit := do
  IO.FS.writeFile "/tmp/rk/M_TAG.txt" (dumpTab P.M.T)
  IO.FS.writeFile "/tmp/rk/E1_TAG.txt" (dumpTab P.E1.T)
  IO.println s!"TAG okM {P.okM} errM {(P.M.err * 10^20).floor} errE1 {(P.E1.err * 10^20).floor} nrmE1 {((P.E1.T.nrmF : ℚ) / P.S * 10^6).floor} nrmM {((P.M.T.nrmF : ℚ) / P.S * 10^6).floor}"
#eval main
'''
def export(tn, td, tag):
    src = EXP.replace('TN', str(tn)).replace('TD', str(td)).replace('TAG', tag)
    fn = f'/tmp/rk/Exp_{tag}.lean'
    open(fn, 'w').write(src)
    env = dict(os.environ, PATH='/root/.elan/bin:' + os.environ['PATH'])
    out = subprocess.run(['lake', 'env', 'lean', fn], cwd='/root/work/LatticeFracture', env=env,
                         capture_output=True, text=True)
    print(out.stdout.strip()[-300:], out.stderr.strip()[-300:], flush=True)
if __name__ == '__main__':
    td = 10**10
    t0 = 9345985256
    for tag, tn in (('c', t0), ('m', t0 - 40), ('p', t0 + 40)):
        export(tn, td, tag)

# Export tables at a switch time (Lean), solve for the approximate fixed point (exact residual
# refinement), write the vector as a Lean table literal.
import subprocess, sys, os
from fixpt import *
EXP = '''import LatticeFracture.Period.Contract
open LatticeFracture.Cert
def dumpTab (T : Tab) : String :=
  s!"{T.len} {T.off} {T.lo} {T.rows.length}\\n" ++
  String.intercalate "\\n" (T.rows.map fun r =>
    String.intercalate " " ((List.range T.len).map fun j => toString (rowZg T.B T.len r j))) ++ "\\n"
def P : Par where
  B := 2 ^ 256
  S := 2 ^ 64
  a1 := TN
  b1 := 4 * TD
  a2 := 20 * TD - 19 * TN
  b2 := 19 * TD * 16
  h := 0
def main : IO Unit := do
  IO.FS.writeFile "/tmp/ktest/M_TAG.txt" (dumpTab P.M.T)
  IO.FS.writeFile "/tmp/ktest/E1_TAG.txt" (dumpTab P.E1.T)
  IO.println s!"TAG okM {P.okM}"
#eval main
'''
def export(tn, td, tag):
    src = EXP.replace('TN', str(tn)).replace('TD', str(td)).replace('TAG', tag)
    fn = f'/tmp/ktest/Exp_{tag}.lean'
    open(fn, 'w').write(src)
    env = dict(os.environ, PATH='/root/.elan/bin:' + os.environ['PATH'])
    out = subprocess.run(['lake', 'env', 'lean', fn], cwd='/root/work/LatticeFracture', env=env,
                         capture_output=True, text=True)
    print(out.stdout.strip()[-200:])
def writevec(name, tag, tn, td, doc):
    T, ps, X = solve(tag, verbose=False)
    nz = [k for k, x in enumerate(X) if x != 0]
    a, b = nz[0] - 3, nz[-1] + 3
    rows = ['      (%s, %s)' % (hex(max(x, 0)), hex(max(-x, 0))) for x in X[a:b + 1]]
    src = ('/-\nGenerated data: approximate fixed point of the period map (scale 2^64) at the switch\n'
           'time %d / %d.  %s\n-/\nimport LatticeFracture.Period.PointCert\n\n'
           'namespace LatticeFracture.Cert\n\ndef %s : Tab :=\n  { B := 2 ^ 256, len := 1, off := 0, lo := %d,\n    rows := [\n%s] }\n\nend LatticeFracture.Cert\n'
           % (tn, td, doc, name, ps[a], ',\n'.join(rows)))
    open(f'/root/work/LatticeFracture/LatticeFracture/Period/{name}Data.lean', 'w').write(src)
    print(name, 'rows', b - a + 1, 'lo', ps[a])
if __name__ == '__main__':
    td = 10**13
    for name, tag, tn, doc in [('Vm', 'em', 2230450065886, 'Lower end of the bracket.'),
                               ('Vp', 'ep', 2230450069886, 'Upper end of the bracket.'),
                               ('Vc', 'ec', 2230450067886, 'Centre of the bracket.')]:
        export(tn, td, tag)
        writevec(name, tag, tn, td, doc)

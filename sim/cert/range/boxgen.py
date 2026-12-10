# Data for a box of periods (interval theorem): node vectors of the two line certificates.
# Box k: centre period Tc, direction (kq, kp) per unit of the parameter u, lines at switch
# times tstar -/+ delta.  All times in units of 10^-12.
import subprocess, os, sys, json
from fractions import Fraction
sys.path.insert(0, '/root/work/num/range')
from fixpt import *
G = 10**12
OUTROOT = '/root/work/LatticeFracture/LatticeFracture/Range/'
BOX = {
  'B0': dict(Tc=round(Fraction(2000000, 1868237) * G), tstar=934598525600, sigma=1338000,
             kq=-20173430, delta=500000),
}
def nodes(box):
    b = BOX[box]; kp = b['sigma'] - b['kq']; out = []
    for ln, sg in (('m', -1), ('p', 1)):
        tau1 = b['tstar'] + sg * b['delta']; t21 = b['Tc'] - tau1
        for i, u in enumerate((-3, -1, 1, 3)):
            out.append((f'{ln}{i}', tau1 + b['kq'] * u, t21 + kp * u))
    return out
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
  a1 := A1
  b1 := 16 * 10 ^ 12
  a2 := A2
  b2 := 4 * 10 ^ 12
  h := 0
def main : IO Unit := do
  IO.FS.writeFile "/tmp/rk/M_TAG.txt" (dumpTab P.M.T)
  IO.FS.writeFile "/tmp/rk/E1_TAG.txt" (dumpTab P.E1.T)
  IO.println s!"TAG okM {P.okM} errM {(P.M.err * 10^20).floor} errE1 {(P.E1.err * 10^20).floor} nrmE1 {((P.E1.T.nrmF : ℚ) / P.S * 10^6).floor} nrmM {((P.M.T.nrmF : ℚ) / P.S * 10^6).floor}"
#eval main
'''
def export(a1, a2, tag):
    src = EXP.replace('A1', str(a1)).replace('A2', str(a2)).replace('TAG', tag)
    fn = f'/tmp/rk/Exp_{tag}.lean'
    open(fn, 'w').write(src)
    env = dict(os.environ, PATH='/root/.elan/bin:' + os.environ['PATH'])
    out = subprocess.run(['lake', 'env', 'lean', fn], cwd='/root/work/LatticeFracture', env=env,
                         capture_output=True, text=True)
    print(out.stdout.strip()[-300:], out.stderr.strip()[-300:], flush=True)
def strain(tag, X, ps):
    E = load(f'/tmp/rk/E1_{tag}.txt'); PL = -ps[0]
    def z(p):
        s = 0
        for q, v in entries(E, p):
            if ps[0] <= q <= ps[-1]: s += v * X[q + PL]
        return Fraction(s, S * S)
    return z(1) - Fraction(5, 3) * z(-2) - 1
def writevec(box, name, tag, a1, a2):
    T, ps, X = solve(tag, verbose=False)
    nz = [k for k, x in enumerate(X) if x != 0]
    a, b = nz[0] - 3, nz[-1] + 3
    rows = ['      (%s, %s)' % (hex(max(x, 0)), hex(max(-x, 0))) for x in X[a:b + 1]]
    src = ('/-\nGenerated data: approximate fixed point of the period map (scale 2^64) for the phase\n'
           'durations %d / 10^12 and %d / 10^12 (node %s of box %s).\n-/\nimport LatticeFracture.Range.PointCert\n\n'
           'namespace LatticeFracture.Range.%s\n\nopen LatticeFracture.Cert\n\ndef V%s : Tab :=\n  { B := 2 ^ 256, len := 1, off := 0, lo := %d,\n    rows := [\n%s] }\n\nend LatticeFracture.Range.%s\n'
           % (a1, a2, name, box, box, name, ps[a], ',\n'.join(rows), box))
    open(OUTROOT + f'{box}/V{name}.lean', 'w').write(src)
    sv = strain(tag, X, ps)
    print(name, 'rows', b - a + 1, 'lo', ps[a], 'x(1)', X[1 - ps[0]] / S, 'strain-1 %.6e' % float(sv), flush=True)
    return dict(lo=ps[a], rows=b - a + 1, x1=X[1 - ps[0]] / S, sv=float(sv))
if __name__ == '__main__':
    box = sys.argv[1]; only = sys.argv[2:] 
    os.makedirs(OUTROOT + box, exist_ok=True)
    for name, a1, a2 in nodes(box):
        if only and name not in only: continue
        tag = f'{box}{name}'
        export(a1, a2, tag)
        info = writevec(box, name, tag, a1, a2)
        json.dump(info, open(f'/tmp/rk/info_{tag}.json', 'w'))

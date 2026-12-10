# Vectors (approximate fixed points, scale 2^64) at the ends and the centre of the bracket of
# switch times for the speed 9341185/10^7; written as Lean table literals.
from rexp import export
from fixpt import *
OUT = '/root/work/LatticeFracture/LatticeFracture/Range/P0/'
def writevec(name, tag, tn, td, doc):
    T, ps, X = solve(tag, verbose=False)
    nz = [k for k, x in enumerate(X) if x != 0]
    a, b = nz[0] - 3, nz[-1] + 3
    rows = ['      (%s, %s)' % (hex(max(x, 0)), hex(max(-x, 0))) for x in X[a:b + 1]]
    src = ('/-\nGenerated data: approximate fixed point of the period map (scale 2^64) for the crack\n'
           'speed 9341185/10^7 at the switch time %d / %d.  %s\n-/\nimport LatticeFracture.Range.PointCert\n\n'
           'namespace LatticeFracture.Range.P0\n\nopen LatticeFracture.Cert\n\ndef %s : Tab :=\n  { B := 2 ^ 256, len := 1, off := 0, lo := %d,\n    rows := [\n%s] }\n\nend LatticeFracture.Range.P0\n'
           % (tn, td, doc, name, ps[a], ',\n'.join(rows)))
    open(OUT + f'{name}Data.lean', 'w').write(src)
    print(name, 'rows', b - a + 1, 'lo', ps[a], 'x(1)', X[1 - ps[0]] / S)
if __name__ == '__main__':
    td = 10**10; tc = 9345985256
    for name, tag, tn, doc in [('Vm', 'em', tc - 4, 'Lower end of the bracket.'),
                               ('Vp', 'ep', tc + 4, 'Upper end of the bracket.'),
                               ('Vc', 'ec', tc, 'Centre of the bracket.')]:
        export(tn, td, tag)
        writevec(name, tag, tn, td, doc)

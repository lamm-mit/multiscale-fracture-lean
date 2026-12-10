import numpy as np, sys
import fp
from fp import *
def run(om, lo=-150, hi=250, etas=-2.2118927564):
    fp.OM = om; fp.NLO, fp.NHI = lo, hi; fp.NA = hi-lo+1; fp.SIZE = 2*fp.NA
    fp.P = lambda n, c: 2*(n-lo)+c
    s = fp.solve(etas); M = s['M']
    size = fp.SIZE
    Pw = M.copy(); N = 1
    res = []
    while N <= 256:
        A = np.abs(Pw)
        # interior rows only (edges are artefacts): atoms lo+100 .. hi-100... use rows whose support is inside
        rows = slice(2*90, size-2*130)
        rs = A[rows].sum(1); cs = A[:, rows].sum(0)
        res.append((N, rs.max(), cs.max()))
        Pw = Pw@Pw; N *= 2
    print('om %.3f' % om, ' '.join('%d:%.3f/%.3f' % r for r in res))
for om in (1.4, 1.5, 5/3, 1.8, 1.9, 2.0): run(om)

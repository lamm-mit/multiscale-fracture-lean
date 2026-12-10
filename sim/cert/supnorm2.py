import numpy as np
import fp
def run(om, sig, lo=-120, hi=200, etas=-2.2118927564):
    fp.OM = om; fp.NLO, fp.NHI = lo, hi; fp.NA = hi-lo+1; fp.SIZE = 2*fp.NA
    fp.P = lambda n, c: 2*(n-lo)+c
    s = fp.solve(etas); M = s['M']; size = fp.SIZE
    d = np.ones(size); d[1::2] = sig          # new coords: z' = sig*z
    M = (d[:, None]*M)/d[None, :]
    Pw = M.copy(); N = 1; res = []
    rows = slice(2*80, size-2*110)
    while N <= 64:
        res.append((N, np.abs(Pw)[rows].sum(1).max())); Pw = Pw@Pw; N *= 2
    print('om %.3f sig %.2f' % (om, sig), ' '.join('%d:%.3f' % r for r in res))
for om in (1.5, 5/3, 1.8):
    for sig in (0.5, 0.7, 1.0, 1.4, 2.0): run(om, sig)

"""Float study for the speed range: for each speed find the crossing point, r = -U(0), wake strain,
weighted sup norm of the 32nd power of the period map, sign margins."""
import numpy as np, scipy.optimize as so, sys
import fp
def setup(om, lo=-110, hi=190):
    fp.OM = om; fp.NLO, fp.NHI = lo, hi; fp.NA = hi-lo+1; fp.SIZE = 2*fp.NA
    fp.P = lambda n, c: 2*(n-lo)+c
def norm32(M, lo_cut=2*70, hi_cut=2*100):
    Pw = M.copy(); out = []
    for k in range(7):
        rs = np.abs(Pw)[lo_cut:fp.SIZE-hi_cut].sum(1).max(); out.append(rs); Pw = Pw@Pw
    return out
def study(w, om, guess):
    setup(om)
    f = lambda e: fp.solve(e, w=w)['e_switch']-1
    # bracket around guess
    a, b = guess-0.3, guess+0.3
    r = so.brentq(f, a, b, xtol=1e-12)
    s = fp.solve(r, w=w, nsub=24)
    eta, U = s['eta'], s['U']
    Ui = lambda q: np.interp(q, eta, U)
    g = np.linspace(-25, 25, 5001); e = Ui(g+1)-Ui(g)
    nn = norm32(s['M'])
    print('w %.4f Mach %.3f om %.3f etas %.6f n0 %d tau %.5f r %.5f wake %.5f | max e ahead(+.02) %.4f min e behind(-.02) %.4f mono %s | norms 1:%.2f 16:%.2f 32:%.3f 64:%.3f' % (
        w, 2*w, om, r, s['n0'], s['tau'], -Ui(0.0), Ui(-20)-Ui(-21), e[g > r+0.02].max(), e[g < r-0.02].min(),
        np.all(np.diff(e) < 1e-9), nn[0], nn[4], nn[5], nn[6]), flush=True)
    return r
if __name__ == '__main__':
    for (w, guess) in ((0.895, -1.42), (0.9335, -1.86), (0.95, -2.21), (0.96, -2.53), (0.975, -3.35), (0.85, -1.16)):
        for om in (5/3,):
            try: study(w, om, guess)
            except Exception as ex: print('fail', w, om, ex, flush=True)

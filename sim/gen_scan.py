import numpy as np, scipy.optimize as so, sys, fp
import range_study as rs
def scan(ws, guess, kp=0.1, k1=0.25):
    fp.KP = kp; fp.K1 = k1
    # gen has kp default bound at def time: patch
    g0 = fp.gen.__wrapped__ if hasattr(fp.gen,'__wrapped__') else fp.gen
    out = []
    for w in ws:
        rs.setup(5/3)
        f = lambda e: fp.solve(e, w=w)['e_switch']-1
        try:
            # local bracket search around guess
            a = None
            for d in (0.06, 0.12, 0.25, 0.5):
                fa, fb = f(guess-d), f(guess+d)
                if fa*fb < 0: a = (guess-d, guess+d); break
            if a is None: print('w %.4f no bracket' % w); continue
            r = so.brentq(f, *a, xtol=1e-9)
            s = fp.solve(r, w=w, nsub=24)
            eta, U = s['eta'], s['U']; Ui = lambda q: np.interp(q, eta, U)
            g = np.linspace(-25, 25, 5001); e = Ui(g+1)-Ui(g)
            nn = rs.norm32(s['M'])
            rho = max(abs(np.linalg.eigvals(s['M'][140:-200,140:-200]))) if False else 0
            print('w %.4f Mach(soft) %.3f etas %.4f n0 %d r %.5f wake %.4f | maxe ahead %.4f mine behind %.4f maxinc %.1e | norms 1:%.2f 32:%.3f 64:%.3f' % (
                w, w/np.sqrt(k1), r, s['n0'], -Ui(0.0), Ui(-20)-Ui(-21), e[g > r+0.02].max(), e[g < r-0.02].min(), np.diff(e).max(), nn[0], nn[5], nn[6]), flush=True)
            guess = r
        except Exception as ex: print('fail', w, ex, flush=True)
if __name__ == '__main__':
    if sys.argv[1] == 'up': scan(np.arange(0.934, 0.9951, 0.01), -1.87)
    else: scan(np.arange(0.924, 0.80, -0.01), -1.75)

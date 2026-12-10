"""Float: fixed point of the affine weighted period map, crossing point, signs. Conventions of cert.py.
State per atom (y_n, z_n) = om^n (u_n, v_n). Offset d = 1."""
import numpy as np, scipy.linalg as sl, scipy.optimize as so, sys
K, K1, KP, W, OM = 1.0, 0.25, 0.1, 0.95, 5/3
NLO, NHI = -60, 90
NA = NHI-NLO+1; SIZE = 2*NA
P = lambda n, c: 2*(n-NLO)+c
def gen(nstiff, kp=KP):
    A = np.zeros((SIZE, SIZE)); c = np.zeros(SIZE)
    for n in range(NLO, NHI+1):
        kn = K if n >= nstiff else K1; km = K if n-1 >= nstiff else K1
        g = kp if n >= 1 else 0.0
        A[P(n,0), P(n,1)] = 1
        A[P(n,1), P(n,0)] = -(kn+km+g)
        if n+1 <= NHI: A[P(n,1), P(n+1,0)] = kn/OM
        if n-1 >= NLO: A[P(n,1), P(n-1,0)] = km*OM
    # offset: soft bond force k1 e + kappa d; atom nstiff has stiff bond right, soft bond left: -kappa d
    c[P(nstiff,1)] = -(K-K1)*OM**nstiff
    return A, c
def aff(A, c, t):
    B = np.zeros((SIZE+1, SIZE+1)); B[:SIZE,:SIZE] = A; B[:SIZE,SIZE] = c
    E = sl.expm(B*t); return E[:SIZE,:SIZE], E[:SIZE,SIZE]
def shift(x):
    y = np.zeros_like(x); y[:-2] = x[2:]/OM; return y
def solve(etas, w=W, nsub=0):
    T = 1/w; n0 = int(np.ceil(etas)); tau = (n0-etas)/w
    A1, c1 = gen(n0); A2, c2 = gen(n0+1)
    E1, b1 = aff(A1, c1, tau); E2, b2 = aff(A2, c2, T-tau)
    S = np.zeros((SIZE, SIZE)); S[np.arange(SIZE-2), np.arange(2, SIZE)] = 1/OM
    M = S@E2@E1; b = S@(E2@b1+b2)
    x = np.linalg.solve(np.eye(SIZE)-M, b)
    out = dict(x=x, M=M, b=b, n0=n0, tau=tau, T=T)
    xs = E1@x+b1
    out['xs'] = xs
    u = lambda x_, n: x_[P(n,0)]/OM**n
    out['e_switch'] = u(xs, n0+1)-u(xs, n0)
    if nsub:
        # profile samples: U(n - w t) = u_n(t)
        etal, Ul, Vl = [], [], []
        ns = np.arange(NLO, NHI+1)
        for (A, c, t0, t1, x0) in ((A1, c1, 0, tau, x), (A2, c2, tau, T, xs)):
            for s in np.linspace(0, t1-t0, nsub, endpoint=False):
                Es, bs = aff(A, c, s); xx = Es@x0+bs
                etal.append(ns - w*(t0+s)); Ul.append(xx[0::2]/OM**ns); Vl.append(xx[1::2]/OM**ns)
        eta = np.concatenate(etal); U = np.concatenate(Ul); V = np.concatenate(Vl)
        o = np.argsort(eta); out.update(eta=eta[o], U=U[o], V=V[o])
    return out
if __name__ == '__main__':
    f = lambda e: solve(e)['e_switch']-1
    for e in (-2.3, -2.25, -2.21, -2.2, -2.15): print(e, f(e)+1)
    r = so.brentq(f, -2.3, -2.15, xtol=1e-13); print('root etas', repr(r), 'slope', (f(r+1e-5)-f(r-1e-5))/2e-5)
    s = solve(r, nsub=40)
    eta, U = s['eta'], s['U']
    Ui = lambda q: np.interp(q, eta, U)
    print('U(0) =', Ui(0.0), ' wake strain', (Ui(-20)-Ui(-30))/10, Ui(-21)-Ui(-22))
    g = np.linspace(-30, 30, 6001); e = Ui(g+1)-Ui(g)
    print('strain: max over eta>etas+0.02:', e[g > r+0.02].max(), ' min over eta<etas-0.02:', e[g < r-0.02].min())
    print('strain monotone decreasing:', np.all(np.diff(e) < 1e-9), 'max increment', np.diff(e).max())
    for q in (-30,-20,-10,-5,-3,r,-2,-1,0,1,2,5,10): print(' eta %7.3f U %10.6f e %9.6f' % (q, Ui(q), Ui(q+1)-Ui(q)))
    print('spec radius M', max(abs(np.linalg.eigvals(s['M']))))

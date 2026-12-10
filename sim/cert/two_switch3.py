"""Linear two-switch travelling-wave problem (supersonic case 2), no regularisation.
b U'' = sigma(eta) - sigma(eta-1) - kp U_+ ; class: exponential decay ahead, bounded strain behind.
Box [-L, R+1]: equations at sites in [-L, R]; behind: linear extrapolation; ahead: the strip
(R, R+1] is free and the solution of least weighted norm (weight e^{2 mu eta} ahead) is taken,
which excludes the non-decaying waves of the glued chain."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spl

def build(b, js, N, L, R, k1=0.25, kp=0.1, k=1.0):
    h = 1.0/N
    jmin, jmax = -L*N, R*N
    neq = jmax - jmin + 1; nv = neq + N
    rows=[]; cols=[]; vals=[]
    j = np.arange(jmin, jmax+1); r = j - jmin
    def add(jj, v):
        v = np.broadcast_to(np.asarray(v, float), j.shape)
        ok = jj >= jmin
        rows.append(r[ok]); cols.append((jj-jmin)[ok]); vals.append(v[ok])
        lo = ~ok; m = (jmin - jj)[lo]
        rows.append(r[lo]); cols.append(np.zeros(lo.sum(), int)); vals.append(v[lo]*(1+m))
        rows.append(r[lo]); cols.append(np.ones(lo.sum(), int)); vals.append(-v[lo]*m)
    add(j+1, -b/h**2); add(j, 2*b/h**2); add(j-1, -b/h**2)
    rhs = np.zeros(neq); kap = k - k1
    for off, sgn in ((0, 1.0), (-N, -1.0)):
        jb = j + off
        kk = np.where(jb >= js, k, k1)
        add(jb+N, sgn*kk); add(jb, -sgn*kk)
        rhs -= sgn*kap*(jb < js)
    add(j, -kp*(np.where(j > 0, 1.0, 0.0) + 0.5*(j == 0)))
    A = sp.csr_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(neq,nv))
    return A, rhs, jmin, h

def profile(b, etas, N=20, L=60, R=30, mu=0.25, homog=False, **kw):
    A, rhs, jmin, h = build(b, int(round(etas*N)), N, L, R, **kw)
    neq, nv = A.shape
    eta = (np.arange(nv)+jmin)*h
    W = sp.diags(np.where(eta > 0, np.exp(2*mu*eta), 1e-10))
    K = sp.bmat([[W, A.T],[A, None]], format='csc')
    sol = spl.splu(K).solve(np.concatenate([np.zeros(nv), rhs]))
    U = sol[:nv]
    return eta, U, np.abs(A@U - rhs).max()

def report(b, etas, N=20, **kw):
    eta, U, res = profile(b, etas, N=N, **kw)
    e = U[N:]-U[:-N]; ee = eta[:-N]
    i0 = np.argmin(abs(ee-etas)); iz = np.argmin(abs(eta))
    sel = (ee > -40) & (ee < etas-1e-9); ah = (ee > etas+1e-9) & (ee < kw.get('R',30)-2)
    return dict(etas=etas, e_s=e[i0], r=-U[iz], wake=e[np.argmin(abs(ee+40))],
                max_ahead=e[ah].max(), min_behind=e[sel].min(), res=res)

if __name__ == '__main__':
    b = 0.9334**2
    for kw in (dict(), dict(R=40), dict(mu=0.15), dict(N=40)):
        print(kw)
        for etas in np.arange(-5, -0.4, 0.5):
            d = report(b, etas, **kw)
            print(' '.join(f'{k} {v:9.5f}' for k,v in d.items()))

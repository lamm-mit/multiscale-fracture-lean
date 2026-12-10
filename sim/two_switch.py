"""Linear two-switch travelling-wave problem (supersonic case 2), no regularisation.
b U'' = sigma(eta) - sigma(eta-1) - kp U_+ ; class: exponential decay ahead, bounded strain behind.
Box [-L-1, R+1]: equations at sites in [-L, R]; both end strips are free; among all solutions
take the one minimising  sum_{eta>0} e^{2 mu eta} U^2 + sum_{eta<-L0} e^{2 mu |eta|} (second difference/h^2)^2,
which excludes growing modes and the neutral waves of the glued chain ahead."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spl

def build(b, js, N, L, R, k1=0.25, kp=0.1, k=1.0, d=1.0):
    h = 1.0/N
    jmin, jmax = -L*N, R*N
    neq = jmax - jmin + 1; nv = neq + 2*N; j0 = jmin - N
    rows=[]; cols=[]; vals=[]
    j = np.arange(jmin, jmax+1); r = j - jmin
    def add(jj, v):
        v = np.broadcast_to(np.asarray(v, float), j.shape)
        rows.append(r); cols.append(jj-j0); vals.append(v)
    add(j+1, -b/h**2); add(j, 2*b/h**2); add(j-1, -b/h**2)
    rhs = np.zeros(neq); kap = k - k1
    for off, sgn in ((0, 1.0), (-N, -1.0)):
        jb = j + off
        kk = np.where(jb >= js, k, k1)
        add(jb+N, sgn*kk); add(jb, -sgn*kk)
        rhs -= sgn*kap*d*(jb < js)
    add(j, -kp*(np.where(j > 0, 1.0, 0.0) + 0.5*(j == 0)))
    A = sp.csr_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(neq,nv))
    return A, rhs, j0, h

def profile(b, etas, N=20, L=40, R=30, mu=0.25, L0=10, **kw):
    A, rhs, j0, h = build(b, int(round(etas*N)), N, L, R, **kw)
    neq, nv = A.shape
    eta = (np.arange(nv)+j0)*h
    w1 = np.where(eta > 0, np.exp(2*mu*eta), 1e-12)
    D2 = sp.diags([1.0, -2.0, 1.0], [0, 1, 2], shape=(nv-2, nv))/h**2
    w2 = np.where(eta[1:-1] < -L0, np.exp(2*mu*(-eta[1:-1]-L0)), 0.0)
    W = sp.diags(w1) + D2.T @ sp.diags(w2) @ D2
    K = sp.bmat([[W, A.T],[A, None]], format='csc')
    sol = spl.splu(K).solve(np.concatenate([np.zeros(nv), rhs]))
    U = sol[:nv]
    return eta, U, np.abs(A@U - rhs).max()

def report(b, etas, N=20, k1=0.25, kp=0.1, **kw):
    eta, U, res = profile(b, etas, N=N, k1=k1, kp=kp, **kw)
    e = U[N:]-U[:-N]; ee = eta[:-N]
    i0 = np.argmin(abs(ee-etas)); iz = np.argmin(abs(eta))
    sel = (ee > -25) & (ee < etas-1e-9); ah = (ee > etas+1e-9) & (ee < kw.get('R',30)-2)
    eps = e[np.argmin(abs(ee+20))]; r = -U[iz]; es = e[i0]
    bal = kp*r**2 - ((k1-b)*eps**2 - (1-k1)*es**2 + 2*(1-k1)*es)
    return dict(etas=etas, e_s=es, r=r, wake=eps, max_ahead=e[ah].max(), min_behind=e[sel].min(), energy_defect=bal, res=res)

if __name__ == '__main__':
    b = 0.9334**2
    for kw in (dict(), dict(R=40, L=50), dict(mu=0.15), dict(N=40)):
        print(kw)
        for etas in np.arange(-5, -0.4, 0.5):
            d = report(b, etas, **kw)
            print(' '.join(f'{k} {v:9.5f}' for k,v in d.items()))

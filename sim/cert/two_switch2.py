"""Linear two-switch travelling-wave problem, causal regularisation u = e^{eps t} U(x - w t):
m (w^2 U'' - 2 eps w U' + eps^2 U) = sigma(eta) - sigma(eta-1) - kp U_+ ."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spl, sys

def build(b, js, N, L, R, k1=0.25, kp=0.1, eps=0.01, k=1.0):
    h = 1.0/N; w = np.sqrt(b)
    jmin, jmax = -L*N, R*N
    n = jmax - jmin + 1
    j = np.arange(jmin, jmax+1); r = j - jmin
    rows=[]; cols=[]; vals=[]
    def add(jj, v):
        ok = (jj >= jmin) & (jj <= jmax)   # U = 0 outside the box on both sides
        rows.append(r[ok]); cols.append((jj-jmin)[ok]); vals.append(np.broadcast_to(v, j.shape)[ok])
    one = np.ones(n)
    add(j+1, (-b/h**2 + eps*w/h)*one); add(j, (2*b/h**2 - b*0 - eps**2)*one); add(j-1, (-b/h**2 - eps*w/h)*one)
    rhs = np.zeros(n)
    kap = k - k1
    for off, sgn in ((0, 1.0), (-N, -1.0)):
        jb = j + off
        kk = np.where(jb >= js, k, k1)
        add(jb+N, sgn*kk); add(jb, -sgn*kk)
        rhs -= sgn*kap*(jb < js)
    g = np.where(j > 0, 1.0, 0.0) + 0.5*(j == 0)
    add(j, -kp*g)
    A = sp.csc_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(n,n))
    return A, rhs, jmin, h

def profile(b, etas, N=20, eps=0.01, Lf=8, Rf=6, **kw):
    L = int(Lf/eps); R = int(Rf/eps)
    A, rhs, jmin, h = build(b, int(round(etas*N)), N, L, R, eps=eps, **kw)
    lu = spl.splu(A)
    U = lu.solve(rhs)
    eta = (np.arange(len(U))+jmin)*h
    return eta, U

def report(b, etas, N=20, eps=0.01, **kw):
    eta, U = profile(b, etas, N=N, eps=eps, **kw)
    e = U[N:]-U[:-N]; ee = eta[:-N]
    i0 = np.argmin(abs(ee-etas)); iz = np.argmin(abs(eta))
    sel = (ee > -30) & (ee < etas-1e-9)
    return dict(etas=etas, e_s=e[i0], r=-U[iz], wake10=e[np.argmin(abs(ee+10))], wake30=e[np.argmin(abs(ee+30))],
                max_ahead=e[i0+1:].max(), min_behind=e[sel].min(), max_behind=e[sel].max())

if __name__ == '__main__':
    b = 0.9334**2
    for eps in (0.02, 0.01, 0.005):
        print('eps', eps)
        for etas in np.arange(-5, -0.4, 0.5):
            d = report(b, etas, eps=eps)
            print(' '.join(f'{k} {v:8.4f}' for k,v in d.items()))

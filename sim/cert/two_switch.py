"""Linear two-switch travelling-wave problem (supersonic case 2), limiting absorption.
b U'' = D_[sigma - nu*w*e'] - kp U_+ ,  e(eta)=U(eta+1)-U(eta),
sigma = k e (eta>=etas), k1 e + kappa d (eta<etas).  Units k=1, m=1, d=1."""
import numpy as np, sys

def solve(b, etas_idx, N=20, L=80, R=60, k1=0.25, kp=0.1, nu=0.02, d=1.0, homog=False, k=1.0):
    h = 1.0/N; w = np.sqrt(b)
    jmin, jmax = -L*N, R*N
    n = jmax - jmin + 1
    idx = lambda j: j - jmin
    rows=[]; cols=[]; vals=[]; rhs=np.zeros(n)
    def add(r,j,v):
        # boundary handling: ahead U=0; behind linear extrapolation
        if j > jmax: return
        if j < jmin:
            # U_j = U_jmin + (j-jmin)*(U_jmin - U_{jmin+1})*(-1) ; linear: U_j = U_jmin - (jmin-j)*(U_{jmin+1}-U_jmin)
            m = jmin - j
            rows.append(r); cols.append(0); vals.append(v*(1+m))
            rows.append(r); cols.append(1); vals.append(-v*m)
            return
        rows.append(r); cols.append(idx(j)); vals.append(v)
    kap = k - k1
    for j in range(jmin, jmax+1):
        r = idx(j)
        # -b U''
        add(r,j+1,-b/h**2); add(r,j,2*b/h**2); add(r,j-1,-b/h**2)
        # + sigma(j) - sigma(j-N), with e'(eta) central
        for (jb, sgn) in ((j, 1.0), (j-N, -1.0)):
            kk = k if jb >= etas_idx else k1
            add(r, jb+N, sgn*kk); add(r, jb, -sgn*kk)
            if jb < etas_idx: rhs[r] -= sgn*kap*d*(0.0 if homog else 1.0)
            # viscous: -nu*w*e'(jb) , e' = (e(jb+1)-e(jb-1))/(2h)
            c = -sgn*nu*w/(2*h)
            add(r, jb+1+N, c); add(r, jb+1, -c); add(r, jb-1+N, -c); add(r, jb-1, c)
        if j > 0: add(r, j, -kp)
        elif j == 0: add(r, j, -kp/2)
    A = np.zeros((n,n)); np.add.at(A,(rows,cols),vals)
    return A, rhs, jmin, h

def profile(b, etas, **kw):
    N = kw.get('N',20)
    A, rhs, jmin, h = solve(b, int(round(etas*N)), **kw)
    U = np.linalg.solve(A, rhs)
    eta = (np.arange(len(U))+jmin)*h
    return eta, U, A

if __name__ == '__main__':
    b = 0.9334**2
    for nu in (0.05, 0.02, 0.01):
        print('nu', nu)
        for etas in np.arange(-5, -0.4, 0.5):
            N=20
            eta,U,A = profile(b, etas, nu=nu, N=N)
            e = U[N:]-U[:-N]; ee = eta[:-N]
            i0 = np.argmin(abs(ee-etas)); iz = np.argmin(abs(eta))
            wake = e[np.argmin(abs(ee+40))]
            print(f' etas {etas:5.1f} e(etas) {e[i0]:8.4f} -U(0) {-U[iz]:8.4f} wake {wake:8.4f} max e ahead {e[i0:].max():7.4f} min e behind {e[:i0][ee[:i0]>-40].min():7.4f}')

"""Period map of the linear lattice with prescribed switching (moving frame), homogeneous part.
Atoms j in [-Nb, Nf] (index relative to the tip atom at period start). One period T = 1/w:
phase A (0..tau): bonds n >= n0 stiff, phase B (tau..T): bonds n >= n0+1 stiff; glue on atoms n >= 1.
Then shift n -> n-1. Weighted norms with e^{mu n}."""
import numpy as np, scipy.linalg as sl, sys

def gen(Nb, Nf, nstiff, k=1.0, k1=0.25, kp=0.1):
    n = np.arange(-Nb, Nf+1); N = len(n)
    kb = np.where(n[:-1] >= nstiff, k, k1)          # bond i joins atoms i, i+1 (index n[i])
    Kmat = np.zeros((N, N))
    for i in range(N-1):
        Kmat[i, i] += kb[i]; Kmat[i+1, i+1] += kb[i]; Kmat[i, i+1] -= kb[i]; Kmat[i+1, i] -= kb[i]
    # ends: left neighbour missing: free end; right end: atom Nf+1 held at 0 with stiff bond
    Kmat[N-1, N-1] += k
    Kmat += np.diag(kp*(n >= 1))
    A = np.zeros((2*N, 2*N)); A[:N, N:] = np.eye(N); A[N:, :N] = -Kmat
    return A, n

def period_map(w, etas, Nb=60, Nf=40, **kw):
    T = 1/w; n0 = int(np.ceil(etas)); tau = (n0 - etas)/w
    A1, n = gen(Nb, Nf, n0, **kw); A2, _ = gen(Nb, Nf, n0+1, **kw)
    F = sl.expm(A2*(T - tau)) @ sl.expm(A1*tau)
    N = len(n)
    S = np.zeros((N, N)); S[np.arange(N-1), np.arange(1, N)] = 1.0     # new[i] = old[i+1]; new last = 0
    Sh = np.block([[S, np.zeros((N, N))], [np.zeros((N, N)), S]])
    return Sh @ F, n

if __name__ == '__main__':
    mach = float(sys.argv[1]) if len(sys.argv) > 1 else 1.867
    etas = float(sys.argv[2]) if len(sys.argv) > 2 else -1.86
    w = mach/2
    for mu in (0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7):
        L, n = period_map(w, etas)
        Wd = np.exp(mu*n); W = np.concatenate([Wd, Wd])
        M = (W[:, None]*L)/W[None, :]
        out = []
        P = np.eye(len(M))
        for j in range(1, 41):
            P = M @ P
            if j in (1, 2, 5, 10, 20, 40):
                s = np.linalg.norm(P, 2); out.append(f'{j}:{s:.3g}({s**(1/j):.3f})')
        print('mu', mu, ' '.join(out))

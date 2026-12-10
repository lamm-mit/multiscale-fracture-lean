"""Prototype: finite-range quadratic Lyapunov form with translation-invariant tails for the
weighted period map (floating point). State ordering: per atom (y_n, z_n) interleaved."""
import numpy as np, scipy.linalg as sl
from period_map import period_map

def weighted_map(w, etas, mu, Nb, Nf):
    L, n = period_map(w, etas, Nb=Nb, Nf=Nf)
    N = len(n); Wd = np.exp(mu*n); W = np.concatenate([Wd, Wd])
    M = (W[:, None]*L)/W[None, :]
    perm = np.empty(2*N, int); perm[0::2] = np.arange(N); perm[1::2] = N + np.arange(N)
    return M[np.ix_(perm, perm)], n

def build(w, etas, mu, rho, R, Nb=90, Nf=150, ia=80, ib=-45, lo=-12, hi=45):
    M, n = weighted_map(w, etas, mu, Nb, Nf)
    Q = sl.solve_discrete_lyapunov((M/rho).T, np.eye(len(M)))
    N = len(n); idx = lambda a: np.where(n == a)[0][0]
    def kern(a):                                   # 2x2 blocks Q[(a),(a+d)], |d| <= R
        i = idx(a)
        return {d: Q[2*i:2*i+2, 2*(i+d):2*(i+d)+2].copy() for d in range(-R, R+1)}
    kp_, km_ = kern(ia), kern(ib)
    def assemble(nn):                              # Q-tilde on atoms nn (any range containing [lo,hi])
        NN = len(nn); Qt = np.zeros((2*NN, 2*NN))
        for i, a in enumerate(nn):
            for d in range(-R, R+1):
                j = i + d
                if j < 0 or j >= NN: continue
                c = nn[j]
                if lo <= a <= hi and lo <= c <= hi:
                    blk = Q[2*idx(a):2*idx(a)+2, 2*idx(c):2*idx(c)+2]
                elif min(a, c) > hi or (max(a, c) > hi and min(a, c) >= lo):
                    blk = kp_[d]
                else:
                    blk = km_[d]
                Qt[2*i:2*i+2, 2*j:2*j+2] = blk
        return (Qt + Qt.T)/2
    return M, n, Q, assemble

if __name__ == '__main__':
    mach, etas, mu = 1.90, -2.21, 0.5
    w = mach/2
    for rho, R in ((0.985, 20), (0.985, 30), (0.98, 30), (0.98, 40)):
        M, n, Q, assemble = build(w, etas, mu, rho, R)
        Qt = assemble(n)
        e0 = np.linalg.eigvalsh(Qt)
        for rp in (0.99, 0.995, 0.999):
            D = rp**2*Qt - M.T @ Qt @ M
            # ignore truncation edges: test on interior coordinates only (edge rows are artefacts)
            ev = np.linalg.eigvalsh(D)
            print(f'rho {rho} R {R} test {rp}: Qt eig [{e0[0]:.3f},{e0[-1]:.1f}]  min eig of rp^2 Q - M^T Q M: {ev[0]:.4f}')

"""Exact check of the Lyapunov inequality on the infinite lattice (prototype of the Lean certificate).
All kernels: banded, translation-invariant outside a finite table.  Here they are realised on a
long finite section whose edge rows are filled with the invariant rows; rows further than the
band from the edges are the true infinite-lattice rows."""
from fractions import Fraction as Fr
import numpy as np, scipy.linalg as sl, pickle, sys, time
from cert import gen_rows, mul, period_rows, K, K1, KP, W, OM, N0, TAU, T

SLO, SHI = -130, 150                         # section (atoms)
NA = SHI - SLO + 1; SIZE = 2*NA
P = lambda n, c: 2*(n-SLO)+c

def rnd(x, bits):
    s = 1 << bits
    return Fr(int(round(x*s)), s)

def transpose(A):
    B = {i: {} for i in range(SIZE)}
    for i, r in A.items():
        for j, v in r.items(): B[j][i] = v
    return B

def fill_invariant(rows_by_atom, lo, hi):
    """rows_by_atom[n][c] = {(dn, c2): value}; atoms < lo copy lo's pattern... returns section matrix."""
    A = {}
    for n in range(SLO, SHI+1):
        src = min(max(n, lo), hi)
        for c in (0, 1):
            r = {}
            for (dn, c2), v in rows_by_atom[src][c].items():
                m = n + dn
                if SLO <= m <= SHI and v != 0: r[P(m, c2)] = v
            A[P(n, c)] = r
    return A

def to_float(A):
    F = np.zeros((SIZE, SIZE))
    for i, r in A.items():
        for j, v in r.items(): F[i, j] = float(v)
    return F

def pattern(F, n, band):
    """rows of atom n of a float/exact dense matrix as {(dn,c2): value} for |dn| <= band."""
    out = [{}, {}]
    for c in (0, 1):
        for dn in range(-band, band+1):
            m = n+dn
            if SLO <= m <= SHI:
                for c2 in (0, 1):
                    out[c][(dn, c2)] = F[P(n, c), P(m, c2)]
    return out

if __name__ == '__main__':
    t0 = time.time()
    BM, MBITS = 8, 40
    # ---- exact period map rows, truncated and rounded, table atoms -14..14
    nlo, nhi, deg, Mex = pickle.load(open('cert_M.pkl', 'rb'))
    def mrow(n):
        out = [{}, {}]
        for c in (0, 1):
            p = 2*(n-nlo)+c
            for q, v in Mex[p].items():
                m = nlo + q//2; c2 = q % 2
                if abs(m-n) <= BM: out[c][(m-n, c2)] = rnd(v, MBITS)
        return out
    MLO, MHI = -14, 14
    Mr = fill_invariant({n: mrow(n) for n in range(MLO, MHI+1)}, MLO, MHI)
    # dropped/rounded part: bound of the operator norm by row/column sums (Schur), sampled rows
    drop = 0.0
    for n in range(MLO-1, MHI+2):
        nn = min(max(n, -40), 40)
        for c in (0, 1):
            p = 2*(nn-nlo)+c
            s = sum(abs(float(v - Mr[P(n, c)].get(P(nlo+q//2 - nn + n, q % 2), 0))) for q, v in Mex[p].items()
                    if SLO <= nlo+q//2-nn+n <= SHI)
            drop = max(drop, s)
    print('row-sum bound of truncation+rounding error of M:', drop)
    # ---- float design of Q
    Mf = to_float(Mr)
    rho = 0.985
    Q = sl.solve_discrete_lyapunov((Mf/rho).T, np.eye(SIZE))
    R, QBITS, QLO, QHI = 12, 10, -14, 46
    qrows = {}
    for n in range(QLO, QHI+1):
        src = n
        if n == QLO: src = -50
        if n == QHI: src = 90
        pat = pattern(Q, src, R)
        qrows[n] = [{k_: rnd(v, QBITS) for k_, v in pat[c].items()} for c in (0, 1)]
    Qt = fill_invariant(qrows, QLO, QHI)
    # symmetrise exactly
    QtT = transpose(Qt)
    Qs = {i: {j: (Qt[i].get(j, 0) + QtT[i].get(j, 0))/2 for j in set(Qt[i]) | set(QtT[i])} for i in range(SIZE)}
    # ---- D = rho'^2 Q - M^T Q M  (exact)
    rp2 = Fr(98, 100)                        # rho'^2 = 0.98  (rho' ~ 0.98995)
    QM = mul(Qs, Mr); MT = transpose(Mr); MQM = mul(MT, QM)
    D = {i: {j: rp2*Qs[i].get(j, 0) - MQM[i].get(j, 0) for j in set(Qs[i]) | set(MQM[i])} for i in range(SIZE)}
    Df = to_float(D)
    edge = 2*40
    inner = np.arange(edge, SIZE-edge)
    ev = np.linalg.eigvalsh(Df[np.ix_(inner, inner)])
    print('float: min eig of D on inner block', ev[0], ' exact products done', time.time()-t0, 's')
    def drow(n, c): return {(q - P(n, c)): v for q, v in D[P(n, c)].items() if v != 0}
    for a, b in ((60, 61), (100, 101), (-40, -41), (-80, -81)):
        print(' D rows invariant at', a, b, all(drow(a, c) == drow(b, c) for c in (0, 1)))
    # ---- Cholesky-type factor, rounded, piecewise invariant
    shift = 0.4
    Lc = np.linalg.cholesky(Df - shift*np.eye(SIZE) + 1e3*np.diag((np.arange(SIZE) < 0)))   # lower
    LBITS, LLO, LHI, LB = 12, -70, 100, 30
    lrows = {}
    for n in range(LLO, LHI+1):
        pat = pattern(Lc, n, LB)
        lrows[n] = [{k_: rnd(v, LBITS) for k_, v in pat[c].items() if abs(v) > 0} for c in (0, 1)]
    Lt = fill_invariant(lrows, LLO, LHI)
    LLT = mul(Lt, transpose(Lt))
    worst = None
    for n in range(SLO+70, SHI-70+1):
        for c in (0, 1):
            i = P(n, c)
            cols = set(D[i]) | set(LLT[i])
            diag = D[i].get(i, 0) - LLT[i].get(i, 0)
            off = sum(abs(D[i].get(j, 0) - LLT[i].get(j, 0)) for j in cols if j != i)
            m = diag - off
            if worst is None or m < worst[0]: worst = (m, n, c, float(diag), float(off))
    print('Gershgorin margin (exact, min over rows of diag - sum|off|):', float(worst[0]), 'at atom', worst[1], worst[2],
          'diag', worst[3], 'off', worst[4])
    # Q lower bound the same way
    Qf = to_float(Qs)
    print('float: Q eig range on inner block', np.linalg.eigvalsh(Qf[np.ix_(inner, inner)])[[0, -1]], ' total', time.time()-t0, 's')

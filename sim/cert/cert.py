"""Exact (rational) prototype of the contraction certificate for the weighted period map.
Scalar index p = 2*(n - NLO) + c, c = 0 (y), 1 (z).  Sparse rows as dicts {col: Fraction}."""
from fractions import Fraction as Fr
import numpy as np, scipy.linalg as sl, sys, pickle, time

K, K1, KP = Fr(1), Fr(1, 4), Fr(1, 10)
W = Fr(19, 20); OM = Fr(5, 3)
N0 = -2; TAU = Fr(4, 19); T = Fr(20, 19)      # eta_s = N0 - TAU*W = -11/5

def gen_rows(nlo, nhi, nstiff):
    """Weighted generator on atoms nlo..nhi (neighbours outside dropped: edge rows are wrong)."""
    rows = {}
    for n in range(nlo, nhi+1):
        kn = K if n >= nstiff else K1          # bond n joins n, n+1
        km = K if n-1 >= nstiff else K1
        g = KP if n >= 1 else Fr(0)
        py, pz = 2*(n-nlo), 2*(n-nlo)+1
        rows[py] = {pz: Fr(1)}
        r = {py: -(kn+km+g)}
        if n+1 <= nhi: r[py+2] = kn/OM
        if n-1 >= nlo: r[py-2] = km*OM
        rows[pz] = r
    return rows

def mul(A, B):
    C = {}
    for i, ra in A.items():
        acc = {}
        for k_, a in ra.items():
            rb = B.get(k_)
            if rb is None: continue
            for j, b in rb.items():
                acc[j] = acc.get(j, 0) + a*b
        C[i] = acc
    return C

def taylor_exp(A, t, deg, size):
    E = {i: {i: Fr(1)} for i in range(size)}
    term = {i: {i: Fr(1)} for i in range(size)}
    for j in range(1, deg+1):
        term = mul(term, A)
        f = t/j
        term = {i: {c: v*f for c, v in r.items()} for i, r in term.items()}
        for i, r in term.items():
            ei = E[i]
            for c, v in r.items(): ei[c] = ei.get(c, 0) + v
    return E

def period_rows(nlo, nhi, deg):
    size = 2*(nhi-nlo+1)
    E1 = taylor_exp(gen_rows(nlo, nhi, N0), TAU, deg, size)
    E2 = taylor_exp(gen_rows(nlo, nhi, N0+1), T-TAU, deg, size)
    F = mul(E2, E1)
    # shift: new atom m <- old atom m+1, factor 1/OM
    M = {}
    for p, r in F.items():
        if p-2 >= 0: M[p-2] = {c: v/OM for c, v in r.items()}
    return M

if __name__ == '__main__':
    deg = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    nlo, nhi = -75, 75
    t0 = time.time()
    M = period_rows(nlo, nhi, deg)
    print('exact Taylor period map rows computed', time.time()-t0, 's')
    pickle.dump((nlo, nhi, deg, M), open('cert_M.pkl', 'wb'))
    # compare with floating expm on the same section, interior rows
    from period_map import gen
    size = 2*(nhi-nlo+1)
    Mf = np.zeros((size, size))
    for i, r in M.items():
        for c, v in r.items(): Mf[i, c] = float(v)
    # float reference
    def Af(nstiff):
        A = np.zeros((size, size))
        for i, r in gen_rows(nlo, nhi, nstiff).items():
            for c, v in r.items(): A[i, c] = float(v)
        return A
    Ff = sl.expm(Af(N0+1)*float(T-TAU)) @ sl.expm(Af(N0)*float(TAU))
    Mref = np.zeros((size, size)); Mref[:-2, :] = Ff[2:, :]/float(OM)
    inner = slice(2*40, size-2*40)
    print('max |Taylor - expm| on interior rows:', np.abs(Mf[inner]-Mref[inner]).max())
    # decay of entries with atom distance (row of atom 30, glued zone)
    i = 2*(30-nlo)
    for d in (0, 4, 8, 12, 16, 20, 24):
        print(' dist', d, max(abs(Mf[i:i+2, i+2*d-2:i+2*d+4]).max(), abs(Mf[i:i+2, i-2*d-2:i-2*d+4]).max()))
    # invariance check, exact
    def row(n, c):
        p = 2*(n-nlo)+c
        return {q-p: v for q, v in M[p].items()}
    print('glued rows invariant (exact):', all(row(40, c) == row(41, c) for c in (0, 1)),
          ' soft rows invariant:', all(row(-40, c) == row(-41, c) for c in (0, 1)))
    bw = max(max(abs(q) for q in row(n, c)) for n in range(-36, 37) for c in (0, 1))
    print('band (scalar index):', bw, ' digits of a typical denominator:', len(str(row(40, 0)[0].denominator)))

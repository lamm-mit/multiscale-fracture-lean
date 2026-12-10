# Approximate fixed point of the period map from the exported integer table (scale 2^64).
import numpy as np, sys
from fractions import Fraction
S = 1 << 64
def load(fn):
    with open(fn) as f:
        ln, off, lo, n = map(int, f.readline().split())
        rows = [list(map(int, f.readline().split())) for _ in range(n)]
    return ln, off, lo, n, rows
def rowof(T, p):
    ln, off, lo, n, rows = T
    if p < lo: i = (p - lo) % 2
    elif p >= lo + n: i = n - 2 + (p - (lo + n)) % 2
    else: i = p - lo
    return rows[i]
def entries(T, p):
    ln, off, lo, n, rows = T
    r = rowof(T, p)
    return [(p + off + j, r[j]) for j in range(ln) if r[j] != 0]
def solve(tag, PL=260, PR=420, verbose=True):
    T = load(f'/tmp/ktest/M_{tag}.txt')
    ps = list(range(-PL, PR + 1)); N = len(ps); i0 = PL
    Mf = np.zeros((N, N))
    ent = {}
    for p in ps:
        ent[p] = entries(T, p)
        for q, v in ent[p]:
            if -PL <= q <= PR: Mf[p + PL, q + PL] = v / S
    L = Mf.copy(); L[:, i0] = 0.0
    c = Mf[:, i0].copy(); c[i0] -= 1.0
    A = np.eye(N) - L
    import scipy.linalg as sl
    lu = sl.lu_factor(A)
    y = sl.lu_solve(lu, c)
    X = [int(round(v * S)) for v in y]; X[i0] = S
    for it in range(6):
        # exact residual R = M X - S X  (units 1/S^2), using only in-window columns
        R = []
        for p in ps:
            s = 0
            for q, v in ent[p]:
                if -PL <= q <= PR: s += v * X[q + PL]
            R.append(s - S * X[p + PL])
        rmax = max(abs(r) for r in R) / S / S
        if verbose: print(tag, 'iter', it, 'residual', rmax)
        d = sl.lu_solve(lu, np.array([float(Fraction(r, S)) for r in R]))  # units 1/S
        for k in range(N):
            if k != i0: X[k] += int(round(d[k]))
    return T, ps, X
if __name__ == '__main__':
    T, ps, X = solve(sys.argv[1] if len(sys.argv) > 1 else 'c')
    xs = np.array([x / S for x in X])
    print('norm', abs(xs).max(), 'at p', ps[int(abs(xs).argmax())])
    nz = [p for p, x in zip(ps, X) if x != 0]
    print('support', nz[0], nz[-1])
    for p in [-200,-150,-100,-60,-40,-20,-10,-4,-2,0,1,3,11,41,101,201,301,401]:
        print(p, xs[p - ps[0]])

from fixpt import *
from fractions import Fraction
def f(tag):
    T, ps, X = solve(tag, verbose=False)
    E = load(f'/tmp/rk/E1_{tag}.txt')
    PL = -ps[0]
    def z(p):
        s = 0
        for q, v in entries(E, p):
            if ps[0] <= q <= ps[-1]: s += v * X[q + PL]
        return Fraction(s, S * S)
    return z(1) - Fraction(5, 3) * z(-2) - 1, X, ps
if __name__ == '__main__':
    (fm, _, _), (fc, X, ps), (fp, _, _) = f('m'), f('c'), f('p')
    print(float(fm), float(fc), float(fp))
    t0 = 9345985256
    tm, tc, tp = Fraction(t0 - 40, 10**10), Fraction(t0, 10**10), Fraction(t0 + 40, 10**10)
    slope = (fp - fm) / (tp - tm)
    print('slope', float(slope), 'curv', float((fp - 2*fc + fm) / (tp - tc)**2))
    root = tc - fc / slope
    print('root', float(root), 'root*1e13', float(root * 10**13))
    print('U(0) = x(1) =', X[1 - ps[0]] / S, 'norm', max(abs(x) for x in X) / S)
    nz = [p for p, x in zip(ps, X) if x != 0]; print('support', nz[0], nz[-1])

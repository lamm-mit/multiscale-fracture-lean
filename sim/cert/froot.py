from fixpt import *
from fractions import Fraction
def f(tag):
    T, ps, X = solve(tag, verbose=False)
    E = load(f'/tmp/ktest/E1_{tag}.txt')
    PL = -ps[0]
    def z(p):
        s = 0
        for q, v in entries(E, p):
            if ps[0] <= q <= ps[-1]: s += v * X[q + PL]
        return Fraction(s, S * S)
    return Fraction(5, 3) * z(-2) - Fraction(25, 9) * z(-4) - 1
if __name__ == '__main__':
    fm, fc, fp = f('m'), f('c'), f('p')
    print(float(fm), float(fc), float(fp))
    tm, tc, tp = Fraction(2230450028, 10**10), Fraction(2230450068, 10**10), Fraction(2230450108, 10**10)
    slope = (fp - fm) / (tp - tm)
    print('slope', float(slope), 'curv', float((fp - 2*fc + fm) / (tp - tc)**2))
    root = tc - fc / slope
    print('root', float(root), 'root*1e13', float(root * 10**13))

"""Float study of the interpolation (line) certificate: 4 nodes on a line tau = tau0 + dl + c*s."""
import numpy as np, math, sys, scipy.linalg as sl, scipy.optimize as so
sys.path.insert(0, '/root/work/num')
import fp
from range_study import setup
setup(5/3, lo=-80, hi=130)
SIZE = fp.SIZE; P = fp.P; OM = fp.OM
w0 = 0.9341185; T0 = 1/w0
f = lambda e: fp.solve(e, w=w0)['e_switch']-1
s0 = fp.solve(so.brentq(f, -1.95, -1.80, xtol=1e-14), w=w0); tau0 = s0['tau']; n0 = s0['n0']
A1, c1 = fp.gen(n0); A2, c2 = fp.gen(n0+1)
def ext(A, cv):
    B = np.zeros((SIZE+1, SIZE+1)); B[:SIZE,:SIZE] = A; B[:SIZE,SIZE] = cv; return B
B1 = ext(A1, c1); B2 = ext(A2, c2)
Sh = np.zeros((SIZE+1, SIZE+1)); Sh[np.arange(SIZE-2), np.arange(2, SIZE)] = 1/OM; Sh[SIZE,SIZE] = 1
cut = slice(2*40, SIZE-2*60)
nrm = lambda M: np.abs(M)[cut].sum(1).max()
vn = lambda v: np.abs(v[:SIZE])[cut].max()
ls = np.zeros(SIZE+1); ls[P(n0+1,0)] = OM**-(n0+1); ls[P(n0,0)] = -OM**-n0
def Mop(T, tau): return Sh@sl.expm(B2*(T-tau))@sl.expm(B1*tau)
def fix(T, tau):
    M = Mop(T, tau); x = np.linalg.solve(np.eye(SIZE)-M[:SIZE,:SIZE], M[:SIZE,SIZE]); return np.append(x, 1.0), M
c = -3860/256; al = 4.37
h = float(sys.argv[1]) if len(sys.argv) > 1 else 4e-6
dl = float(sys.argv[2]) if len(sys.argv) > 2 else 5e-7
for sgn in (-1, 1):
    nodes = [h*u/3 for u in (-3, -1, 1, 3)]
    V = [fix(T0+s, tau0+sgn*dl+c*s)[0] for s in nodes]
    sv = [ls@(sl.expm(B1*(tau0+sgn*dl+c*s))@v) - 1 for s, v in zip(nodes, V)]
    print('line', sgn, 'strain-1 at nodes', ['%.3e' % v for v in sv])
    # monomial coefficients in u = 3 s / h
    C3 = (-V[0]+3*V[1]-3*V[2]+V[3])/48; C2 = (V[0]-V[1]-V[2]+V[3])/16
    C1 = (V[0]-27*V[1]+27*V[2]-V[3])/48; C0 = (-3*V[0]+27*V[1]+27*V[2]-3*V[3])/48
    Cs = [C0, C1, C2, C3]
    xk = [vn(Cs[k])*3**k for k in range(4)]   # h^k ||x_k||
    print('  h^k||x_k||:', ['%.3e' % v for v in xk])
    a = abs(1-c)*al*h; b = abs(c)*al*h
    hi = sum(a**m/math.factorial(m)*b**n/math.factorial(n)*xk[k] for m in range(4) for n in range(4) for k in range(4) if m+n+k > 3)
    rem = ((a**4/24*math.exp(a))*math.exp(b) + math.exp(a)*(b**4/24*math.exp(b)))*sum(xk)
    N2 = 1.85; N1 = 3.68
    rho = N2*N1*(hi+rem)
    lam = 36
    res = 1e-15
    bound = lam*(res+rho)+rho
    # true residual of the interpolant
    worst = 0; worsts = 0
    for s in np.linspace(-h, h, 9):
        u = 3*s/h; xt = sum(Cs[k]*u**k for k in range(4))
        T = T0+s; tau = tau0+sgn*dl+c*s
        xs, M = fix(T, tau)
        worst = max(worst, vn(M@xt-xt)); worsts = max(worsts, vn(xs-xt))
    print('  high %.2e rem %.2e rho %.2e  bound on residual %.2e (eps %.2e); true residual %.2e, true orbit error %.2e' % (N2*N1*hi, N2*N1*rem, rho, bound, 1410*bound, worst, worsts))
    mid = (max(sv)+min(sv))/2; spread = (max(sv)-min(sv))/2
    print('  strain bound: mid %.3e + lam*spread %.3e + 8/3*3.7*eps %.2e' % (mid, lam*spread, 8/3*3.72*1410*bound))

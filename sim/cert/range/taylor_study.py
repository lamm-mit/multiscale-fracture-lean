"""Float study of the order-K Taylor (line) certificate in the period T around w0 = 0.9341185."""
import numpy as np, math, sys, scipy.linalg as sl, scipy.optimize as so
sys.path.insert(0, '/root/work/num')
import fp
from range_study import setup
setup(5/3, lo=-80, hi=130)
SIZE = fp.SIZE; P = fp.P; OM = fp.OM
w0 = 0.9341185; T0 = 1/w0
def root(w):
    f = lambda e: fp.solve(e, w=w)['e_switch']-1
    r = so.brentq(f, -1.95, -1.80, xtol=1e-14); s = fp.solve(r, w=w); return s['tau'], s
tau0, s0 = root(w0)
dT = 2e-6
taup, _ = root(1/(T0+dT)); taum, _ = root(1/(T0-dT))
c = (taup-taum)/(2*dT); print('tau0', tau0, 'c = dtau/dT', c, 'curv', (taup-2*tau0+taum)/dT**2)
n0 = s0['n0']
A1, c1 = fp.gen(n0); A2, c2 = fp.gen(n0+1)
def ext(A, cv):
    B = np.zeros((SIZE+1, SIZE+1)); B[:SIZE,:SIZE] = A; B[:SIZE,SIZE] = cv; return B
B1 = ext(A1, c1); B2 = ext(A2, c2)
Sh = np.zeros((SIZE+1, SIZE+1)); Sh[np.arange(SIZE-2), np.arange(2, SIZE)] = 1/OM; Sh[SIZE,SIZE] = 1
E1 = sl.expm(B1*tau0); E2 = sl.expm(B2*(T0-tau0))
cut = slice(2*40, SIZE-2*60)   # ignore truncation boundary rows
nrm = lambda M: np.abs(M)[cut].sum(1).max()
vn = lambda v: np.abs(v[:SIZE]).max()
K = 6
a, b = (1-c), c
G = []
for k in range(K+1):
    Gk = np.zeros_like(B1)
    for m in range(k+1):
        n = k-m
        Gk += np.linalg.matrix_power(a*B2, m)@np.linalg.matrix_power(b*B1, n)/(math.factorial(m)*math.factorial(n))
    G.append(Gk)
M = [Sh@E2@Gk@E1 for Gk in G]
print('norm M_k:', ['%.3g' % nrm(m) for m in M], ' ||S E2||', nrm(Sh@E2), '||E1||', nrm(E1))
# Taylor coefficients of the fixed point: x = M x, x[SIZE] = 1
I = np.eye(SIZE)
L0 = M[0][:SIZE,:SIZE]; b0 = M[0][:SIZE,SIZE]
x = [np.append(np.linalg.solve(I-L0, b0), 1.0)]
for k in range(1, K+1):
    rhs = sum(M[i]@x[k-i] for i in range(1, k+1))[:SIZE]
    x.append(np.append(np.linalg.solve(I-L0, rhs), 0.0))
print('norm x_k:', ['%.3g' % vn(v) for v in x])
print('r coefficient: -x_k[u_0]:', ['%.4g' % (-v[P(0,0)]) for v in x[:4]])
# strain at switch: z(dT) = exp((tau0 + c dT) B1) x(dT); coefficients
ls = np.zeros(SIZE+1); ls[P(n0+1,0)] = OM**-(n0+1); ls[P(n0,0)] = -OM**-n0
zc = []
for k in range(4):
    zk = sum(E1@np.linalg.matrix_power(b*B1, m)@x[k-m]/math.factorial(m) for m in range(k+1))
    zc.append(ls@zk)
print('strain coefficients along the line:', zc)
AP = 1410.0; r1 = (abs(a)+abs(b))*4.37
for Kc in (1, 2, 3, 4, 5):
    for hT in (1e-6, 3e-6, 1e-5, 3.5e-5, 1e-4):
        r = r1*hT
        rem = r**(Kc+1)/math.factorial(Kc+1)*math.exp(r)*nrm(Sh@E2)*nrm(E1)
        xs = sum(vn(x[j])*hT**j for j in range(Kc+1))
        hi = sum(hT**k*sum(nrm(M[i])*vn(x[k-i]) for i in range(max(0,k-Kc), min(Kc,k)+1) if 0 <= k-i <= Kc) for k in range(Kc+1, 2*Kc+1))
        print('K %d hT %.1e: remainder %.2e higher %.2e  eps = %.2e   (x variation over box %.2e)' % (Kc, hT, rem*xs, hi, AP*(rem*xs+hi), vn(x[1])*hT))

"""Numerical check of admissibility of the steady lattice crack (not part of the proof).

For the chain with bond stiffness k, substrate stiffness kp and b = m w^2 (crack speed
v/c = sqrt(b/k)), this evaluates the Wiener-Hopf solution ahead of the tip,

    U^+(xi) = K_+(0) / K_+(xi),   K = g xi^2 (xi^2 - xi1^2) / (h (xi^2 - zeta1^2)),

with h = 2k(1 - cos xi) - b xi^2, g = kp + h, by an FFT factorization on the real axis, and
then U(eta) = (1/pi) int Re U^+(xi) cos(xi eta) d xi for eta > 0.

Admissibility means |U(eta)| < |U(0)| for all eta > 0 (no substrate spring ahead of the tip
is stretched to the snapping stretch before the tip arrives).

Result of the scan below (kp/k = 0.1 ... 100, v/c = 0.5 ... 0.99): in every case
0 <= U(eta)/U(0) < 1 for eta > 0, i.e. the steady crack is admissible.  The stronger
property Re U^+ >= 0 (which implies admissibility by a positive-definiteness argument) holds
in most of the range but fails slightly for stiff substrates at the lowest speeds
(kp/k = 10 at 0.5c, kp/k = 100 at 0.5c and 0.6c).
"""
import numpy as np, sys
def brentq(f,a,b):
    fa=f(a)
    for _ in range(200):
        m=0.5*(a+b); fm=f(m)
        if fa*fm<=0: b=m
        else: a=m; fa=fm
    return 0.5*(a+b)
def run(k,kp,b,L=4000.0,n=2**21,verbose=False):
    h=lambda x: 2*k*(1-np.cos(x))-b*x*x
    g=lambda x: kp+h(x)
    # roots
    xs=np.linspace(1e-3,60,600001)
    hv=h(xs); i=np.where(hv[:-1]*hv[1:]<0)[0]
    gv=g(xs); j=np.where(gv[:-1]*gv[1:]<0)[0]
    if len(i)!=1 or len(j)!=1: return None
    x1=brentq(h,xs[i[0]],xs[i[0]+1]); z1=brentq(g,xs[j[0]],xs[j[0]+1])
    x=(np.arange(n)-n//2)*(2*L/n)+ (L/n)   # avoid 0 exactly
    # M = g/h * x^2 (x^2-x1^2)/((x^2-z1^2)(x^2+1)), handle removable pts numerically
    with np.errstate(all='ignore'):
        M=g(x)/h(x)*x*x*(x*x-x1*x1)/((x*x-z1*z1)*(x*x+1))
    bad=~np.isfinite(M)|(M<=0)
    if bad.any():
        M[bad]=np.interp(x[bad],x[~bad],M[~bad])
    f=np.log(M)
    # Lambda_plus on real axis = f/2 + (i/2) Hilb, with Lambda_+ = int_0^inf lam(s) e^{i x s} ds
    F=np.fft.fft(np.fft.ifftshift(f))   # sum f(x) e^{-i x s}
    # lam(s) = (1/2pi) int f e^{-ixs} dx ; Lambda_+(x) = int_{s>0} lam(s) e^{ixs} ds => keep positive s (freq index positive), half weight at 0
    w=np.zeros(n); w[0]=0.5; w[1:n//2]=1.0; w[n//2]=0.5
    Lp=np.fft.fftshift(np.fft.ifft(F*w))
    # shift-correction for half-sample offset ignored (use fft on offset grid: phases)
    Mp=np.exp(Lp)
    Mp0=np.interp(0.0,x,Mp.real)+1j*np.interp(0.0,x,Mp.imag)
    Up=1j*Mp0/((x+1j)*Mp)
    return x,Up,x1,z1
def U_of_eta(x,Up,etas):
    dx=x[1]-x[0]
    re=Up.real
    return np.array([np.sum(re*np.cos(x*e))*dx/np.pi for e in etas])
if __name__ == "__main__":
    k = 1.0
    for kp in [0.1, 1.0, 10.0, 100.0]:
        for v in [0.5, 0.6, 0.7, 0.8, 0.9, 0.99]:
            res = run(k, kp, v * v, L=2000.0, n=2 ** 20)
            if res is None:
                print(kp, v, "not in the one-root regime")
                continue
            x, Up, x1, z1 = res
            m = np.abs(x) < 300
            Kp = 1j / Up
            th = np.angle(Kp[m & (x > 0)])
            etas = np.linspace(0, 20, 401)
            U = U_of_eta(x, Up, etas)
            print(f"kp={kp} v={v} min Re U+ = {Up.real[m].min():.3e} "
                  f"arg K+ in [{th.min():.4f},{th.max():.4f}] "
                  f"max|U|/U0 = {np.max(np.abs(U[1:])) / abs(U[0]):.4f} "
                  f"min U/U0 = {np.min(U) / U[0]:.4f}", flush=True)

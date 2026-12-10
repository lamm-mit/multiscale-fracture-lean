# lambda(s) = (1/2pi) int ell(t) e^{-its} dt : is it single-signed?  what is its L1 norm?
import mpmath as mp, numpy as np, sys
mp.mp.dps = 30
k=mp.mpf(1); kp=k/10
def G0(s):
    t=mp.sqrt(s); return 2*k*(1-mp.cos(t))/s
for b in sys.argv[1:]:
    b=mp.mpf(b)
    xi=mp.findroot(lambda t: G0(t*t)-b, 1.5); a=xi**2
    Phi=lambda s: (b-G0(s))/(s-a)
    Psi=lambda s: 1/Phi(s)
    g=lambda s: kp - s*(s-a)*Phi(s)
    c=mp.findroot(g, a+0.3)
    q=mp.findroot(lambda u: kp+u*(u+a)*( (b-mp.re(2*k*(1-mp.cosh(mp.sqrt(u)))/(-u)))/(-u-a)), 0.5); q=-q
    def Ps(s):
        if s<0:
            u=-s; return (s-a)/(b-(2*k*(mp.cosh(mp.sqrt(u))-1)/u))
        return Psi(s)
    D0=(Ps(c)-Ps(q))/(c-q)
    Tk=lambda s: ((Ps(s)-Ps(c))/(s-c)-D0)/(s-q)
    dt=0.01; T=600.0
    ts=np.arange(0,T+dt/2,dt)+1e-7
    el=np.array([float(mp.log(1-kp*Tk(mp.mpf(t)**2))) for t in ts])
    A=-el[-1]*ts[-1]**2
    print("b",float(b),"ell0",el[0],"A",A)
    ss=np.concatenate([np.arange(0,0.5,0.01),np.arange(0.5,8,0.02)])
    lam=[]
    w=np.ones_like(ts)*dt; w[0]=w[-1]=dt/2
    # Simpson
    w=np.ones_like(ts); w[1:-1:2]=4; w[2:-1:2]=2; w*=dt/3
    for s in ss:
        v=2*np.sum(w*el*np.cos(ts*s))/(2*np.pi)
        lam.append(v)
    lam=np.array(lam)
    L1=2*np.trapezoid(np.abs(lam),ss); I=2*np.trapezoid(lam,ss)
    print("  L1 =",L1," int =",I," max pos =",lam.max()," min =",lam.min())
    for s0 in [0,0.05,0.1,0.2,0.4,0.6,0.8,0.9,1.0,1.1,1.5,2.0,2.5,3,4,6]:
        i=np.argmin(abs(ss-s0)); print(f"   s={ss[i]:.2f} lam={lam[i]:+.3e}")

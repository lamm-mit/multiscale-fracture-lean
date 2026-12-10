import mpmath as mp, sys
mp.mp.dps = 40
k=mp.mpf(1); kp=k/10
def G0(s):
    s=mp.mpf(s)
    if abs(s)<mp.mpf('1e-12'): return k*(1-s/12)
    t=mp.sqrt(s)
    return mp.re(2*k*(1-mp.cos(t))/s)
for b in sys.argv[1:]:
    b=mp.mpf(b)
    xi=mp.findroot(lambda t: G0(t*t)-b, 1.5); a=xi**2
    Phi=lambda s: (b-G0(s))/(s-a)
    Psi=lambda s: 1/Phi(s)
    g=lambda s: kp - s*(s-a)*Phi(s)
    c=mp.findroot(g, a+0.3); q=mp.findroot(g, -0.1)
    D0=(Psi(c)-Psi(q))/(c-q)
    Tk=lambda s: ((Psi(s)-Psi(c))/(s-c)-D0)/(s-q)
    ell=lambda t: mp.log(1-kp*Tk(t*t+mp.mpf('1e-9')))
    h=mp.mpf('1e-6'); dl=lambda t:(ell(t+h)-ell(t-h))/(2*h)
    print("b",float(b))
    for t in [0,1,2,3,4,4.5,5,6,6.28,7,8,9.42,10,12.57,15,20,30]:
        t=mp.mpf(t)
        print(f"  t={float(t):5.2f} ell={float(ell(t)):+.3e} ell'={float(dl(t)):+.3e} Tk={float(Tk(t*t+mp.mpf('1e-9'))):+.4e} ell*t^2={float(ell(t)*t*t):+.4f}")
    for (lo,hi,n) in [(0,4.5,10),(4.5,30,60),(30,300,90)]:
        A=2*mp.quad(lambda t: abs(ell(t)), mp.linspace(lo,hi,n))
        B=2*mp.quad(lambda t: dl(t)**2, mp.linspace(lo,hi,n))
        print(f"  [{lo},{hi}] int|l|={float(A):.5f} int l'^2={float(B):.3e}")

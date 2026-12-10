# true sizes of the tip-kernel pieces (singularity-safe, mpmath high precision)
import mpmath as mp, sys
mp.mp.dps = 40
k=mp.mpf(1); kp=k/10
def G0(s):
    s=mp.mpf(s)
    if abs(s)<mp.mpf('1e-12'): return k*(1-s/12)
    t=mp.sqrt(s)  # complex for s<0
    return mp.re(2*k*(1-mp.cos(t))/s)
def run(b):
    b=mp.mpf(b)
    xi=mp.findroot(lambda t: G0(t*t)-b, 1.5); a=xi**2
    Phi=lambda s: (b-G0(s))/(s-a) if abs(s-a)>mp.mpf('1e-15') else -mp.diff(G0,a)
    Psi=lambda s: 1/Phi(s)
    g=lambda s: kp - s*(s-a)*Phi(s)
    c=mp.findroot(g, a+0.3); q=mp.findroot(g, -0.1)
    ze=mp.sqrt(c); be=mp.sqrt(-q)
    D0=(Psi(c)-Psi(q))/(c-q)
    def Tk(s):
        if abs(s-c)<mp.mpf('1e-12') or abs(s-q)<mp.mpf('1e-12'): s=s+mp.mpf('1e-9')
        return ((Psi(s)-Psi(c))/(s-c)-D0)/(s-q)
    ell=lambda t: mp.log(1-kp*Tk(t*t))
    # sup of Tk, Tk1 on [-1.1, 20.25]
    ss=[mp.mpf(-1.1)+mp.mpf(i)*(20.25+1.1)/400 for i in range(401)]
    tk=[Tk(s) for s in ss]
    h=mp.mpf('1e-6')
    tk1=[(Tk(s+h)-Tk(s-h))/(2*h) for s in ss[::8]]
    ph=[Phi(s) for s in ss]
    # only s<=4.5^2 region and separately s<=6
    P=2*mp.quad(lambda t: abs(ell(t)), mp.linspace(0,30,61))/(2*mp.pi)
    Ptail=2*mp.quad(lambda t: abs(ell(t)), mp.linspace(30,400,75))/(2*mp.pi)
    dl=lambda t: (ell(t+h)-ell(t-h))/(2*h)
    Q2=2*mp.quad(lambda t: dl(t)**2, mp.linspace(0,30,61))
    supl=max(abs(ell(mp.mpf(i)/20)) for i in range(0,400))
    print(f"b={float(b):.3f} xi={float(xi):.4f} ze={float(ze):.4f} be={float(be):.4f} "
          f"sup|Tk|={float(max(abs(x) for x in tk)):.4f} sup|Tk1|={float(max(abs(x) for x in tk1)):.5f} "
          f"minPhi={float(min(ph)):.4f} Phi(a)={float(Phi(a)):.4f} sup|l|={float(supl):.2e} "
          f"P={float(P):.5f}+{float(Ptail):.5f} intl'2={float(Q2):.3e}")
    return
for b in sys.argv[1:]: run(b)

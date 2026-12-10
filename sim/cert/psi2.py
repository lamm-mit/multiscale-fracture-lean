import mpmath as mp
mp.mp.dps=40
k=mp.mpf(1)
def G(s):
    s=mp.mpf(s)
    if abs(s)<mp.mpf('1e-12'): return 1-s/12
    t=mp.sqrt(s)  # complex ok
    return mp.re(2*(1-mp.cos(t))/s)
def Phi(s,a,b):
    return (G(s)-b)/(a-s)
def roots(b,kp):
    a=mp.findroot(lambda s:G(s)-b,(mp.mpf('1e-6'),39),solver='bisect')
    I=lambda s:b*s-s*G(s)
    c=mp.findroot(lambda s:I(s)-kp,(a,39.4),solver='bisect')
    be2=mp.findroot(lambda u:I(-u)-kp,(mp.mpf('1e-12'),50),solver='bisect')
    return a,c,be2
for bb in ['0.25','0.3','0.4','0.6','0.8','0.95','0.99','0.999']:
    b=mp.mpf(bb); kp=mp.mpf('0.01')
    a,c,be2=roots(b,kp)
    Psi=lambda s:1/Phi(s,a,b)
    pts=[-be2+ (30+be2)*i/300 for i in range(301)]
    pts=[p for p in pts if abs(p-a)>0.02]
    d2=[abs(mp.diff(Psi,p,2,h=mp.mpf('1e-6'))) for p in pts]
    d3=[abs(mp.diff(Psi,p,3,h=mp.mpf('1e-5'))) for p in pts]
    d1=[abs(mp.diff(Psi,p,1)) for p in pts]
    ph=[Phi(p,a,b) for p in pts]
    def mx(l,s1): return max(v for v,p in zip(l,pts) if p<=s1)
    print(f"b={bb} a={float(a):.3f} c={float(c):.4f} be2={float(be2):.4f} | sup Psi''/2 (20,25,30)= {float(mx(d2,20)/2):.4f} {float(mx(d2,25)/2):.4f} {float(mx(d2,30)/2):.4f} | Psi'''/6= {float(mx(d3,20)/6):.5f} {float(mx(d3,25)/6):.5f} {float(mx(d3,30)/6):.5f} | min Phi(30)={float(min(ph)):.4f} Phi(0)={float(Phi(0,a,b)):.4f} supPsi'={float(mx(d1,30)):.3f}")

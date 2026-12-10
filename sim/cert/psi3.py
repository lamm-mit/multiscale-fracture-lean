import mpmath as mp
mp.mp.dps=40
def G(s):
    s=mp.mpf(s)
    if abs(s)<mp.mpf('1e-12'): return 1-s/12
    t=mp.sqrt(s)
    return mp.re(2*(1-mp.cos(t))/s)
for bb in ['0.25','0.6','0.95']:
    b=mp.mpf(bb)
    a=mp.findroot(lambda s:G(s)-b,(mp.mpf('1e-6'),39),solver='bisect')
    Phi=lambda s:(G(s)-b)/(a-s)
    print("b",bb,"a",float(a))
    for s in [-0.3,0,2,5,8,11,14,17,20,25,30]:
        if abs(s-float(a))<0.05: s+=0.1
        p=Phi(s); p1=mp.diff(Phi,s,1); p2=mp.diff(Phi,s,2,h=mp.mpf('1e-6'))
        g1=mp.diff(G,s,1); g2=mp.diff(G,s,2,h=mp.mpf('1e-6')); g3=mp.diff(G,s,3,h=mp.mpf('1e-5')); g4=mp.diff(G,s,4,h=mp.mpf('1e-4'))
        print(f" s={s:5.1f} Phi={float(p):.4f} Phi'={float(p1):.5f} Phi''={float(p2):.6f} | 2P'^2/P^3={float(2*p1**2/p**3):.4f} -P''/P^2={float(-p2/p**2):.4f} Psi''={float(2*p1**2/p**3-p2/p**2):.4f} | G'={float(g1):.4f} G''={float(g2):.5f} G'''={float(g3):.6f} G4={float(g4):.7f}")

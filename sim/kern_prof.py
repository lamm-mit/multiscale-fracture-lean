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
    print("b",float(b),"a",float(a))
    for s in [-1.1,-0.5,0,1,2,3,4,6,8,10,12,14,16,16.81,18,20.25]:
        s=mp.mpf(s)+mp.mpf('1e-7')
        p=[mp.diff(Phi,s,n) for n in range(4)]
        q=[mp.diff(Psi,s,n) for n in range(4)]
        print(f" s={float(s):6.2f} Phi {float(p[0]):.5f} {float(p[1]):.3e} {float(p[2]):.3e} {float(p[3]):.3e} | Psi {float(q[0]):.3f} {float(q[1]):.4f} {float(q[2]):.5f} {float(q[3]):.6f}")

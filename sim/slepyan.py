# Test: R/Gamma = prod over real root pairs (zeta_j/xi_j)^(+-2) ?
import numpy as np
def roots(f, lo, hi, n=200000):
    x=np.linspace(lo,hi,n); y=f(x); out=[]
    for i in np.where(np.sign(y[:-1])*np.sign(y[1:])<0)[0]:
        a,b=x[i],x[i+1]
        for _ in range(80):
            m=(a+b)/2
            if f(a)*f(m)<=0: b=m
            else: a=m
        out.append((a+b)/2)
    return out
def formula(kp,v):
    h=lambda x: 2*(1-np.cos(x))-v*v*x*x
    g=lambda x: kp+2*(1-np.cos(x))-v*v*x*x
    xs=roots(h,1e-6,200); zs=roots(g,1e-6,200)
    return xs,zs
data=[(0.1,0.1786,1.0455),(0.1,0.3268,1.0148),(0.1,0.4941,1.0159),(0.1,0.6591,1.0272),(0.1,0.8065,1.0714),(0.1,0.8897,1.1676),
      (0.01,0.1976,1.0050),(0.01,0.3327,1.0015),(0.01,0.9026,1.0240),(1.0,0.4464,1.1481),(1.0,0.6098,1.2121),(1.0,0.7576,1.3793),(1.0,0.8459,1.6701)]
for kp,v,R in data:
    xs,zs=formula(kp,v)
    # naive pairing in order
    n=min(len(xs),len(zs))
    p_all=np.prod([(zs[i]/xs[i])**2 for i in range(n)])
    # signed by group-velocity: sign of h'(xi)
    hp=lambda x: 2*np.sin(x)-2*v*v*x
    p_signed=np.prod([(zs[i]/xs[i])**(2*(-np.sign(hp(xs[i])))) for i in range(n)])
    print(f"kp={kp} v={v} measured R/G={R:.4f}  nroots h={len(xs)} g={len(zs)}  first-pair={(zs[0]/xs[0])**2:.4f} all={p_all:.4f} signed={p_signed:.4f}")

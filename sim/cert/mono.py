import numpy as np
def brentq(f,a,b):
    fa=f(a)
    for _ in range(200):
        m=0.5*(a+b); fm=f(m)
        if fa*fm<=0: b=m
        else: a=m; fa=fm
    return 0.5*(a+b)
k=1.0
for kp in [0.001,0.01,0.1,1.0,10.0,100.0]:
    for v in [0.5,0.55,0.6,0.7,0.8,0.9,0.99]:
        b=v*v
        h=lambda x: 2*k*(1-np.cos(x))-b*x*x
        g=lambda x: kp+h(x)
        xs=np.linspace(1e-3,200,2000001)
        hv=h(xs); i=np.where(hv[:-1]*hv[1:]<0)[0]
        gv=g(xs); j=np.where(gv[:-1]*gv[1:]<0)[0]
        x1=brentq(h,xs[i[0]],xs[i[0]+1]); z1=brentq(g,xs[j[0]],xs[j[0]+1])
        t=np.linspace(1e-3,100,1000001)
        with np.errstate(all='ignore'):
            K=g(t)/h(t)*t*t*(t*t-x1*x1)/(t*t-z1*z1)
        ok=np.isfinite(K)&(np.abs(t-x1)>1e-3)&(np.abs(t-z1)>1e-3)
        t2=t[ok];K2=K[ok]
        dK=np.diff(K2); dQ=np.diff(K2/t2**2)
        print(f"kp={kp} v={v} roots h:{len(i)} g:{len(j)} K incr: {np.all(dK>-1e-9)} (min dK {dK.min():.2e})  K/t^2 decr: {np.all(dQ<1e-9)} (max dQ {dQ.max():.2e})")

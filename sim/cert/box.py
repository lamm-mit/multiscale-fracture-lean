import numpy as np
from adm import run
k=1.0
def roots(kp,b):
    h=lambda x: 2*k*(1-np.cos(x))-b*x*x
    xs=np.linspace(1e-3,12,1200001)
    hv=h(xs); i=np.where(hv[:-1]*hv[1:]<0)[0]; gv=hv+kp; j=np.where(gv[:-1]*gv[1:]<0)[0]
    return xs[i[0]],xs[j[0]],len(i),len(j)
print("v kp/k | minRe U+ (|x|<300) | K incr? | K/x^2 decr? (first violation x)")
for v in [0.5,0.52,0.55,0.6,0.65,0.7,0.75,0.8,0.9,0.97]:
    b=v*v
    for kp in [0.05,0.2,0.5,1.0]:
        x1,z1,n1,n2=roots(kp,b)
        t=np.linspace(0.01,200,2000001)
        h=2*k*(1-np.cos(t))-b*t*t; g=h+kp
        with np.errstate(all='ignore'):
            R=(g/h)*(t*t-x1*x1)/(t*t-z1*z1)
        ok=np.isfinite(R)&(np.abs(t-x1)>2e-3)&(np.abs(t-z1)>2e-3)
        tt=t[ok]; R=R[ok]; K=R*tt*tt
        dK=np.diff(K); dR=np.diff(R)
        # skip the diffs across removed points
        gap=np.diff(tt)>2e-4
        dK[gap]=1; dR[gap]=-1
        vK=tt[:-1][dK<0]; vR=tt[:-1][dR>0]
        r=run(k,kp,b,L=2000.0,n=2**20); x,Up,_,_=r; m=np.abs(x)<300
        print(f"{v:5} {kp:5} | {Up.real[m].min():+.2e} | {'yes' if len(vK)==0 else 'NO at %.2f'%vK[0]} | {'yes' if len(vR)==0 else 'NO at %.2f (n=%d)'%(vR[0],len(vR))}",flush=True)

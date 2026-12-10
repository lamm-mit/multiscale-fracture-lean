"""Float survey for step 4: delta = U - (U(0)/H(0)) H near the crossing bond, for a range of crossing positions."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
from scipy.optimize import brentq
fp.K1=0.25; kap=0.75
def prof(etas,w):
    s=fp.solve(etas,w=w,nsub=40); eta,U=s['eta'],s['U']
    return (lambda q: np.interp(q,eta,U)), s['e_switch']
def run(w):
    Hf,_=prof(-28.0,w); H0=Hf(0.0); H=lambda q: Hf(q)/H0
    phi=lambda e: prof(e,w)[1]-1
    ets=np.arange(-4.5,-0.9,0.1); ph=[phi(e) for e in ets]
    root=None
    for i in range(len(ets)-1,0,-1):
        if ph[i-1]>0 and ph[i]<0: root=brentq(phi,ets[i-1],ets[i],xtol=1e-7); break
    print('w',w,'crack etas*',round(root,4))
    print(' etas     phi      r     r*eH-1    rho    max|dlt|win  max|dlt\'|win  dlt(es) dlt(es+1) max|dlt|>es+1  Smin   Smax  eps')
    for es in list(np.arange(root-0.8,root+0.01,0.2))+[root]+list(np.arange(root+0.2,-0.95,0.2)):
        Uf,e_s=prof(es,w); r=-Uf(0.0)/(-1.0) if False else Uf(0.0)
        d=lambda q: Uf(q)-r*H(q)
        q=np.linspace(es,es+1,201); dq=d(q); dd=np.gradient(dq,q)
        q2=np.linspace(es+1,0,200); 
        eH=H(es+1)-H(es)
        y=np.linspace(es,es+1,101)[:-1]; S=kap*(Uf(y)-Uf(y-1)-1)
        eps=Uf(-21)-Uf(-22)
        print(' %6.3f %8.4f %7.4f %8.4f %8.4f %9.2e %9.2e %9.2e %9.2e %9.2e %7.4f %7.4f %6.4f'%(es,e_s-1,-r,r*eH-1,(e_s-1)-(r*eH-1),abs(dq).max(),abs(dd).max(),dq[0],dq[-1],abs(d(q2)).max(),S.min(),S.max(),eps))
for w in map(float,sys.argv[1:]): run(w)

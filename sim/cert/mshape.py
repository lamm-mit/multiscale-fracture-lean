import numpy as np
from design import ell
for (v,kp) in [(0.5,1.0),(0.5,0.25),(0.6,1.0),(0.75,1.0),(0.9,1.0),(0.98,1.0),(0.5,0.02)]:
    b=v*v
    t,l,x1,z1,B=ell(kp,b,L=400.,n=2**20)
    p=t>0; t=t[p]; l=l[p]; s=t*t; M=-s*l
    dM=np.gradient(M,s)
    neg=np.where(dM<0,dM,0.0)
    gam=z1**2-x1**2-B*B-kp/b
    # integral of negative part of M' ds, and location
    i0=np.argmax(dM<-1e-9) if (dM<-1e-9).any() else -1
    print(f"v={v} kp={kp} beta={B:.3f} max l={l.max():+.5f} min l={l.min():+.4f} |gamma|={-gam:.3f} kp/b={kp/b:.3f} M range [{M.min():.4f},{M.max():.4f}] first M'<0 at t={t[i0]:.2f} total decrease of M={-(neg*np.gradient(s)).sum():.4f} M(t=3,6,10,20,50)={np.round(np.interp([3,6,10,20,50],t,M),3)}")

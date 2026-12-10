import numpy as np, fp, range_study as rs
w=0.934; rs.setup(5/3)
s=fp.solve(-1.8710, w=w, nsub=24)   # approx root
import scipy.optimize as so
r=so.brentq(lambda e: fp.solve(e,w=w)['e_switch']-1,-1.9,-1.84,xtol=1e-11)
s=fp.solve(r,w=w,nsub=40); eta,U=s['eta'],s['U']
def fit(mask,cols,name):
    A=np.stack([c(eta[mask]) for c in cols],1); co,*_=np.linalg.lstsq(A,U[mask],rcond=None)
    res=A@co-U[mask]; print(name,'coef',np.round(co,5),'max resid %.2e'%abs(res).max(),'scale %.3f'%abs(U[mask]).max())
a=0.754; x1=1.271; b=4.109
import numpy as np
fit((eta>0)&(eta<10),[lambda e:np.exp(-0.7537*e)],'ahead 1 mode (all eta>0)')
fit((eta>1)&(eta<10),[lambda e:np.exp(-0.7537*e)],'ahead 1 mode (eta>1)')
fit((eta>r)&(eta<0),[lambda e:1+0*e,lambda e:e,lambda e:np.cos(x1*e),lambda e:np.sin(x1*e)],'strip 4 modes')
fit((eta>r-12)&(eta<r),[lambda e:1+0*e,lambda e:e,lambda e:np.exp(b*(e-r))],'wake 3 modes (all)')
fit((eta>r-12)&(eta<r-1),[lambda e:1+0*e,lambda e:e,lambda e:np.exp(b*(e-r))],'wake 3 modes (eta<etas-1)')
fit((eta>r-12)&(eta<r-1),[lambda e:1+0*e,lambda e:e],'wake linear only (eta<etas-1)')

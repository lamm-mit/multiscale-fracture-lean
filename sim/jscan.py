"""Fixed-eta_s affine problem in the junction model (explicit tip): amplitude s(eta_s) from the matching condition,
crossing residual phi(eta_s) = e(eta_s) - 1, conditioning."""
import numpy as np, sys
from hres import setup, kp
from hprofile import Hexplicit
k1=0.25; h=0.005; N=int(round(1/h)); g=np.arange(-30,1.5+h/2,h)
lam=np.maximum(1-abs(np.arange(-N,N+1)*h),0)*h; conv=lambda f: np.convolve(f,lam,mode='same')
def mk(w,off=0.5):
    b,L,dL,xi,ze,al,Kt=setup(w)
    Uh=lambda x: np.where(x>=0,-np.exp(-al*np.maximum(x,0)),Hexplicit(w,np.minimum(x,0),0))
    ehat=Uh(g+1)-Uh(g); aH=-kp/al
    def model(s,etas,don=1.0,nit=400):
        eta_d=etas+off; data=g>=eta_d-1e-9; soft=g<etas
        e=np.where(data,s*ehat,don)
        for it in range(nit):
            f=np.where(soft,k1*e+(1-k1)*don,e); en=(conv(f)+s*aH)/b
            d=abs(en[~data&(g>-25)]-e[~data&(g>-25)]).max(); e=np.where(data,s*ehat,en)
            if d<1e-14: break
        i_d=np.searchsorted(g,eta_d-1e-9)
        return e,np.interp(etas,g,e),(2*e[i_d-1]-e[i_d-2])-s*ehat[i_d]
    return model,xi
for w,c in ((0.904,-1.497),(0.934,-1.871),(0.964,-2.696)):
    model,xi=mk(w)
    print('w',w,'xi1',round(xi,4))
    for d in np.linspace(-0.6,0.6,13):
        es=round((c+d)/0.005)*0.005+0.0025
        _,E0,J0=model(0.0,es,1.0); _,E1,J1=model(1.0,es,0.0)
        s=-J0/J1; phi=s*E1+E0-1
        print('  etas %.4f  J1 %+.4f J0 %+.4f  s %.4f  E1 %.4f E0 %.4f  phi %+.4f'%(es,J1,J0,s,E1,E0,phi))

"""Sensitivity of the junction model to an error of the PHASE of the tip wave (the proved bound for
the factor is 0.079 rad): shift the wave phase by dphi, solve the two scalar equations, report
eta_s, r, max strain slope on the wake side, slope at the crossing."""
import numpy as np, scipy.optimize as so
from hres import setup, kp
import junction2 as J
k1=J.k1; g=J.g; h=J.h; conv=J.conv
def run(w,guess,dphi,off=0.5):
    b,L,dL,xi,ze,al,Kt=setup(w)
    eps=kp/((1-b)*al)
    def Hb(eta):
        U=eps*(eta-1/al)+2*np.real(-kp*np.exp(-1j*(xi*eta+dphi))/(dL(xi)*(xi+1j*al)))
        return U
    Uh=lambda x: np.where(x>=0,-np.exp(-al*np.maximum(x,0)),Hb(np.minimum(x,0)))
    ehat=Uh(g+1)-Uh(g); aH=-kp/al
    def model(s,etas,eta_d,nit=300):
        data=g>=eta_d-1e-9; soft=g<etas
        e=np.where(data,s*ehat,1.0)
        for it in range(nit):
            f=np.where(soft,k1*e+(1-k1),e); en=(conv(f)+s*aH)/b
            d=abs(en[~data&(g>-25)]-e[~data&(g>-25)]).max(); e=np.where(data,s*ehat,en)
            if d<1e-13: break
        i_d=np.searchsorted(g,eta_d-1e-9)
        return e,np.interp(etas,g,e)-1,(2*e[i_d-1]-e[i_d-2])-s*ehat[i_d]
    F=lambda p: model(p[0],p[1],p[1]+off)[1:3]
    sol=so.fsolve(F,guess,xtol=1e-10)
    e=model(sol[0],sol[1],sol[1]+off)[0]
    m=(g>-20)&(g<-0.0); de=np.diff(e[m])/h
    return sol[1],sol[0],de.max(),np.interp(sol[1],g[1:],np.diff(e)/h),e[np.searchsorted(g,-20)]
for w,gu,r in ((0.904,-1.50,0.90),(0.934,-1.87,0.65),(0.964,-2.70,0.37)):
    for dphi in (-0.079,-0.03,0,0.03,0.079):
        try:
            o=run(w,[r,gu],dphi)
            print('w %.3f dphi %+.3f: etas %.4f r %.4f max slope %.2e slope@cross %.3f wake %.4f'%((w,dphi)+o))
        except Exception as ex: print(w,dphi,'fail',ex)

"""Junction model with the EXPLICIT tip (Ktilde_+ = 1): ahead exp(-alpha eta), behind line + wave (+ nev decaying pairs).
Unknown strain on eta < eta_d by the tent contraction; two scalar equations for (r, eta_s). Compare with the direct solver."""
import numpy as np, scipy.optimize as so, fp, range_study as rs, sys
from hres import setup, kp
from hprofile import Hexplicit
rs.setup(5/3); k1=0.25
h=0.005; N=int(round(1/h)); g=np.arange(-30,1.5+h/2,h)
lam=np.maximum(1-abs(np.arange(-N,N+1)*h),0)*h; conv=lambda f: np.convolve(f,lam,mode='same')
def direct(w,gu):
    fp.K1=k1; f=lambda e: fp.solve(e,w=w)['e_switch']-1
    for d in (0.05,0.1,0.2,0.4):
        if f(gu-d)*f(gu+d)<0: break
    r=so.brentq(f,gu-d,gu+d,xtol=1e-11); s=fp.solve(r,w=w,nsub=100); return r,s['eta'],s['U']
def run(w,gu,nev,off,pert=None):
    b,L,dL,xi,ze,al,Kt=setup(w)
    Uh=lambda x: np.where(x>=0,-np.exp(-al*np.maximum(x,0)),Hexplicit(w,np.minimum(x,0),nev))
    ehat=Uh(g+1)-Uh(g)
    if pert is not None: ehat=ehat+pert(g)
    aH=-kp/al
    def model(s,etas,eta_d,nit=300):
        data=g>=eta_d-1e-9; soft=g<etas
        e=np.where(data,s*ehat,1.0)
        for it in range(nit):
            f=np.where(soft,k1*e+(1-k1),e); en=(conv(f)+s*aH)/b
            d=abs(en[~data&(g>-25)]-e[~data&(g>-25)]).max(); e=np.where(data,s*ehat,en)
            if d<1e-13: break
        i_d=np.searchsorted(g,eta_d-1e-9)
        return e,np.interp(etas,g,e)-1,(2*e[i_d-1]-e[i_d-2])-s*ehat[i_d]
    etaS,eta,U=direct(w,gu); r0=-np.interp(0.0,eta,U)
    def F(p): return model(p[0],p[1],p[1]+off)[1:3]
    sol=so.fsolve(F,[r0,etaS],xtol=1e-10)
    e=model(sol[0],sol[1],sol[1]+off)[0]
    etrue=np.interp(g+1,eta,U)-np.interp(g,eta,U)
    m=(g>-20)&(g<-0.0)
    de=np.diff(e[m])/h
    return etaS,r0,sol[1],sol[0],abs(e-etrue)[m].max(),de.max(),np.interp(sol[1],g[1:],np.diff(e)/h)
if __name__=='__main__':
    for w,gu in ((0.814,-1.03),(0.844,-1.13),(0.874,-1.28),(0.904,-1.50),(0.934,-1.87),(0.954,-2.33),(0.964,-2.70)):
        for nev,off in ((0,0.5),(1,0.5),(1,0.3)):
            try:
                o=run(w,gu,nev,off)
                print('w %.3f nev %d off %.1f: direct etas %.5f r %.5f | model etas %.5f r %.5f | strain err %.1e | max slope %.3e slope at crossing %.3f'%((w,nev,off)+o))
            except Exception as ex: print(w,nev,off,'failed',ex)

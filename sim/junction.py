"""Reduced junction model: tip data = normalized harmonic-type profile on a window [eta_d, eta_d+1],
unknown strain on eta < eta_d from the contraction w^2 e = Lam*F(e) + a. Predict r and eta_s."""
import numpy as np, scipy.optimize as so, fp, range_study as rs, sys
from speedlaw import law
w=float(sys.argv[1]) if len(sys.argv)>1 else 0.934; guess=float(sys.argv[2]) if len(sys.argv)>2 else -1.87
rs.setup(5/3)
def direct(k1,gu):
    fp.K1=k1; f=lambda e: fp.solve(e,w=w)['e_switch']-1
    for d in (0.05,0.1,0.2,0.4):
        if f(gu-d)*f(gu+d)<0: break
    r=so.brentq(f,gu-d,gu+d,xtol=1e-11); s=fp.solve(r,w=w,nsub=100); return r,s['eta'],s['U']
h=0.005; N=int(round(1/h)); g=np.arange(-30,1.5+h/2,h)
lam=np.maximum(1-abs(np.arange(-N,N+1)*h),0)*h; conv=lambda f: np.convolve(f,lam,mode='same')
# tip data from a DIFFERENT wake stiffness
rA,etaA,UA=direct(0.15,guess); r0A=-np.interp(0.0,etaA,UA)
ehat=(np.interp(g+1,etaA,UA)-np.interp(g,etaA,UA))/r0A
k1=0.25; kp=0.1; b=w*w
xi,ze,out=law(w,k1,kp); rho=(ze/xi)**2
aH=-(1-b)*np.sqrt(rho*kp/(1-b))      # a per unit r: (b-1) eps_s / r
def model(s,etas,eta_d,nit=200):
    data=g>=eta_d-1e-9; soft=g<etas
    e=np.where(data,s*ehat,1.0)
    for it in range(nit):
        f=np.where(soft,k1*e+(1-k1),e)
        en=(conv(f)+s*aH)/b
        d=abs(en[~data&(g>-25)]-e[~data&(g>-25)]).max(); e=np.where(data,s*ehat,en)
        if d<1e-13: break
    i_s=np.searchsorted(g,etas); i_d=np.searchsorted(g,eta_d-1e-9)
    es=np.interp(etas,g,e)
    jump=(2*e[i_d-1]-e[i_d-2])-s*ehat[i_d]     # continuity at eta_d (extrapolated)
    return e,es-1,jump,it
rB,etaB,UB=direct(0.25,guess); r0B=-np.interp(0.0,etaB,UB)
print('direct k1=0.25: etas %.5f r %.5f ; data from k1=0.15 run (etas %.4f, r %.5f)'%(rB,r0B,rA,r0A))
for eta_d in (rB+0.5,rB+0.7):
    F=lambda p: model(p[0],p[1],eta_d)[1:3]
    sol=so.fsolve(F,[r0B*1.02,rB+0.03],xtol=1e-10)
    e,R1,R2,it=model(sol[0],sol[1],eta_d)
    etrue=np.interp(g+1,etaB,UB)-np.interp(g,etaB,UB)
    m=(g>-20)&(g<eta_d)
    print('eta_d %.3f: predicted r %.5f etas %.5f (iters %d, residuals %.1e %.1e); max strain error on eta<eta_d %.2e; wake %.5f'%(eta_d,sol[0],sol[1],it,R1,R2,abs(e-etrue)[m].max(),e[np.searchsorted(g,-15)]))

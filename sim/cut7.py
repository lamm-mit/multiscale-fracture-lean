# Simplified scheme: pointwise bounds of E = H - w ahead of the tip (constants epsL on [0,x1], epsU on [0,0.7]),
# lower bound of the cut is concave in tau: check tau = 0 and 1 only.
# usage: cut7.py psi1 psi2 rL rU hL [T]
import numpy as np, sys
psi1,psi2,rL,rU,hL=[float(x) for x in sys.argv[1:6]]
TIGHT=len(sys.argv)>6
lam=0.0233; kpk=0.1; HR=0.0054; Frest=0.006
if TIGHT:
    XI=(0.7745,0.7805); BE=(0.9095,0.9125); RH=(0.7540,0.7600); H0=(0.4470,0.4530); P=(2.005,2.045)
else:
    XI=(0.7696,0.7855); BE=(0.9044,0.9181); RH=(0.7492,0.7644); H0=(0.4400,0.4603); P=(1.986,2.066)
def samples():
    for xi in np.linspace(*XI,3):
        for be in np.linspace(*BE,2):
            for th in (-lam,0,lam):
                chi=np.arctan(xi/be)+th
                for rho in RH:
                    for h0 in H0:
                        for p in P:
                            for e in (-lam,lam):
                                yield xi,be,chi,rho,h0,p,e
def w(x,xi,chi,rho,h0,p): return p*(h0-x-rho/(2*np.sin(xi/2))*(np.sin(chi-xi*x)-np.sin(chi)))
x=np.linspace(0,1.7,341)
eL=np.zeros_like(x); eU=np.zeros_like(x); cu=0
for xi,be,chi,rho,h0,p,e in samples():
    err=np.exp(e)*(0.1003+0.02385*be)
    HU=np.exp(e)*be*np.exp(-be*x)+err; HL=np.exp(e)*be*np.exp(-be*x)-err
    ww=w(x,xi,chi,rho,h0,p)
    eL=np.maximum(eL,(ww-HL)/p); eU=np.maximum(eU,(HU-ww)/p); cu=max(cu,h0)
print('epsL/p on [0,1]: %.4f  on [0,1.7]: %.4f ; epsU/p on [0,0.7]: %.4f; pointwise eL at 0,.5,1,1.5:'%(eL[x<=1].max(),eL.max(),eU[x<=0.7].max()),np.round(eL[[0,100,200,300]],4),'eU at 0,.3,.6',np.round(eU[[0,60,120]],4))
EL=eL.max(); EU=eU[x<=0.7].max()
al=min((np.arctan(xi/be)+th-psi)/xi-0.5 for xi in XI for be in BE for th in (-lam,lam) for psi in (psi1,psi2))
au=max((np.arctan(xi/be)+th-psi)/xi-0.5 for xi in XI for be in BE for th in (-lam,lam) for psi in (psi1,psi2))
def Psi(z): 
    zp=max(z,0.0)
    return -EL*(z+1-zp)-(2*EU+kpk*cu)*zp-6*HR
rest=Frest*(7/8+kpk*2/7)
m=1e9
for tau in (0.0,1.0):
    for psi in np.linspace(psi1,psi2,3):
        for xi in XI:
            for rho in RH:
                for r in (rL,rU):
                    T=2*np.sin(psi-xi*(1+tau))-np.sin(psi-xi*(2+tau))-np.sin(psi-xi)
                    v=(1-tau)*(1+hL-r)+r*rho/xi*T+r*Psi(au+2+tau)-rest
                    m=min(m,v); 
print('a',round(al,3),round(au,3),'margin',round(m,4))

"""Pointwise comparison e(t) >= e(t+1), t in [eta_s, eta_s+2], at a root (floats, Lean-shaped bounds).
usage: pointwise.py psiA psiB rL rU gU F dc [ncell]"""
import numpy as np, sys
pa,pb,rL,rU,gU,F,dc=[float(x) for x in sys.argv[1:8]]; nc=int(sys.argv[8]) if len(sys.argv)>8 else 0
nu_=(1.44973,1.45122); xis=(0.7696,0.7855); rhos=(0.7492,0.76437); k1=0.25
e35=np.exp(-3.5)
def M(x,psi,xi,rho,r,nu):
    Ef=lambda u: 1-rho*np.cos(psi-xi*u)        # bond with left end eta_s+u
    d1=F*(1+e35)+2*dc                           # rest of the bond at eta_s+1
    h1=r*Ef(1.0)-1-d1
    Rk=(rU*max(Ef(1.0),Ef(2.0))-1+d1)+k1*gU     # drive bound / k (crude sup)
    sag=max(Rk,0)/2*(np.sin(nu*x)+np.sin(nu*(1-x))-np.sin(nu))/np.sin(nu)
    dx=F*(np.exp(-3.5*x)+np.exp(-3.5*(1+x)))+2*dc
    return 1+h1*np.sin(nu*x)/np.sin(nu)-sag-r*Ef(1+x)-dx
def M2(x,psi,xi,rho,r):
    Ef=lambda u: 1-rho*np.cos(psi-xi*u)
    dx=F*(np.exp(-3.5*x)+2*np.exp(-3.5*(1+x))+np.exp(-3.5*(2+x)))+4*dc
    return r*(Ef(1+x)-Ef(2+x))-dx
w1=w2=1e9
for psi in np.linspace(pa,pb,9):
    for xi in xis:
        for rho in rhos:
            for r in (rL,rU):
                for nu in nu_:
                    for x in np.linspace(0,1,101):
                        m=M(x,psi,xi,rho,r,nu)
                        if m<w1: w1=m; a1=(psi,xi,rho,r,x)
                        m=M2(x,psi,xi,rho,r)
                        if m<w2: w2=m; a2=(psi,xi,rho,r,x)
print('window vs next: min margin %.4f at'%w1,a1); print('wave vs next: min margin %.4f at'%w2,a2)

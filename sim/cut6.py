# Mirror of the planned Lean check of the free-body cut (window coordinates, wave part exact,
# part ahead of the tip from z-cells).  usage: cut6.py psi1 psi2 rL rU hL [ntau] [hz] [F]
import numpy as np, sys, itertools
psi1,psi2,rL,rU,hL=[float(x) for x in sys.argv[1:6]]
ntau=int(sys.argv[6]) if len(sys.argv)>6 else 10
hz=float(sys.argv[7]) if len(sys.argv)>7 else 0.02
Frest=float(sys.argv[8]) if len(sys.argv)>8 else 0.006
TIGHT=len(sys.argv)>9
lam=0.0233; kpk=0.1
# parameter boxes of the piece (Lean enclosures)
if TIGHT:
    XI=(0.7745,0.7805); BE=(0.9095,0.9125); RH=(0.7540,0.7600); H0=(0.4470,0.4530)
else:
    XI=(0.7696,0.7855); BE=(0.9044,0.9181); RH=(0.7492,0.7644); H0=(0.4400,0.4603)
P=(2.01,2.066); HR=0.0054
def samples():
    for xi in np.linspace(*XI,3):
        for be in np.linspace(*BE,2):
            for th in (-lam,0,lam):
                chi=np.arctan(xi/be)+th
                for rho in RH:
                    yield xi,be,chi,rho
def hw(x,xi,chi,rho,h0):   # wave form of H/p, anchored at the tip
    return h0-x-rho/(2*np.sin(xi/2))*(np.sin(chi-xi*x)-np.sin(chi))
def integ(f,a,b,n=200):
    if b<=a: return 0.0
    x=np.linspace(a,b,n+1); y=f(x); return (b-a)*(y.sum()-0.5*(y[0]+y[-1]))/n
# ahead-of-tip table: F(z) = [ int_{z+}^{z+1} DL - 2 int_0^{z+} DU ]/p - kpk int_0^{z+} HU/p , lower bound over the box, on z cells
zs=np.arange(-1.0,0.7+1e-9,hz)
def Fval(z,xi,be,chi,rho,h0,p,e):
    err=np.exp(e)*(0.1003+0.02385*be)
    HU=lambda x: np.exp(e)*be*np.exp(-be*x)+err
    HL=lambda x: np.exp(e)*be*np.exp(-be*x)-err
    w=lambda x: p*hw(x,xi,chi,rho,h0)
    zp=max(z,0.0)
    return (integ(lambda x:HL(x)-w(x)-2*HR*p*0,zp,z+1)-2*integ(lambda x:HU(x)-w(x),0,zp))/p-kpk*integ(HU,0,zp)/p
def Ftab():
    tab=np.full(len(zs),1e9)
    for xi,be,chi,rho in samples():
        for h0 in H0:
            for p in P:
                for e in (-lam,lam):
                    v=np.array([Fval(z,xi,be,chi,rho,h0,p,e) for z in zs])
                    tab=np.minimum(tab,v)
    return tab
tab=Ftab()
cell=np.minimum(tab[:-1],tab[1:])-0.3*hz   # crude allowance for variation inside a cell
def Fmin(zlo,zhi):
    i0=max(0,int(np.floor((zlo-zs[0])/hz+1e-9))); i1=min(len(cell)-1,int(np.floor((zhi-zs[0])/hz-1e-9)))
    return cell[i0:i1+1].min()
taus=np.linspace(0,1,ntau+1)
# a range
al=min((chi-psi)/xi-0.5 for xi,be,chi,rho in samples() for psi in (psi1,psi2))
au=max((chi-psi)/xi-0.5 for xi,be,chi,rho in samples() for psi in (psi1,psi2))
def gw(tau,psi,xi,rho,r,wL):
    T=2*np.sin(psi-xi*(1+tau))-np.sin(psi-xi*(2+tau))-np.sin(psi-xi)
    return (1-tau)*(wL-r)+r*rho/xi*T
rest=Frest*(7/8+kpk*2/7)+2*4*HR*rU   # rest of U and wave remainder
worst=1e9; rows=[]
for j in range(ntau):
    phi=Fmin(al+2+taus[j],au+2+taus[j+1])
    m=1e9
    for tau in (taus[j],taus[j+1]):
        for psi in np.linspace(psi1,psi2,3):
            for xi in XI:
                for rho in RH:
                    for r in (rL,rU):
                        v=gw(tau,psi,xi,rho,r,1+hL)+r*phi-rest
                        m=min(m,v)
    rows.append((round(taus[j],2),round(phi,4),round(m,4))); worst=min(worst,m)
print('a range',round(al,3),round(au,3),'min margin',round(worst,4))
if '-v' in sys.argv: print(rows)

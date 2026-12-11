import numpy as np, sys
xi,rho,chi0,beta,H0=0.7775,0.757,0.7065,0.911,0.45
p=2.025; q=(xi/2)/np.sin(xi/2); lam=0.0233; err=0.1003+0.02385*beta
import os
FLUX=int(os.environ.get("FLUX","1")); EA=float(os.environ.get("EA","0"))
hL=float(sys.argv[1]) if len(sys.argv)>1 else -0.3
dchi=float(sys.argv[2]) if len(sys.argv)>2 else 0.0233
rest=float(sys.argv[3]) if len(sys.argv)>3 else 0.04
def mk(chi):
    def g(u): return u-rho*np.cos(chi+xi*u/2)*np.sin(xi*u/2)/np.sin(xi/2)
    t0=1-rho*np.cos(chi)*q
    def Hb(x): return H0+g(-x)
    def Htrue(x): return np.where(x<=0,Hb(np.minimum(x,0)),H0*np.exp(-beta*np.maximum(x,0)))
    def lo(x): return np.where((x<=0.62)&(EA>0),(H0*p*np.exp(-beta*x)-EA)/p,np.maximum(0*x,(np.exp(-lam)*beta*np.exp(-beta*x)-np.exp(lam)*err)/p))   # H >= ... (also H>=-small)
    def up(x): return np.where((x<=0.62)&(EA>0),np.minimum(H0,(H0*p*np.exp(-beta*x)+EA)/p),np.minimum(H0,(np.exp(lam)*beta*np.exp(-beta*x)+np.exp(lam)*err)/p))
    return g,t0,Hb,Htrue,lo,up
def integ(f,a,b,n=400):
    if b<=a: return 0.0
    x=np.linspace(a,b,n+1); y=f(x); return (b-a)*(y.sum()-0.5*(y[0]+y[-1]))/n
def run(psi,chi,r,verbose=False):
    g,t0,Hb,Htrue,lo,up=mk(chi)
    a=(chi-psi)/xi-0.5
    I0lo=integ(Hb,-1,0)+0.95*(-t0-0.041/p)-0.1/p
    I0up=integ(Hb,-1,0)+0.95*(-t0+0.041/p)-0.1/p
    def lowahead(z1,z2):
        c1=integ(lo,z1,z2)
        if z2<=1: c2=I0lo-integ(up,0,z1)-integ(up,z2,1)
        else: c2=I0lo-integ(up,0,z1)+integ(lo,1,z2)
        return max(c1,c2) if FLUX else c1
    def upahead(z1,z2):
        c1=integ(up,z1,z2)
        if z2<=1: c2=I0up-integ(lo,0,z1)-integ(lo,z2,1)
        else: c2=c1
        return min(c1,c2) if FLUX else c1
    def lowint(a_,b_):
        if b_<=0: return integ(Hb,a_,b_)
        if a_>=0: return lowahead(a_,b_)
        return integ(Hb,a_,0)+lowahead(0,b_)
    def upint(a_,b_):
        if b_<=a_: return 0.0
        if b_<=0: return integ(Hb,a_,b_)
        if a_>=0: return upahead(a_,b_)
        return integ(Hb,a_,0)+upahead(0,b_)
    res=[];res0=[]
    for s in np.linspace(a+1,a+2,9):
        m0=r*(integ(Htrue,s+1,s+2)-integ(Htrue,s,a+2)-2*integ(Htrue,a+2,s+1)+integ(Htrue,a+1,s)-0.1*integ(Htrue,0,s+1))+(a+2-s)
        # Q(a+1) - 2Q(s) + Q(s+1) = int_{a+1}^{s} - int_s^{a+2} - 2 int_{a+2}^{s+1} + int_{s+1}^{s+2}
        m=r*(lowint(s+1,s+2)-upint(s,a+2)-2*upint(a+2,s+1)+lowint(a+1,s)-0.1*upint(0,s+1))+(a+2-s)*(1+hL)-rest
        res.append(m);res0.append(m0)
    return a,min(res0),min(res),res
for psi in [2.38,2.45,2.55,2.65,2.78,2.90]:
    out=[]
    for r in [0.52,0.6,0.68]:
        ms=[run(psi,chi0+dc,r) for dc in (-dchi,0,dchi)]
        out.append((r,round(min(m[1] for m in ms),3),round(min(m[2] for m in ms),3)))
    print(psi,'a',[round(run(psi,chi0+dc,0.6)[0],3) for dc in (-dchi,0,dchi)],out)

import numpy as np, sys
xi,rho,chi,beta,H0=0.7775,0.757,0.7065,0.911,0.45
p=2.025; q=(xi/2)/np.sin(xi/2)
def g(u): return u-rho*np.cos(chi+xi*u/2)*np.sin(xi*u/2)/np.sin(xi/2)
gam=1-rho*np.cos(chi+xi/2); t0=1-rho*np.cos(chi)*q; t1=1-rho*np.cos(chi+xi)*q
def Htrue(x): return np.where(x<=0,H0+g(-np.minimum(x,0)),H0*np.exp(-beta*np.maximum(x,0)))
def Hup(x):
    u=-np.minimum(x,0); return np.where(x<=0,H0+np.where(u<=1,gam*u,g(u)),H0)
def Hlo(x):
    u=-np.minimum(x,0)
    lo=np.maximum(-H0,(np.exp(-0.079)*beta*np.exp(-beta*np.maximum(x,0))-np.exp(0.079)*(0.3108+0.0853*beta))/p)
    return np.where(x<=0,H0+np.maximum(t0*u,gam+t1*(u-1)),lo)
def integ(f,a,b,n=400):
    if b<=a: return 0.0
    x=np.linspace(a,b,n+1); y=f(x); return (b-a)*(y.sum()-0.5*(y[0]+y[-1]))/n
hL=float(sys.argv[1]) if len(sys.argv)>1 else -0.3
for psi in [2.38,2.45,2.55,2.62]:
    a=(chi-psi)/xi-0.5
    for r in [0.52,0.6,0.68]:
        res=[]
        for s in np.linspace(max(a+1,-1),a+2,6):
            out=[]
            for (U,L,h,dl) in [(Htrue,Htrue,0.0,0),(Hup,Hlo,hL,0.01)]:
                m=r*(integ(L,s+1,s+2)-integ(U,s,a+2)-2*integ(U,a+2,s+1)+integ(L,a+1,s)-0.1*integ(U,0,s+1))+(a+2-s)*(1+h)-4*dl
                out.append(round(float(m),3))
            res.append(out)
        print(psi,round(a,3),r,res)

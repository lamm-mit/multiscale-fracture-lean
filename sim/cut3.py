import numpy as np, sys
xi,rho,chi,beta,H0=0.7775,0.757,0.7065,0.911,0.45
p=2.025; q=(xi/2)/np.sin(xi/2)
def g(u): return u-rho*np.cos(chi+xi*u/2)*np.sin(xi*u/2)/np.sin(xi/2)
gam=1-rho*np.cos(chi+xi/2); t0=1-rho*np.cos(chi)*q; t1=1-rho*np.cos(chi+xi)*q
def Htrue(x): return np.where(x<=0,H0+g(-np.minimum(x,0)),H0*np.exp(-beta*np.maximum(x,0)))
def Hup(x):
    u=-np.minimum(x,0); return np.where(x<=0,H0+np.where(u<=1,gam*u,g(u)),H0)
def Hlopt(x):
    return np.maximum(-H0,(np.exp(-0.079)*beta*np.exp(-beta*np.maximum(x,0))-np.exp(0.079)*(0.3108+0.0853*beta))/p)
def Hlo(x):
    u=-np.minimum(x,0)
    return np.where(x<=0,H0+np.maximum(t0*u,gam+t1*(u-1)),Hlopt(x))
def integ(f,a,b,n=400):
    if b<=a: return 0.0
    x=np.linspace(a,b,n+1); y=f(x); return (b-a)*(y.sum()-0.5*(y[0]+y[-1]))/n
I0true=integ(Htrue,0,1); I0lo=integ(Hlo,-1,0)+ (0.95)*(-t0-0.041/p) - 0.1/p  # flux identity at the tip, slope error 0.041
def lowahead(z1,z2):   # lower bound of int_{z1}^{z2} H, 0<=z1<=z2
    c1=integ(Hlopt,z1,z2)
    if z2<=1: c2=I0lo-(z1+1-z2)*H0
    else: c2=I0lo-z1*H0+integ(Hlopt,1,z2)
    return max(c1,c2)
def lowint(L,a,b):
    if b<=0: return integ(L,a,b)
    if a>=0: return lowahead(a,b)
    return integ(L,a,0)+lowahead(0,b)
hL=float(sys.argv[1]) if len(sys.argv)>1 else -0.3
print('I0 true',I0true,'I0lo',I0lo)
for psi in [2.30,2.38,2.45,2.55,2.65,2.78]:
    a=(chi-psi)/xi-0.5
    for r in [0.52,0.6,0.68]:
        res=[]
        for s in np.linspace(a+1,a+2,7):
            m0=r*(integ(Htrue,s+1,s+2)-integ(Htrue,s,a+2)-2*integ(Htrue,a+2,s+1)+integ(Htrue,a+1,s)-0.1*integ(Htrue,0,s+1))+(a+2-s)
            m=r*(lowint(Hlo,s+1,s+2)-integ(Hup,s,a+2)-2*integ(Hup,a+2,s+1)+lowint(Hlo,a+1,s)-0.1*integ(Hup,0,s+1))+(a+2-s)*(1+hL)-0.04
            res.append((round(float(m0),3),round(float(m),3)))
        print(psi,round(a,3),r,res)

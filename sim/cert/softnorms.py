import numpy as np, sys
def F(s,k=1.0):
    s=np.asarray(s,dtype=float); out=np.empty_like(s)
    p=s>=0; out[p]=2*k*(1-np.cos(np.sqrt(s[p]))); out[~p]=2*k*(1-np.cosh(np.sqrt(-s[~p]))); return out
def bis(f,lo,hi):
    for _ in range(200):
        mid=(lo+hi)/2
        if f(lo)*f(mid)<=0: hi=mid
        else: lo=mid
    return (lo+hi)/2
def dd2(Fx,x,y,z):  # F[x,y,z]
    fxy=(Fx(x)-Fx(np.array([y])))/(x-y); fyz=(Fx(np.array([y]))-Fx(np.array([z])))/(y-z)
    return (fxy-fyz)/(x-z)
def run(b,kap):
    k=1.0;kp=kap
    I=lambda s: b*s-F(np.array([s]))[0]
    # a: smallest positive root of I(s)=0 ; scan
    ss=np.linspace(1e-6,4*np.pi**2,200001); v=b*ss-F(ss)
    i=np.where(v[:-1]*v[1:]<0)[0][0]; a=bis(I,ss[i],ss[i+1])
    v2=v-kp; i=np.where(v2[:-1]*v2[1:]<0)[0][0]; c=bis(lambda s:I(s)-kp,ss[i],ss[i+1])
    be2=bis(lambda q:I(-q)-kp,1e-12,50.0)
    t=np.linspace(1e-4,400,2000001); s=t*t
    num=dd2(F,s,c,-be2); den=dd2(F,s,0.0,a)
    E=num/den; l=np.log(E)
    dt=t[1]-t[0]; l1=np.gradient(l,dt); m=t*l; m1=np.gradient(m,dt)
    A1=2*np.sum(np.abs(l))*dt; A2=2*np.sum(l1**2)*dt; B1=2*np.sum(m**2)*dt; B2=2*np.sum(m1**2)*dt
    return a,c,be2,np.max(np.abs(l))/kap,A1/kap,A2/kap**2,B1/kap**2,B2/kap**2, (2*np.sum(l)*dt)/(2*np.pi)/kap
for kap in [1e-3,1e-2]:
  for b in [0.25,0.3,0.4,0.5,0.7,0.9,0.97,0.995]:
    r=run(b,kap)
    N=np.sqrt(r[6]/(4*np.pi)); Q=np.sqrt(r[7]/(4*np.pi))
    print("kap %.0e b %.3f a %.3f c %.3f be2/kap %.3f sup %.3f A1 %.2f A2 %.2f B1 %.2f B2 %.1f lam0 %.3f | 2sqrtNQ %.2f tot %.2f need(th=.75) %.2f"%(kap,b,r[0],r[1],r[2]/kap,r[3],r[4],r[5],r[6],r[7],r[8],2*np.sqrt(N*Q),2*np.sqrt(N*Q)+abs(r[8]), 0.75*np.sqrt(r[2])/kap))

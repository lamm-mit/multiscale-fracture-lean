import numpy as np
pi=np.pi
def run(kap,cmax,verbose=False,M2=2.366,M3=1.1438,nu1=7.7,nu0=39.0,np1=7.69,np2=171.0,half=False):
    t1=4.5
    eps0=kap*M2/2
    tn=np.linspace(0,t1,40001)
    l_n=eps0/(1-eps0)*np.ones_like(tn)
    lt_n=2*tn*kap*M3/6/(1-eps0)
    tt=np.concatenate([np.linspace(t1,80,400001),np.geomspace(80,1e6,40001)[1:]]); s=tt**2
    e=kap*(nu1*s+nu0)/((s-cmax)*s)
    l_t=e/(1-e)
    Ep=kap*((np1+np2/tt)/((s-cmax)*s)+(nu1*s+nu0)*2*s/((s-cmax)**2*s**2))
    lt_t=2*tt*Ep/(1-e)
    I=np.trapezoid
    I_l1=I(l_n,tn)+I(l_t,tt)
    I_l2=I(l_n**2,tn)+I(l_t**2,tt); I_lt2=I(lt_n**2,tn)+I(lt_t**2,tt)
    I_m2=I((tn*l_n)**2,tn)+I((tt*l_t)**2,tt); I_mp2=I((l_n+tn*lt_n)**2,tn)+I((l_t+tt*lt_t)**2,tt)
    n0=np.sqrt(2*I_l2/(2*pi)); q0=np.sqrt(2*I_lt2/(2*pi)); n1=np.sqrt(2*I_m2/(2*pi)); q1=np.sqrt(2*I_mp2/(2*pi))
    lam0=2*I_l1/(2*pi)
    f=np.sqrt(0.5) if half else 1.0
    Tph=2*np.sqrt(n0*q0)*f; X=lam0+2*np.sqrt(n1*q1)*f
    B=0.75; A=1/11.0; x=(-B+np.sqrt(B*B+4*A*kap))/(2*A); be=np.sqrt(x)
    ok=Tph<1 and X<=be*np.cos(Tph)
    if verbose: print(f"kap=1/{1/kap:.0f} cmax={cmax} n0={n0/kap:.3f} q0={q0/kap:.3f} n1={n1/kap:.3f} q1={q1/kap:.3f} lam0={lam0/kap:.3f} T={Tph:.4f} X/be={X/be:.4f} near/tail m2: {I((tn*l_n)**2,tn)/kap**2:.1f}/{I((tt*l_t)**2,tt)/kap**2:.1f} mp2: {I((l_n+tn*lt_n)**2,tn)/kap**2:.1f}/{I((l_t+tt*lt_t)**2,tt)/kap**2:.1f}")
    return ok
def thr(**kw):
    lo,hi=1e-8,1e-1
    for _ in range(50):
        mid=np.sqrt(lo*hi)
        if run(mid,**kw): lo=mid
        else: hi=mid
    return lo
for cmax in [16.2,14.7]:
    for half in [False,True]:
        k0=thr(cmax=cmax,half=half); run(k0,cmax,verbose=True,half=half); print("  threshold k/%.0f half=%s"%(1/k0,half))

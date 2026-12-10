import numpy as np
pi=np.pi
def scheme(b,kap,s1=20.25,verbose=False,phi1f=1.05):
    t1=np.sqrt(s1); th=t1/2
    P1=np.sin(th)/th; al=(np.sin(th)-th*np.cos(th))/(4*th**3)/2
    phi0=(P1+np.sqrt(b))*al
    phi1=phi1f/360; phi2=1.05/10080; phi3=1/302400
    M1=phi1/phi0**2; M2=2*phi1**2/phi0**3+phi2/phi0**2; M3=6*phi1**3/phi0**4+6*phi1*phi2/phi0**3+phi3/phi0**2
    eps0=kap*M2/2
    if eps0>=0.5: return None
    # root bounds
    be2max=np.sqrt(12*kap)          # beta^2 upper
    be_lo=np.sqrt(kap*8/7)           # beta lower (b>=1/4: kp<= (1-b)be^2+be^4/8...) crude
    # use better: kp = (1-b) be^2 + be^4/12*theta -> be^2 >= solution of (1-b)x + x^2/11 = kap
    A=1/11.0; B=(1-b); x=(-B+np.sqrt(B*B+4*A*kap))/(2*A); be_lo=np.sqrt(x)
    amax=min(16.0,  16.0); amin=12*(1-b)
    cmax=amax+be2max+kap*M1
    g1=2*(1-np.cos(t1))/s1
    # grids
    tn=np.linspace(1e-6,t1,20001)
    # near envelopes (worst over beta in [be_lo^2.., be2max]: the beta-term integral handled analytically)
    ell_n=eps0/(1-eps0)*np.ones_like(tn)
    # ell' near = 2t[kap M3/6 + 2 eps0 be^2/(t^2+be^2)^2]/(1-eps0); use be=be_lo (worst for L2 ~ 1/be)
    def near_int(be):
        lt=2*tn*(kap*M3/6+2*eps0*be**2/(tn**2+be**2)**2)/(1-eps0)
        I_l2=np.trapezoid(ell_n**2,tn); I_lt2=np.trapezoid(lt**2,tn)
        I_m2=np.trapezoid((tn*ell_n)**2,tn); I_mp2=np.trapezoid((ell_n+tn*lt)**2,tn); I_l1=np.trapezoid(ell_n,tn)
        return I_l2,I_lt2,I_m2,I_mp2,I_l1
    Nn=max((near_int(be) for be in [be_lo,np.sqrt(be2max)]),key=lambda v:v[1])
    # tail
    tt=np.concatenate([np.linspace(t1,60,200001),np.geomspace(60,1e5,20001)[1:]]); s=tt**2
    a_lo,a_hi=amin,amax; c_hi=cmax
    up=M1*(s)-(s-a_hi)/b+1/phi0      # crude upper for N/kap (s-c<=s)
    lo=(s-a_lo)/(b-g1)
    Nb=np.maximum(np.abs(up),lo)
    den=(s-c_hi)*s
    eT=kap*Nb/den
    if eT.max()>=0.5: return None
    ell_t=eT/(1-eT)
    # derivative: |N'|/kap <= M1 + 1/(b-g1) + (s-a_lo)*Gp/(b-g1)^2, Gp=(1+th)/(4 th^4), th=t/2
    thh=tt/2; Gp=(1+thh)/(4*thh**4)
    Np=M1+1/(b-g1)+(s-a_lo)*Gp/(b-g1)**2
    Ep=kap*(Np/den+Nb*(2*s)/den**2)
    lt_t=2*tt*Ep/(1-eT)
    T=lambda f:np.trapezoid(f,tt)
    I_l2=Nn[0]+T(ell_t**2); I_lt2=Nn[1]+T(lt_t**2); I_m2=Nn[2]+T((tt*ell_t)**2); I_mp2=Nn[3]+T((ell_t+tt*lt_t)**2); I_l1=Nn[4]+T(ell_t)
    # both sides of real axis: factor 2
    n0=np.sqrt(2*I_l2/(2*pi)); q0=np.sqrt(2*I_lt2/(2*pi)); n1=np.sqrt(2*I_m2/(2*pi)); q1=np.sqrt(2*I_mp2/(2*pi))
    lam0=2*I_l1/(2*pi)
    Tph=2*np.sqrt(n0*q0); X=lam0+2*np.sqrt(n1*q1)
    ok = Tph<1 and X<=be_lo*np.cos(Tph)
    if verbose: print(f"b={b} kap={kap:.2e} phi0={phi0:.4f} M1={M1:.2f} M2={M2:.3f} M3={M3:.4f} eps0/k={eps0/kap:.3f} | n0={n0/kap:.3f} q0={q0/kap:.3f} n1={n1/kap:.2f} q1={q1/kap:.2f} lam0={lam0/kap:.3f} | T={Tph:.4f} X={X:.5f} be_lo={be_lo:.4f} ok={ok}")
    return ok
if __name__=="__main__":
    for b in [0.25,0.3,0.5,0.75,0.9,0.99,0.999]:
        lo,hi=1e-9,1e-1
        for _ in range(40):
            mid=np.sqrt(lo*hi)
            if scheme(b,mid): lo=mid
            else: hi=mid
        scheme(b,lo,verbose=True)
        print("   threshold k/%.0f"%(1/lo))

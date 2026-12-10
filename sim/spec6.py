"""Float specification of the final bound system from the CLOSED FORM of the harmonic crack behind the tip
(ehat(s) = phat - Abar cos(chi - xi1 (s + 1/2)), fitted to the solver), test functions of length L = 10 (halves the
amplification compared with L = 3), wake constant from the energy ellipse, crude Lean wake bound, signed edge value.
usage: spec975.py w Cline lam a1 a2 ...   (e.g. 0.975 0.05 3.5 -4.6 -4.4 -2.0)"""
import numpy as np, sys, os
sys.path.insert(0,'/root/work/num')
import fp
fp.K1=0.25; kp=0.1; k1=0.25; d=1.0; k=1.0; kap=k-k1
w=float(sys.argv[1]); Cline=float(sys.argv[2]); lam=float(sys.argv[3]); b=w*w; om=np.sqrt(k/b); L=10.0
s0=fp.solve(-28.0,w=w,nsub=80); eta=s0['eta']; Hh=s0['U']
Hf=lambda x: np.interp(x,eta,Hh); H0=Hf(0.0)
eH_solver=lambda t: -(Hf(t+1)-Hf(t))/H0
import scipy.optimize as so
xi1=so.brentq(lambda z: 2*k*(1-np.cos(z))-b*z*z, 0.3, 3.0)
p=kp/(k-b)
# fit H(eta) = c0 + c1 eta + S sin(xi1 eta) + C cos(xi1 eta) on [-9,-1.5]  (solver normalization)
te=np.linspace(-9,-1.5,1501); M=np.stack([np.ones_like(te),te,np.sin(xi1*te),np.cos(xi1*te)],1)
co=np.linalg.lstsq(M,Hf(te),rcond=None)[0]
model=lambda t: co[0]+co[1]*t+co[2]*np.sin(xi1*t)+co[3]*np.cos(xi1*t)
phat=-co[1]/H0
# ehat(t) = phat - Abar cos(chi - xi1 (t+1/2))
Sd=-co[2]/H0; Cd=-co[3]/H0   # -(wave(t+1)-wave(t))/H0 = Sd (sin(x(t+1))-sin(x t)) + Cd (cos(x(t+1)) - cos(x t))
#  = 2 sin(x/2) [Sd cos(x(t+.5)) - Cd sin(x(t+.5))] = -Abar cos(chi - x(t+.5)), Abar cos chi = -2 sin(x/2) Sd, Abar sin chi = 2 sin(x/2) Cd
Abar=2*np.sin(xi1/2)*np.hypot(Sd,Cd); chi=np.arctan2(Cd,-Sd); Aw=Abar
eH=lambda t: phat-Abar*np.cos(chi-xi1*(t+0.5))
tt=np.linspace(-8,-1,701)
print('w %.4f b %.5f om %.5f xi1 %.6f p %.5f H0 %.5f A %.5f chi %.5f | phat %.5f Abar %.5f | fit resid %.1e, max|eH-eH_solver| on [-8,-1] %.1e, at -1..0: %.1e'%(w,b,om,xi1,p,H0,Aw,chi,phat,Abar,abs(M@co-Hf(te)).max(),abs(eH(tt)-eH_solver(tt)).max(),abs(eH(np.linspace(-1,-0.999,2))-eH_solver(np.linspace(-1,-0.999,2))).max()))
mu=np.trapezoid(Hh[eta>=0],eta[eta>=0])/H0
N=401; x=np.linspace(0,1,N)
def vsol(p):
    v=np.array([np.trapezoid(np.sin(om*(xx-x[:i+1]))/om*p(x[:i+1]),x[:i+1]) if i>0 else 0.0 for i,xx in enumerate(x)])
    v1=np.array([np.trapezoid(np.cos(om*(xx-x[:i+1]))*p(x[:i+1]),x[:i+1]) if i>0 else 0.0 for i,xx in enumerate(x)])
    return v,v1
p0=lambda y:(1-y/L)**2; p1=lambda y:y*(1-y/L)**2
v0,v0d=vsol(p0); v1,v1d=vsol(p1)
be0=k*v0[-1]-b; be1=k*v1[-1]
K=be1*v0-be0*v1; Kd=be1*v0d-be0*v1d; mass=np.trapezoid(K,x)
Psi=lambda y: be1*p0(y)-be0*p1(y); dPsi0=be1*(-2/L)-be0*1.0
yy=np.linspace(0,L+1,int(400*(L+1))+1)
def Wabs(p,pdd,a):
    P=lambda z: p(z)
    W=np.zeros_like(yy)
    m=(yy<=L); W[m]+=-(k-b)*pdd(yy[m])
    m=(yy<=1); W[m]+=k*P(yy[m]-1)
    m=(yy>=L-1)&(yy<=L); W[m]+=k*P(yy[m]+1)
    m=(yy>L); W[m]+=-k*P(yy[m]-1)
    m=(yy<=L)&(a+1+yy>0); W[m]+=kp*P(yy[m])
    return np.trapezoid(abs(W)*np.exp(-lam*yy),yy)
el=np.exp(-lam*x)
def run(a):
    q=fp.solve(a,w=w,nsub=80); U=lambda t: np.interp(t,q['eta'],q['U'])
    rt=-U(0); gt=U(a+x)-U(a-1+x)-d; ht=U(a+1+x)-U(a+x)-d
    eb=eH(a-1+x); ew=eH(a+x)
    meanE=np.trapezoid(K*eb,x)/mass
    R0c=Wabs(p0,lambda z:2/L**2+0*z,a); RPc=Wabs(Psi,lambda z:be1*2/L**2-be0*(-4/L+6*z/L**2),a)
    # r relation: r*meanE*mass = d*mass + (k1/k) int K g - int K D + [b A (b Psi'(0) - k K'(1)) + b R_Psi]/k^2
    ampr=(np.trapezoid(K*el,x)+(b*abs(b*dPsi0-k*Kd[-1])+b*RPc)/k**2)/mass     # per unit F0
    sg=np.sin(om*(1-x))/om
    Ah=np.array([ew[i]+sg[i]*k*k*np.trapezoid(v0*eb,x)/(b*be0)-om*np.trapezoid(np.sin(om*(x[i:]-x[i]))*eb[i:],x[i:]) for i in range(N)])
    Ch=1+sg*k*k*np.trapezoid(v0,x)/(b*be0)-(1-np.cos(om*(1-x)))
    # g kernel (nonneg): k1[(1/(b om)) sin(om(y-x)) 1_{y>x} - sg k v0(y)/(b be0)]
    Gm=np.array([k1*(np.trapezoid(np.sin(om*(x[i:]-x[i])),x[i:])/(b*om)-sg[i]*k*np.trapezoid(v0,x)/(b*be0)) for i in range(N)])
    sm=np.array([el[i]+abs(np.cos(om*(1-x[i])))+sg[i]/(b*abs(be0))*(k*k*np.trapezoid(v0*el,x)+b*abs(k*v0d[-1]+2*b/L)+b*R0c)
                 +om*np.trapezoid(np.sin(om*(x[i:]-x[i]))*el[i:],x[i:]) for i in range(N)])
    sm[0]=abs(1-np.cos(om)-sg[0]*(k*v0d[-1]+2*b/L)/abs(be0))+sg[0]/(b*abs(be0))*(k*k*np.trapezoid(v0*el,x)+b*R0c)+om*np.trapezoid(np.sin(om*x)*el,x)
    lam_save=lam
    def WabsU(p,pdd,a):
        W=np.zeros_like(yy)
        m=(yy<=L); W[m]+=-(k-b)*pdd(yy[m])
        m=(yy<=1); W[m]+=k*p(yy[m]-1)
        m=(yy>=L-1)&(yy<=L); W[m]+=k*p(yy[m]+1)
        m=(yy>L); W[m]+=-k*p(yy[m]-1)
        m=(yy<=L)&(a+1+yy>0); W[m]+=kp*p(yy[m])
        return np.trapezoid(abs(W),yy)
    R0u=WabsU(p0,lambda z:2/L**2+0*z,a); RPu=WabsU(Psi,lambda z:be1*2/L**2-be0*(-4/L+6*z/L**2),a)
    ampr_u=(np.trapezoid(K,x)+(b*abs(b*dPsi0-k*Kd[-1])+b*RPu)/k**2)/mass
    sm0_u=abs(1-np.cos(om)-sg[0]*(k*v0d[-1]+2*b/L)/abs(be0))+sg[0]/(b*abs(be0))*(k*k*np.trapezoid(v0,x)+b*R0u)+om*np.trapezoid(np.sin(om*x),x)
    print('uniform amplification: ampr_u %.2f sm0_u %.2f (decaying: %.2f %.2f) meanE %.3f'%(ampr_u,sm0_u,ampr,sm[0],meanE))
    zeta1=so.brentq(lambda z:2*(1-np.cos(z))-b*z*z+kp,0.3,3.0); Bc=0.158
    UcF0=np.sqrt(kp/(k-b))*xi1/zeta1
    hsl=(abs(co[1])+xi1*np.hypot(co[2],co[3]))*UcF0/abs(H0); print('slope check',abs(co[1])*UcF0/abs(H0),p,'UcF0',UcF0,'zeta1',zeta1)
    if DEEP:
        Cc=kap*(1+(1+xi1**2)/(45/4))*np.exp(Bc)*0.1718/k*9/7*(1+abs(zeta1-1j)/3.5)/3.5/3.5*hsl*np.exp(Bc)*np.exp(3.5*(a+1))*float(os.environ.get('CS','1'))
    else:
        Cc=kap*(1+(1+xi1**2)/8)*np.exp(Bc)/(6*k)/0.432*4/3*(1+abs(zeta1-1j)/3)/9*hsl*np.exp(Bc)*np.exp(3*(a+1))*float(os.environ.get('CS','1'))
    rmax=np.sqrt(kap/kp)*d
    print('mu',mu,'1/UcF0',1/(np.sqrt(kp/(k-b))*xi1/so.brentq(lambda z:2*(1-np.cos(z))-b*z*z+kp,0.3,3.0)))
    rL,rU,GL,GU=-rmax,rmax,-G0,G0
    epsok=False
    dc=0.0
    HM=1.0
    for it in range(400):
        F0=Cline*kap*max(abs(GL),abs(GU))
        hL=np.minimum(rL*Ah,rU*Ah)-d*Ch+Gm*GL-sm*F0-sm0_u*dc
        hU=np.maximum(rL*Ah,rU*Ah)-d*Ch+Gm*GU+sm*F0+sm0_u*dc
        ph=max(abs(hL[0]),abs(hU[0])); phm=0.0 if hL[0]*hU[0]<=0 else min(abs(hL[0]),abs(hU[0]))
        e2lo=(kap*(d*d-min(ph,d)**2)-kp*rU*rU)/(b-k1); e2hi=(kap*(d*d-phm**2)-kp*rL*rL)/(b-k1)
        hL[0]=max(hL[0],-d); hU[0]=min(hU[0],d)
        ph=max(abs(hL[0]),abs(hU[0])); phm=0.0 if hL[0]*hU[0]<=0 else min(abs(hL[0]),abs(hU[0]))
        rr=max(abs(rL),abs(rU)); rm=0.0 if rL*rU<=0 else min(abs(rL),abs(rU))
        e2lo=(kap*(d*d-min(ph,d)**2)-kp*rr*rr)/(b-k1); e2hi=(kap*(d*d-phm**2)-kp*rm*rm)/(b-k1)
        cU=(b-k1)*(np.sqrt(max(e2hi,0.0))-d)
        slo=np.sqrt(max(e2lo,0.0))
        cL=(b-k1)*(-np.sqrt(max(e2hi,0.0))-d)
        cLgood=(b-k1)*(slo-d)
        if BVP:
            e1=eH(a+1); er=eH(a+1+x); emn,emx=er.min(),er.max()
            f1=1.03*F0+2*dc
            h1L=min(rL*e1,rU*e1)-d-f1; h1U=max(rL*e1,rU*e1)-d+f1
            RL=k*(min(rL*emn,rU*emn)-d-f1)+k1*GL; RU=k*(max(rL*emx,rU*emx)-d+f1)+k1*GU
            nu=np.sqrt(2*k/b); w1=np.sin(nu*(1-x))/np.sin(nu); w2=np.sin(nu*x)/np.sin(nu); cc=w1+w2
            if BVP==1:
                PU=k*(hU[0]*w1+h1U*w2-RL/(2*k)*(cc-1)).max(); PL=k*(hL[0]*w1+h1L*w2-RU/(2*k)*(cc-1)).min()
            elif BVP==3:
                cm=cc.max()-1
                def ext(A,B,rho,f):
                    A-=rho;B-=rho
                    return rho+f(A,B,A+cm*B,cm*A+B)
                PU=k*ext(hU[0],h1U,RL/(2*k),max); PL=k*ext(hL[0],h1L,RU/(2*k),min)
            else:
                cm=cc.max()-1; mx=max(hU[0],h1U); mn=min(hL[0],h1L)
                PU=k*(mx+cm*max(mx-RL/(2*k),0)); PL=k*(mn-cm*max(RU/(2*k)-mn,0))
        else:
            PU=k*hU.max(); PL=k*hL.min()
        if EPS==1: cL=cLgood; epsok=True      # assume eps >= 0
        elif EPS==-1: cU=(b-k1)*(0-d)          # assume eps <= 0
        elif EPS==2:
            # momentum, local form: (b-k1) eps = kap d - kp r mu +- md
            dD=lambda y: F0*np.exp(-lam*np.maximum(y-(a+1),0))+dc
            tq=np.linspace(0,1,201)
            I1=np.trapezoid((1-tq)*dD(tq),tq)
            I2=np.trapezoid([np.trapezoid(dD(np.linspace(xq-1,xq+1,81)),np.linspace(xq-1,xq+1,81)) for xq in tq],tq)
            md=kp*I1+k*I2+b*(dD(1.0)+dD(0.0))
            emL=(kap*d-kp*max(rL*mu,rU*mu)-md)/(b-k1); emU=(kap*d-kp*min(rL*mu,rU*mu)+md)/(b-k1)
            if emL>=0: cL=max((b-k1)*(emL-d),cLgood); epsok=True
            else: cL=max(cL,(b-k1)*(emL-d)); epsok=False
            cU=min(cU,(b-k1)*(emU-d))
        elif EPS==0:
            q=(PU+k1*d)/(2*(b-k1))     # if eps<0 then |eps| <= q  (needs e(a) >= 0, true since |phi| <= d)
            if q<0: cL=cLgood; epsok=True
            else: cL=(b-k1)*(max(-np.sqrt(max(e2hi,0.0)),-q)-d); epsok=False
        if e2hi<0: print('CONTRADICTION e2hi<0 at it',it); break
        GUn=max(cU/(b-k1),(cU+PU/2)/(b-k1/2)); GLn=min(cL/(b-k1),(cL+PL/2)/(b-k1/2))
        GUn=min(GUn,GU); GLn=max(GLn,GL)
        if GLn>GUn+1e-12: print('CONTRADICTION G empty at it',it,GLn,GUn); break
        rLn=(d+(k1/k)*GLn-ampr*F0-ampr_u*dc)/meanE; rUn=(d+(k1/k)*GUn+ampr*F0+ampr_u*dc)/meanE
        rLn=max(rLn,rL); rUn=min(rUn,rU)
        if rLn>rUn+1e-12 or hL[0]>hU[0]+1e-12: print('CONTRADICTION r/phi empty at it',it,rLn,rUn,hL[0],hU[0]); break
        if VERB: print(it,'r [%.3f,%.3f] G [%.3f,%.3f] phi [%.4f,%.4f] P [%.3f,%.3f] dc %.4f epsok %s'%(rLn,rUn,GLn,GUn,hL[0],hU[0],PL,PU,dc,epsok))
        if CONV:
            E2=max(k1*GU-PL,PU-k1*GL,k1*(GU-GL))/b; E1=2*E2
            dc=Cc*(max(abs(hL[0]),abs(hU[0]))*(1+np.exp(-3.5))+E1*np.exp(-3.5)/3.5+E2/3.5) if DEEP else Cc*(max(abs(hL[0]),abs(hU[0]))*(1+np.exp(-3))+E1*np.exp(-3)/3+E2/3)
        HM=max(abs(hL).max(),abs(hU).max())
        if max(abs(GLn-GL),abs(GUn-GU),abs(rLn-rL),abs(rUn-rU))<1e-10: break
        rL,rU,GL,GU=rLn,rUn,GLn,GUn
        if not np.isfinite(rL) or abs(GU)>1e12: break
    print('hsl %.2f Cc %.4f dc %.5f P [%.3f,%.3f]'%(hsl,Cc,dc,PL,PU),end=' ');print('psi(a) mod 2pi %.4f'%((chi-xi1*(a+0.5))%(2*np.pi)),end=' ')
    print('a %.2f it %d F0 %.4f ampr %.1f sm(0) %.2f | r %.4f in [%.4f, %.4f] | g [%.3f, %.3f] in [%.3f, %.3f] | h [%.3f,%.3f] in [%.3f,%.3f] | phi %.4f in [%.4f, %.4f] | Ah(0) %.3f Ch(0) %.3f Gm(0) %.3f'%(a,it,F0,ampr,sm[0],rt,rL,rU,gt.min(),gt.max(),GL,GU,ht.min(),ht.max(),hL.min(),hU.max(),ht[0],hL[0],hU[0],Ah[0],Ch[0],Gm[0]))
import os
DEEP=int(os.environ.get('DEEP','1'))
CONV=int(os.environ.get('CONV','1'))
BVP=int(os.environ.get('BVP','3'))
G0=float(os.environ.get('G0','50'))
VERB=int(os.environ.get('VERB','1'))
EPS=int(os.environ.get('EPS','0'))
for a in [float(z) for z in sys.argv[4:]]: run(a)

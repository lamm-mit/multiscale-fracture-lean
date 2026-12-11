"""spec10 = spec8 with simultaneous absolute pads (env ABS="Ah=0.0035,Ch=0.001,...").
Interval version of spec6 (EPS=2): coefficients of the bound system at fixed PHASE of the trial position,
evaluated at several speeds in [w-dw, w+dw]; each coefficient replaced by its min/max over the speeds (independent
worst cases, as interval arithmetic in Lean would do), then the pass iteration from the honest a-priori box.
usage: spec7.py w dw psi nw   (psi = chi - xi1 (a + 1/2) of the trial position, branch chosen near a0 given by env A0)"""
import numpy as np, sys, os
sys.path.insert(0,'/root/work/num')
import fp, scipy.optimize as so
fp.K1=0.25; kp=0.1; k1=0.25; d=1.0; k=1.0; kap=k-k1; L=10.0; lam=3.5; Cline=0.052
NORM=int(os.environ.get('NORM','1'))   # 1: unknown is rp = r*phat (normalized by the drift)
def coeffs(w,psi,a0):
    b=w*w; om=np.sqrt(k/b)
    s0=fp.solve(-28.0,w=w,nsub=80); eta=s0['eta']; Hh=s0['U']; Hf=lambda x: np.interp(x,eta,Hh); H0=Hf(0.0)
    xi1=so.brentq(lambda z: 2*k*(1-np.cos(z))-b*z*z,0.3,3.0)
    te=np.linspace(-9,-1.5,1501); M=np.stack([np.ones_like(te),te,np.sin(xi1*te),np.cos(xi1*te)],1)
    co=np.linalg.lstsq(M,Hf(te),rcond=None)[0]
    phat=-co[1]/H0; Sd=-co[2]/H0; Cd=-co[3]/H0
    Abar=2*np.sin(xi1/2)*np.hypot(Sd,Cd); chi=np.arctan2(Cd,-Sd)
    a=(chi-psi)/xi1-0.5
    while a>a0+np.pi/xi1: a-=2*np.pi/xi1
    while a<a0-np.pi/xi1: a+=2*np.pi/xi1
    sc=phat if NORM else 1.0
    ar=a+float(os.environ.get('ASH10',os.environ.get('ASHIFT','0')))
    eH=lambda t: (phat-Abar*np.cos(chi-xi1*(t+0.5)))/sc
    mu=np.trapezoid(Hh[eta>=0],eta[eta>=0])/H0/sc
    N=401; x=np.linspace(0,1,N)
    def vsol(p):
        v=np.array([np.trapezoid(np.sin(om*(xx-x[:i+1]))/om*p(x[:i+1]),x[:i+1]) if i>0 else 0.0 for i,xx in enumerate(x)])
        v1=np.array([np.trapezoid(np.cos(om*(xx-x[:i+1]))*p(x[:i+1]),x[:i+1]) if i>0 else 0.0 for i,xx in enumerate(x)])
        return v,v1
    p0=lambda y:(1-y/L)**2; p1=lambda y:y*(1-y/L)**2
    v0,v0d=vsol(p0); v1,v1d=vsol(p1)
    be0=k*v0[-1]-b; be1=k*v1[-1]
    K=be1*v0-be0*v1; Kd=be1*v0d-be0*v1d; mass=np.trapezoid(K,x)
    Psi=lambda y: be1*p0(y)-be0*p1(y); dPsi0=be1*(-2/L)-be0
    yy=np.linspace(0,L+1,int(400*(L+1))+1)
    def Wabs(p,pdd,wt):
        W=np.zeros_like(yy)
        m=(yy<=L); W[m]+=-(k-b)*pdd(yy[m])
        m=(yy<=1); W[m]+=k*p(yy[m]-1)
        m=(yy>=L-1)&(yy<=L); W[m]+=k*p(yy[m]+1)
        m=(yy>L); W[m]+=-k*p(yy[m]-1)
        m=(yy<=L)&(ar+1+yy>0); W[m]+=kp*p(yy[m])
        return np.trapezoid(abs(W)*wt,yy)
    el=np.exp(-lam*x); ely=np.exp(-lam*yy); one=np.ones_like(yy)
    eb=eH(a-1+x); ew0=eH(a)
    sg0=np.sin(om)/om
    pdd0=lambda z:2/L**2+0*z; pddP=lambda z:be1*2/L**2-be0*(-4/L+6*z/L**2)
    C={}
    C['meanE']=np.trapezoid(K*eb,x)/mass
    C['ampr']=(np.trapezoid(K*el,x)+(b*abs(b*dPsi0-k*Kd[-1])+b*Wabs(Psi,pddP,ely))/k**2)/mass
    C['ampru']=(np.trapezoid(K,x)+(b*abs(b*dPsi0-k*Kd[-1])+b*Wabs(Psi,pddP,one))/k**2)/mass
    C['Ah']=ew0+sg0*k*k*np.trapezoid(v0*eb,x)/(b*be0)-om*np.trapezoid(np.sin(om*x)*eb,x)
    C['Ch']=1+sg0*k*k*np.trapezoid(v0,x)/(b*be0)-(1-np.cos(om))
    C['Gm']=k1*(np.trapezoid(np.sin(om*x),x)/(b*om)-sg0*k*np.trapezoid(v0,x)/(b*be0))
    C['sm']=abs(1-np.cos(om)-sg0*(k*v0d[-1]+2*b/L)/abs(be0))+sg0/(b*abs(be0))*(k*k*np.trapezoid(v0*el,x)+b*Wabs(p0,pdd0,ely))+om*np.trapezoid(np.sin(om*x)*el,x)
    C['smu']=abs(1-np.cos(om)-sg0*(k*v0d[-1]+2*b/L)/abs(be0))+sg0/(b*abs(be0))*(k*k*np.trapezoid(v0,x)+b*Wabs(p0,pdd0,one))+om*np.trapezoid(np.sin(om*x),x)
    er=eH(a+1+x); C['e1']=eH(a+1); C['emn']=er.min(); C['emx']=er.max()
    if os.environ.get('AHEAD'):
        ss=a+1+x; lo_=er.copy(); hi_=er.copy(); m=(ss+1+(ar-a)>0)
        Hn=Hf(ss)/H0
        ca=float(os.environ.get('AHEAD'))
        if ca>=1: lo_[m]=-(1-Hn[m])/sc; hi_[m]=(1+Hn[m])/sc
        else:
            bet=so.brentq(lambda z:2*(np.cosh(z)-1)-b*z*z-kp,0.3,3.0)
            xx=np.maximum(ss[m]+1,0); up=np.minimum(1.082*(np.exp(-bet*xx)+ca),1.0); dn=np.maximum(0.924*(np.exp(-bet*xx)-ca),-1.0)
            if os.environ.get('AHEADLO'): up=np.ones_like(xx); dn=float(os.environ['AHEADLO'])*np.ones_like(xx)
            lo_[m]=-(up-Hn[m])/sc; hi_[m]=-(dn-Hn[m])/sc
        C['emn']=lo_.min(); C['emx']=hi_.max(); C['emx_true']=er.max(); C['emn_true']=er.min()
    nu=np.sqrt(2*k/b); C['cm']=(np.sin(nu*(1-x))/np.sin(nu)+np.sin(nu*x)/np.sin(nu)).max()-1
    C['mu']=mu; C['b']=b; C['a']=a
    zeta1=so.brentq(lambda z:2*(1-np.cos(z))-b*z*z+kp,0.3,3.0); Bc=0.158
    UcF0=np.sqrt(kp/(k-b))*xi1/zeta1
    hsl=(abs(co[1])+xi1*np.hypot(co[2],co[3]))*UcF0/abs(H0)*1.55
    C['Cc']=kap*(1+(1+xi1**2)/(45/4))*np.exp(Bc)*0.1718/k*9/7*(1+abs(zeta1-1j)/3.5)/3.5/3.5*hsl*np.exp(Bc)*np.exp(3.5*(a+float(os.environ.get('ASHC',ar-a))+1))
    C['rmax']=np.sqrt(kap/kp)*d*sc
    C['kpr']=kp/sc**2      # kp r^2 = kpr * rp^2
    # momentum rest functional per unit F0 (decaying) and per unit dc
    dD=lambda y: np.exp(-lam*np.maximum(y-(ar+1),0))
    tq=np.linspace(0,1,201)
    def mdf(f):
        I1=np.trapezoid((1-tq)*f(tq),tq)
        I2=np.trapezoid([np.trapezoid(f(np.linspace(xq-1,xq+1,81)),np.linspace(xq-1,xq+1,81)) for xq in tq],tq)
        return kp*I1+k*I2+b*(f(1.0)+f(0.0))
    C['mdF']=mdf(dD); C['mdC']=mdf(lambda y: 1.0+0*y)
    return C
def iterate(lo,hi,verb=0):
    I=lambda n:(lo[n],hi[n])
    def mul(p,q):
        v=[p[0]*q[0],p[0]*q[1],p[1]*q[0],p[1]*q[1]]; return min(v),max(v)
    b=I('b'); rmax=hi['rmax']
    rL,rU,GL,GU=-rmax,rmax,-50.0,50.0; dc=0.0; phL,phU=-d,d
    for it in range(400):
        F0=Cline*kap*max(abs(GL),abs(GU))
        rA=mul((rL,rU),I('Ah'))
        hL0=rA[0]-d*hi['Ch']+min(lo['Gm']*GL,hi['Gm']*GL)-hi['sm']*F0-hi['smu']*dc
        hU0=rA[1]-d*lo['Ch']+max(lo['Gm']*GU,hi['Gm']*GU)+hi['sm']*F0+hi['smu']*dc
        hL0=max(hL0,-d); hU0=min(hU0,d)
        ph=max(abs(hL0),abs(hU0)); phm=0.0 if hL0*hU0<=0 else min(abs(hL0),abs(hU0))
        rr=max(abs(rL),abs(rU)); rm=0.0 if rL*rU<=0 else min(abs(rL),abs(rU))
        bk=(b[0]-k1,b[1]-k1)
        e2lo=(kap*(d*d-ph**2)-hi['kpr']*rr*rr)/bk[1]; e2hi=(kap*(d*d-phm**2)-lo['kpr']*rm*rm)/bk[0]
        sU=np.sqrt(max(e2hi,0)); sL=np.sqrt(max(e2lo,0))
        md=hi['mdF']*F0+hi['mdC']*dc
        rm_=mul((rL,rU),I('mu'))
        emL=(kap*d-kp*rm_[1]-md)/ (bk[1] if kap*d-kp*rm_[1]-md>0 else bk[0])
        epsL=max(emL,sL) if emL>=0 else max(emL,-sU)
        epsU=sU
        cU=max(bk[0]*(epsU-d),bk[1]*(epsU-d)); cL=min(bk[0]*(epsL-d),bk[1]*(epsL-d))
        f1=1.03*F0+2*dc
        re1=mul((rL,rU),I('e1')); h1L=re1[0]-d-f1; h1U=re1[1]-d+f1
        rmn=mul((rL,rU),I('emn')); rmx=mul((rL,rU),I('emx'))
        RL=k*(min(rmn[0],rmx[0])-d-f1)+k1*GL; RU=k*(max(rmn[1],rmx[1])-d+f1)+k1*GU
        cm=hi['cm']
        def ext(A,B,rho,f,g):
            A-=rho;B-=rho
            return rho+f(A,B,A+g(cm*B,lo['cm']*B),g(cm*A,lo['cm']*A)+B)
        PU=k*ext(hU0,h1U,RL/(2*k),max,max); PL=k*ext(hL0,h1L,RU/(2*k),min,min)
        def wk(cc,P,f):
            return f([cc/bb for bb in bk]+[(cc+P/2)/(bb+k1/2) for bb in bk] if False else [cc/bk[0],cc/bk[1],(cc+P/2)/(bk[0]+k1/2),(cc+P/2)/(bk[1]+k1/2)])
        GUn=min(wk(cU,PU,max),GU); GLn=max(wk(cL,PL,min),GL)
        num=(d+(k1/k)*GLn-hi['ampr']*F0-hi['ampru']*dc, d+(k1/k)*GUn+hi['ampr']*F0+hi['ampru']*dc)
        # r*meanE in num  (meanE > 0)
        cand=[num[0]/lo['meanE'],num[0]/hi['meanE']]; rLn=max(min(cand),rL)
        cand=[num[1]/lo['meanE'],num[1]/hi['meanE']]; rUn=min(max(cand),rU)
        E2=max(k1*GUn-PL,PU-k1*GLn,k1*(GUn-GLn))/b[0]; E1=2*E2
        dc=hi['Cc']*(max(abs(hL0),abs(hU0))*(1+np.exp(-3.5))+E1*np.exp(-3.5)/3.5+E2/3.5)
        if verb: print(it,'r [%.3f,%.3f] G [%.3f,%.3f] phi [%.4f,%.4f] P [%.3f,%.3f] eps [%.3f,%.3f] dc %.4f'%(rLn,rUn,GLn,GUn,hL0,hU0,PL,PU,epsL,epsU,dc))
        if max(abs(GLn-GL),abs(GUn-GU),abs(rLn-rL),abs(rUn-rU))<1e-9: break
        rL,rU,GL,GU=rLn,rUn,GLn,GUn
    return it,hL0,hU0,(rL,rU),(GL,GU)
w=float(sys.argv[1]); dw=float(sys.argv[2]); psi=float(sys.argv[3]); nw=int(sys.argv[4]); a0=float(os.environ.get('A0','-4.4'))
Cs=[coeffs(ww,psi,a0) for ww in (np.linspace(w-dw,w+dw,nw) if nw>1 else [w])]
lo={n:min(c[n] for c in Cs) for n in Cs[0]}; hi={n:max(c[n] for c in Cs) for n in Cs[0]}
import copy
lo0=copy.deepcopy(lo); hi0=copy.deepcopy(hi)
it,hL0,hU0,r,G=iterate(lo,hi)
print('base dw %.4f: phi [%.4f,%.4f] r [%.4f,%.4f]'%(dw,hL0,hU0,r[0],r[1]))
print(' '.join('%s[%.5g,%.5g]'%(n,lo[n],hi[n]) for n in lo))
# spec10: absolute pads on all sensitive coefficients at once (Lean pipeline slop)
pads=dict(x.split('=') for x in os.environ.get('ABS','').split(',') if x)
lo=copy.deepcopy(lo0); hi=copy.deepcopy(hi0)
for n,v in pads.items():
    lo[n]-=float(v); hi[n]+=float(v)
it,hL,hU,r,G=iterate(lo,hi)
print('ABS pads %s: phi [%.4f,%.4f] r [%.4f,%.4f] its %d'%(pads,hL,hU,r[0],r[1],it))

"""Passes of the bound system in exactly the step forms of Analytic/BoundSys.lean (floats).
usage: spec11.py w dw psi nw   (env A0, ABS, AHEAD as spec10; G0 = start bound of the wake strain)
Coefficients: min/max over the piece from spec10.coeffs plus pads; k = 1 normalisation."""
import numpy as np, sys, os
src=open('/root/work/num/spec10.py').read()
exec(src[:src.index('def iterate')])
def boxes(w,dw,psi,nw,a0):
    Cs=[coeffs(ww,psi,a0) for ww in np.linspace(w-dw,w+dw,nw)]
    lo={n:min(c[n] for c in Cs) for n in Cs[0]}; hi={n:max(c[n] for c in Cs) for n in Cs[0]}
    pads=dict(x.split('=') for x in os.environ.get('ABS','Ah=0.0035,Ch=0.0015,meanE=0.003,e1=0.002').split(',') if x)
    for n,v in pads.items(): lo[n]-=float(v); hi[n]+=float(v)
    a_lo,a_hi=lo['a'],hi['a']+float(os.environ.get('ASH11',os.environ.get('ASHIFT','0'))); bL,bU=lo['b'],hi['b']
    B={}
    B['Ah']=(lo['Ah'],hi['Ah']); B['Ch']=(lo['Ch'],hi['Ch']); B['Gm']=(lo['Gm'],hi['Gm'])
    B['sm']=hi['sm']*1.05; B['smu']=hi['smu']*1.05
    B['Ev']=(lo['meanE'],hi['meanE']); B['Mv']=(1.0,1.0); B['am']=hi['ampr']*1.05; B['amu']=hi['ampru']*1.05
    Rw=0.1*(0.92*np.exp(0.158)/3.9)/2.592/2.0       # rest of the wave form per unit |rh|
    B['rx']=3*Rw*np.exp(3*(a_hi+1)); B['rv']=2*Rw*np.exp(3*(a_hi+1))
    EP=float(os.environ.get('EPAD','0.01')); B['emn']=lo['emn']-EP; B['emx']=hi['emx']+EP; B['e1']=(lo['e1'],hi['e1']); B['rq']=Rw*(np.exp(3*(a_hi+2))+np.exp(3*(a_hi+1))) if a_hi+2<=0 else Rw*1.05
    B['w1']=1+np.exp(-3.5); B['cc']=(lo['cm'],hi['cm'])
    B['mF']=np.exp(3.5*(a_hi+2)); B['mC']=2*bU+2+0.05
    B['H0p']=(0.4286,0.4715); B['tF']=np.exp(3.5*(a_hi+1))
    B['cF1']=0.75/3.5*0.1718; B['cF2']=0.75*np.exp(-3.5)/3.5*0.1718
    Cc=hi['Cc']; B['cC1']=Cc*(1+np.exp(-3.5)); B['cC2']=Cc*(2*np.exp(-3.5)/3.5+1/3.5)/bL
    B['bk']=(bL-0.25,bU-0.25); B['kb']=(1-bU,1-bL)
    return B
def run(B,G0=50.0,verb=0,npass=60):
    k=1.0;k1=0.25;kp=0.1;d=1.0;kap=0.75;kappa1=0.25
    mn=lambda *a:min(a); mx=lambda *a:max(a)
    gL,gU=-G0,G0; hL,hU=-(2*G0+5),2*G0+5; pL,pU=-d,d; uh=np.sqrt(kap/kp)*d; rL,rU=-1e9,1e9; eL=-1e9
    AhL,AhU=B['Ah']; ChL,ChU=B['Ch']; GmL,GmU=B['Gm']; EvL,EvU=B['Ev']; MvL,MvU=B['Mv']; e1L,e1U=B['e1']; ccL,ccU=B['cc']
    H0L,H0U=B['H0p']; bkL,bkU=B['bk']; kbL,kbU=B['kb']; emn,emx=B['emn'],B['emx']
    hist=[]
    for it in range(npass):
        G=mx(abs(gL),abs(gU)); Dl=mx(k1*(gU-gL),k1*gU-k*hL,k*hU-k1*gL,0.0); ph=mx(abs(pL),abs(pU))
        F=B['cF1']*G+B['cF2']*(gU-gL); dc=B['cC1']*ph+B['cC2']*Dl
        ra=(uh+B['tF']*F+dc)/H0L; ra=mn(ra,mx(abs(rL),abs(rU))); rL=mx(rL,-ra); rU=mn(rU,ra)
        rest=ra*B['rx']+B['sm']*F+B['smu']*dc
        pLn=mn(rL*AhL,rL*AhU)-d*ChU+mn(gL*GmL,gL*GmU)-rest; pUn=mx(rU*AhL,rU*AhU)-d*ChL+mx(gU*GmL,gU*GmU)+rest
        pL=mx(pL,pLn); pU=mn(pU,pUn); ph=mx(abs(pL),abs(pU)); pm=0.0 if pL*pU<=0 else mn(abs(pL),abs(pU))
        uh=mn(uh,ra*H0U+B['tF']*F+dc); um=mx(0.0,rL*H0L-(B['tF']*F+dc)) if rL>=0 else 0.0
        X=kap*d-mx(rU*kbL,rU*kbU)-(B['mF']*F+dc)*B['mC']; eLm=X/bkU if X>=0 else X/bkL
        eU=np.sqrt(mx(0.0,kap*(d*d-pm*pm)-kp*um*um)/bkL)
        eL=mx(eL,eLm)
        if eL>=0: eL=mx(eL,np.sqrt(mx(0.0,kap*(d*d-ph*ph)-kp*uh*uh)/bkU))
        f1=B['w1']*F+2*dc
        qL=mn(emn*rL,emn*rU,emx*rL,emx*rU)-ra*B['rq']; rho=((qL-d-f1)+k1*gL)/2
        a_=mx(rU*e1L,rU*e1U); e1b=a_+ra*B['rq']-d+f1
        M=mx(pU,e1b,rho+mx((pU-rho)+(e1b-rho)*ccL,(pU-rho)+(e1b-rho)*ccU,(pU-rho)*ccL+(e1b-rho),(pU-rho)*ccU+(e1b-rho)))
        qU=mx(emn*rL,emn*rU,emx*rL,emx*rU)+ra*B['rq']; rho2=((qU-d+f1)+k1*gU)/2
        a2=mn(rL*e1L,rL*e1U); e1c=a2-ra*B['rq']-d-f1
        m=mn(pL,e1c,rho2+mn((pL-rho2)+(e1c-rho2)*ccL,(pL-rho2)+(e1c-rho2)*ccU,(pL-rho2)*ccL+(e1c-rho2),(pL-rho2)*ccU+(e1c-rho2)))
        hU=mn(hU,M); hL=mx(hL,m)
        gUn=mx(eU,*[(eU*bk-kap*d/2+k*(hU+d)/2)/(bk+k1/2) for bk in (bkL,bkU)])-d
        gLn=mn(eL,*[(eL*bk-kap*d/2+k*(hL+d)/2)/(bk+k1/2) for bk in (bkL,bkU)])-d
        gU=mn(gU,gUn); gL=mx(gL,gLn)
        q=mx((d+kappa1*gU)*MvL,(d+kappa1*gU)*MvU); T=q+(ra*B['rv']+B['am']*F+B['amu']*dc); rUn=mx(T/EvL,T/EvU)
        q=mn((d+kappa1*gL)*MvL,(d+kappa1*gL)*MvU); T=q-(ra*B['rv']+B['am']*F+B['amu']*dc); rLn=mn(T/EvL,T/EvU)
        rU=mn(rU,rUn); rL=mx(rL,rLn)
        st=(rL,rU,gL,gU,hL,hU,pL,pU,eL,eU,F,dc)
        if verb: print(it,'r [%.3f,%.3f] g [%.3f,%.3f] h [%.3f,%.3f] phi [%.4f,%.4f] eps [%.3f,%.3f] F %.4f dc %.4f'%st)
        if hist and max(abs(x-y) for x,y in zip(st,hist[-1]))<1e-7: break
        hist.append(st)
    return it,st
if __name__=='__main__':
    w=float(sys.argv[1]); dw=float(sys.argv[2]); psi=float(sys.argv[3]); nw=int(sys.argv[4]); a0=float(os.environ.get('A0','-4.4'))
    B=boxes(w,dw,psi,nw,a0)
    it,st=run(B,float(os.environ.get('G0','50')),int(os.environ.get('VERB','0')))
    print('passes %d: r [%.4f,%.4f] g [%.4f,%.4f] h [%.4f,%.4f] phi [%.4f,%.4f] eps [%.4f,%.4f]'%((it,)+st[:10]))

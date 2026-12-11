"""Root step (floats): bound system of spec11 with phi = 0 imposed, for phases psi across the bracket.
usage: rootsys.py w dw nw psi1 psi2 n"""
import numpy as np, sys, os
src=open('/root/work/num/spec11.py').read()
src=src[:src.index("if __name__")].replace("pL,pU=-d,d;","pL,pU=PHI0;")
src=src.replace("exec(src[:src.index('def iterate')])","exec(src[:src.index('def iterate')].replace(\"C['mu']=mu;\",\"C['xi1']=xi1; C['rho']=Abar/phat; C['chi']=chi; C['mu']=mu;\"))")
exec(src)
w,dw,nw=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); p1,p2,n=float(sys.argv[4]),float(sys.argv[5]),int(sys.argv[6])
C0=coeffs(w,3.0,-3.5); xi,rho,chi=C0['xi1'],C0['rho'],C0['chi']; print('xi',xi,'rho',rho,'chi',chi,'threshold phase (eta_s=-3)',chi+2.5*xi)
for psi in np.linspace(p1,p2,n):
    a0=(chi-psi)/xi-0.5
    B=boxes(w,dw,psi,nw,a0)
    res={}
    for name,PHI0 in (('free',(-1.0,1.0)),('root',(0.0,0.0))):
        it,st=run(B,50.0,0)
        res[name]=st
    rL,rU,gL,gU,hL,hU,pL,pU,eL,eU,F,dc=res['root']
    f=res['free']
    # contradiction test: recompute crossing bounds at the fixpoint
    ra=max(abs(rL),abs(rU)); rest=ra*B['rx']+B['sm']*F+B['smu']*dc
    AhL,AhU=B['Ah']; ChL,ChU=B['Ch']; GmL,GmU=B['Gm']
    lo=min(rL*AhL,rL*AhU)-ChU+min(gL*GmL,gL*GmU)-rest; hi=max(rU*AhL,rU*AhU)-ChL+max(gU*GmL,gU*GmU)+rest
    excl = lo>0 or hi<0 or rL>rU or gL>gU or hL>hU
    # hpw test
    eh=lambda x: 1-rho*np.cos(psi-xi*x)
    xs=np.linspace(0,1,201); worst=1e9
    for tau in np.linspace(0,1,21):
        I1=np.trapezoid(eh(1+tau*xs),xs)*tau; I2=np.trapezoid(eh(1+tau+xs),xs)
        corr=min(0.0,rL*eh(1.0)-1)-hL
        for r in (rL,rU):
            m=(1-tau)*(1+min(0.0,r*eh(1.0)-1)-corr)+r*(I1-I2)
            worst=min(worst,m)
    print('psi %.3f a %.2f free phi [%.4f,%.4f] | root: cross [%.4f,%.4f] %s r [%.4f,%.4f] g [%.4f,%.4f] h [%.4f,%.4f] F %.4f dc %.4f corr %.4f hpw %.4f'%(psi,a0,f[6],f[7],lo,hi,'EXCL' if excl else 'open',rL,rU,gL,gU,hL,hU,F,dc,corr,worst))

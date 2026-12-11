"""Root step (floats), phase sub-intervals: bound system of spec11 with phi = 0, coefficient boxes = union over
the phase interval [psi-del, psi+del].  usage: rootsys2.py w dw nw psi1 psi2 n del"""
import numpy as np, sys, os
src=open('/root/work/num/spec11.py').read()
src=src[:src.index("if __name__")].replace("pL,pU=-d,d;","pL,pU=PHI0;")
src=src.replace("exec(src[:src.index('def iterate')])","exec(src[:src.index('def iterate')].replace(\"C['mu']=mu;\",\"C['xi1']=xi1; C['rho']=Abar/phat; C['chi']=chi; C['mu']=mu;\"))")
exec(src)
w,dw,nw=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); p1,p2,n=float(sys.argv[4]),float(sys.argv[5]),int(sys.argv[6]); dl=float(sys.argv[7])
C0=coeffs(w,3.0,-3.5); xi,rho,chi=C0['xi1'],C0['rho'],C0['chi']
def union(Bs):
    B={}
    for kx,v in Bs[0].items():
        if isinstance(v,(tuple,list)): B[kx]=(min(b[kx][0] for b in Bs),max(b[kx][1] for b in Bs))
        elif kx in ('emn',): B[kx]=min(b[kx] for b in Bs)
        else: B[kx]=max(b[kx] for b in Bs)
    return B
for psi in np.linspace(p1,p2,n):
    Bs=[boxes(w,dw,ps,nw,(chi-ps)/xi-0.5) for ps in np.linspace(psi-dl,psi+dl,5)]
    B=union(Bs)
    PHI0=(0.0,0.0)
    it,st=run(B,50.0,0)
    rL,rU,gL,gU,hL,hU,pL,pU,eL,eU,F,dc=st
    ra=max(abs(rL),abs(rU)); rest=ra*B['rx']+B['sm']*F+B['smu']*dc
    AhL,AhU=B['Ah']; ChL,ChU=B['Ch']; GmL,GmU=B['Gm']
    lo=min(rL*AhL,rL*AhU)-ChU+min(gL*GmL,gL*GmU)-rest; hi=max(rU*AhL,rU*AhU)-ChL+max(gU*GmL,gU*GmU)+rest
    excl = lo>0 or hi<0 or rL>rU or gL>gU or hL>hU
    xs=np.linspace(0,1,201); worst=1e9
    for ps in np.linspace(psi-dl,psi+dl,5):
        eh=lambda x: 1-rho*np.cos(ps-xi*x)
        for tau in np.linspace(0,1,21):
            I1=np.trapezoid(eh(1+tau*xs),xs)*tau; I2=np.trapezoid(eh(1+tau+xs),xs)
            corr=min(0.0,rL*eh(1.0)-1)-hL
            for r in (rL,rU):
                m=(1-tau)*(1+min(0.0,r*eh(1.0)-1)-corr)+r*(I1-I2)
                worst=min(worst,m)
    print('psi %.3f±%.2f cross [%.4f,%.4f] %s r [%.4f,%.4f] g [%.4f,%.4f] h [%.4f,%.4f] hpw %.4f'%(psi,dl,lo,hi,'EXCL' if excl else 'open',rL,rU,gL,gU,hL,hU,worst))

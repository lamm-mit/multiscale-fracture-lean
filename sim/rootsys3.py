"""rootsys2 with Ah, Ev boxes overridden (proved interpolation boxes). usage: rootsys3.py w dw nw psi del AhL AhU EvL EvU"""
import numpy as np, sys
src=open('/root/work/num/spec11.py').read()
src=src[:src.index("if __name__")].replace("pL,pU=-d,d;","pL,pU=PHI0;")
src=src.replace("exec(src[:src.index('def iterate')])","exec(src[:src.index('def iterate')].replace(\"C['mu']=mu;\",\"C['xi1']=xi1; C['rho']=Abar/phat; C['chi']=chi; C['mu']=mu;\"))")
exec(src)
w,dw,nw=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); psi=float(sys.argv[4]); dl=float(sys.argv[5])
C0=coeffs(w,3.0,-3.5); xi,rho,chi=C0['xi1'],C0['rho'],C0['chi']
def union(Bs):
    B={}
    for kx,v in Bs[0].items():
        if isinstance(v,(tuple,list)): B[kx]=(min(b[kx][0] for b in Bs),max(b[kx][1] for b in Bs))
        elif kx in ('emn',): B[kx]=min(b[kx] for b in Bs)
        else: B[kx]=max(b[kx] for b in Bs)
    return B
B=union([boxes(w,dw,ps,nw,(chi-ps)/xi-0.5) for ps in np.linspace(psi-dl,psi+dl,5)])
print('float boxes Ah',B['Ah'],'Ev',B['Ev'],'Mv',B['Mv'],'e1',B['e1'],'emn',B['emn'],'emx',B['emx'])
if len(sys.argv)>6:
    B['Ah']=(float(sys.argv[6]),float(sys.argv[7])); B['Ev']=(float(sys.argv[8]),float(sys.argv[9]))
PHI0=(0.0,0.0)
it,st=run(B,50.0,0)
rL,rU,gL,gU,hL,hU,pL,pU,eL,eU,F,dc=st
xs=np.linspace(0,1,201); worst=1e9
for ps in np.linspace(psi-dl,psi+dl,5):
    eh=lambda x: 1-rho*np.cos(ps-xi*x)
    for tau in np.linspace(0,1,21):
        I1=np.trapezoid(eh(1+tau*xs),xs)*tau; I2=np.trapezoid(eh(1+tau+xs),xs)
        corr=min(0.0,rL*eh(1.0)-1)-hL
        for r in (rL,rU):
            worst=min(worst,(1-tau)*(1+min(0.0,r*eh(1.0)-1)-corr)+r*(I1-I2))
print('r [%.4f,%.4f] g [%.4f,%.4f] h [%.4f,%.4f] hpw %.4f'%(rL,rU,gL,gU,hL,hU,worst))

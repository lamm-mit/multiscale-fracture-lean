"""Check of SupKData.wake_wave (explicit wave of the normalized harmonic crack) against the solver,
and the strain slope c*(H'(eta+1)-H'(eta)) on [a+1,a+2] with the crude model Up(xi1) ~ i beta/(xi1+i beta)."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
from scipy.optimize import brentq
fp.K1=0.25; kp=0.1
for w,a in [(0.95,-2.2119),(0.97,-3.0072),(0.98,-3.82)]:
    b=w*w
    s=fp.solve(-28.0,w=w,nsub=40); eta,U,V=s['eta'],s['U'],s['V']
    m=(eta>=0)&(eta<=60); I0=np.trapezoid(U[m],eta[m])
    H=U/I0; H1=-V/w/I0
    x1=brentq(lambda x:2*(1-np.cos(x))-b*x*x,0.3,3.0)
    be=brentq(lambda x:2*(np.cosh(x)-1)-b*x*x-kp,0.05,3.0)
    D=2*b*x1-2*np.sin(x1)
    Up0=1j*be/(x1+1j*be)
    mod=lambda e,Upv: -kp/(1-b)+2*kp*x1/D*np.real(Upv*np.exp(-1j*x1*e))
    mm=(eta>-12)&(eta<-0.0)
    # fit the true Up(xi1) from the far wake
    far=(eta>-12)&(eta<-4)
    A=np.c_[np.cos(x1*eta[far]),np.sin(x1*eta[far])]*2*kp*x1/D
    co=np.linalg.lstsq(A,H1[far]+kp/(1-b),rcond=None)[0]; Upt=co[0]+1j*co[1]
    print('w',w,'Up0',Up0,'Up fitted',Upt,'ratio',Upt/Up0,'|ratio-1|',abs(Upt/Up0-1))
    for e0 in [-3,-2,-1,-0.5,0]:
        print('   eta %5.1f H1 true %.4f model(Up0) %.4f model(fit) %.4f bound err %.4f'%(e0,np.interp(e0,eta,H1),mod(e0,Up0),mod(e0,Upt),kp*be*np.exp(0.158)/2.592*np.exp(3*e0)))
    cs=np.interp(0,eta,fp.solve(a,w=w,nsub=40)['U'])/np.interp(0,eta,H)
    et=np.linspace(a+1,a+2,101)
    tr=cs*(np.interp(et+1,eta,H1)-np.interp(et,eta,H1))
    md=cs*(mod(et+1,Up0)-mod(et,Up0))
    print('   c',cs,'strain slope on [a+1,a+2]: true max %.4f, model(Up0) max %.4f, max|diff| %.4f; crude wave err c*amp*0.171=%.4f'%(tr.max(),md.max(),abs(tr-md).max(),abs(cs)*2*kp*x1/D*abs(Up0)*2*np.sin(x1/2)*0.171))

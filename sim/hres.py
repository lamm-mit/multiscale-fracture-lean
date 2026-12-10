"""Harmonic steady crack behind the tip from the Wiener-Hopf residue formula; compare with the solver."""
import numpy as np, scipy.optimize as so, scipy.integrate as si, sys
kp=0.1
def setup(w):
    b=w*w
    L=lambda z: 2*(1-np.cos(z))-b*z*z
    dL=lambda z: 2*np.sin(z)-2*b*z
    xi=so.brentq(lambda x: L(x),1e-3,3.1); ze=so.brentq(lambda x: L(x)+kp,1e-3,3.1)
    al=so.brentq(lambda a: 2*(1-np.cosh(a))+b*a*a+kp,1e-3,3.0)
    def Kt(t):
        t=np.asarray(t,dtype=float)
        return (L(t)+kp)*t*t*(t*t-xi*xi)/(L(t)*(t*t-ze*ze)*(t*t+al*al))
    return b,L,dL,xi,ze,al,Kt
def logKt_grid(Kt,xi,ze,T=400.0,n=400001):
    t=np.linspace(-T,T,n); 
    with np.errstate(all='ignore'): v=np.log(Kt(t))
    bad=~np.isfinite(v); v[bad]=np.interp(t[bad],t[~bad],v[~bad]); return t,v
def Kplus(z,t,v):   # Im z > 0
    return np.exp(np.trapezoid(v/(t-z),t)/(2j*np.pi))
if __name__=='__main__':
    for w in (0.814,0.874,0.934,0.964):
        b,L,dL,xi,ze,al,Kt=setup(w); t,v=logKt_grid(Kt,xi,ze)
        print('w %.3f xi1 %.4f zeta1 %.4f alpha %.4f | log Ktilde on real axis: min %.4f max %.4f, L1 norm %.4f'%(w,xi,ze,al,v.min(),v.max(),np.trapezoid(abs(v),t)))
        # K+ at real xi1: limit from above
        for eps in (1e-2,1e-3):
            Kp=Kplus(xi+1j*eps,t,v)
        ph=np.angle((xi+1j*al)*Kp)
        amp=2*kp/abs(dL(xi)*(xi+1j*al)*Kp)
        print('   wave: amplitude/r %.5f  phase part atan(alpha/xi) %.4f  arg K+ %.4f  |K+(xi1)| %.4f'%(amp,np.arctan2(al,xi),np.angle(Kp),abs(Kp)))
        # complex roots of L
        for z0 in (8.45+4.35j,15.0+5.4j,21.4+6.07j):
            z=z0
            for it in range(50): z=z-L(z)/dL(z)
            Kp=Kplus(z,t,v)
            print('   root %.3f%+.3fi: |residue amplitude|/r (pair) %.2e  |K+| %.4f'%(z.real,z.imag,2*kp/abs(dL(z)*(z+1j*al)*Kp),abs(Kp)))

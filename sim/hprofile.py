import numpy as np, scipy.optimize as so, fp, range_study as rs, sys
from hres import setup, kp
def Hexplicit(w,eta,nev=6):
    b,L,dL,xi,ze,al,Kt=setup(w)
    eps=kp/((1-b)*al)                    # slope per unit r (K+ = 1)
    U=eps*(eta-1/al)
    roots=[xi+0j]
    for j in range(1,nev+1):
        z=complex(2*np.pi*j+2.2, 3.5+np.log(j+1))
        for it in range(80): z=z-L(z)/dL(z)
        roots.append(z)
    for z in roots:
        U=U+2*np.real(-kp*np.exp(-1j*z*eta)/(dL(z)*(z+1j*al)))
    return -U*(-1)   # U(eta)/r with U(0) = -1:  formula used U(0) = -r
if __name__=='__main__':
    for w,gu in ((0.874,-1.28),(0.934,-1.87),(0.964,-2.70)):
        rs.setup(5/3); fp.K1=0.25
        f=lambda e: fp.solve(e,w=w)['e_switch']-1
        r=so.brentq(f,gu-0.06,gu+0.06,xtol=1e-11); s=fp.solve(r,w=w,nsub=60)
        eta,U=s['eta'],s['U']; r0=-np.interp(0.0,eta,U)
        for nev in (0,1,6):
            g=np.linspace(r+0.5,-0.01,300); ex=Hexplicit(w,g,nev)
            g2=np.linspace(r+0.5,-0.3,300); ex2=Hexplicit(w,g2,nev)
            print('w %.3f etas %.3f nev %d: max |U/r solver - explicit| on [etas+0.5,0): %.2e ; on [etas+0.5,-0.3]: %.2e'%(w,r,nev,abs(np.interp(g,eta,U)/r0-ex).max(),abs(np.interp(g2,eta,U)/r0-ex2).max()))

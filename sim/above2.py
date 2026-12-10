"""Above end with the window oscillator identity:
phi = r*Gt(a) - d*(1-om*IK) + (om*k1/k) int K g + smalls,  K(x)=sin(om x)+tan(om)(1-cos(om x)), om = sqrt(k/b)."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
from scipy.optimize import brentq
fp.K1=0.25; kap=0.75; kp=0.1; k1=0.25; d=1.0; k=1.0
for w in map(float,sys.argv[1:]):
    b=w*w; om=np.sqrt(k/b)
    s0=fp.solve(-28.0,w=w,nsub=80); eta=s0['eta']; H=s0['U']
    Hf=lambda x: np.interp(x,eta,H)
    class F:
        def __init__(s,a):
            q=fp.solve(a,w=w,nsub=80); s.eta=q['eta']; s.U=q['U']
        def __call__(s,x): return np.interp(x,s.eta,s.U)
    def phi(a):
        U=F(a); return U(a+1)-U(a)-d
    grid=np.arange(-5.0,-1.0,0.1); ph=[phi(a) for a in grid]
    ac=[brentq(phi,grid[i],grid[i+1]) for i in range(len(grid)-1) if ph[i]>0>ph[i+1]][-1]
    rs=-F(ac)(0)
    x=np.linspace(0,1,2001); K=np.sin(om*x)+np.tan(om)*(1-np.cos(om*x)); IK=np.trapezoid(K,x)
    eH=lambda t: (Hf(t+1)-Hf(t))/(-Hf(0))
    Gt=lambda a: eH(a)-om*np.trapezoid(K*eH(a-1+x),x)
    aa=np.linspace(ac-1.6,min(ac+0.6,-1.0),221); mg=np.array([rs*Gt(a)-d*(1-om*IK) for a in aa])
    ab=aa[mg.argmax()]
    print('w %.3f om %.3f cos om %.3f om*IK %.4f crack %.3f r* %.4f | best a %.3f (crack%+.2f) margin r*Gt-d(1-om IK) = %+.4f ; r*Gt there %.4f'%(w,om,np.cos(om),om*IK,ac,rs,ab,ab-ac,mg.max(),rs*Gt(ab)))
    for a in [ab-0.4,ab-0.2,ab,ab+0.2,ac]:
        U=F(a); r=-U(0); e=lambda t: U(t+1)-U(t)
        g=e(a-1+x)-d
        pos=om*k1/k*np.trapezoid(K*g,x)
        print('   a %.3f (crack%+.2f): phi %+.4f r %.4f | r*Gt-d(1-omIK) %+.4f | rGt-d(1-omIK) %+.4f + wake term %+.4f = %+.4f (resid %+.1e) | wake g [%+.3f,%+.3f]'%(
            a,a-ac,e(a)-d,r,rs*Gt(a)-d*(1-om*IK),r*Gt(a)-d*(1-om*IK),pos,r*Gt(a)-d*(1-om*IK)+pos,e(a)-d-(r*Gt(a)-d*(1-om*IK)+pos),g.min(),g.max()))

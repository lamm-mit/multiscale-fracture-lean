"""Above-end budget: for trial positions a near the crest, true rests D = U - c'H right of the window."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
from scipy.optimize import brentq
fp.K1=0.25; kap=0.75; kp=0.1; k1=0.25; d=1.0
for w in map(float,sys.argv[1:]):
    b=w*w
    s0=fp.solve(-28.0,w=w,nsub=40); eta=s0['eta']; H=s0['U']; 
    Hf=lambda x: np.interp(x,eta,H)
    class F:
        def __init__(s,a):
            q=fp.solve(a,w=w,nsub=40); s.eta=q['eta']; s.U=q['U']
        def __call__(s,x): return np.interp(x,s.eta,s.U)
    sol=F
    def phi(a):
        U=sol(a); return U(a+1)-U(a)-d
    grid=np.arange(-5.0,-1.0,0.1); ph=[phi(a) for a in grid]
    ac=[brentq(phi,grid[i],grid[i+1]) for i in range(len(grid)-1) if ph[i]>0>ph[i+1]][-1]
    Uc=sol(ac); rs=-Uc(0)
    eH=lambda x: (Hf(x+1)-Hf(x))/(-Hf(0))   # strain of H per unit tip stretch
    xs=np.linspace(ac-1.5,min(ac+0.8,-1.0),200); g=eH(xs); acr=xs[g.argmax()]
    print('w %.3f crack %.3f r* %.4f crest at %.3f (crack%+.2f) r*Gamma_max-d %.4f'%(w,ac,rs,acr,acr-ac,rs*g.max()-d))
    for a in [acr-0.3,acr,acr+0.15, ac, min(ac+0.3,-1.2), min(ac+0.5,-1.05)]:
        U=sol(a); r=-U(0)
        xx=np.linspace(4,6,50); cp=np.mean(U(xx)/Hf(xx))
        D=lambda x: U(x)-cp*Hf(x)
        xr=np.linspace(a+1,a+2,201); Dr=D(xr); dD=np.gradient(Dr,xr)
        e=lambda x: U(x+1)-U(x)
        ww=e(np.linspace(a-1,a,201)); wi=e(np.linspace(a,a+1,201))
        M2=kap*abs(ww-d).max(); F0=0.129*M2
        print('  a %.3f (crack%+.2f) phi %+.4f r %.4f c\'H0/U0 %.5f | r*Gam-d %+.4f rGam-d %+.4f | D on[a+1,a+2]: D(a+1) %+.2e max|D| %.2e D\'(a+1) %+.2e | D(a)-.. window: U(a)-c\'H(a) %+.3e | wake e-d [%+.3f,%+.3f] window e-d [%+.3f,%+.3f] F0bound %.4f'%(
            a,a-ac,e(a)-d,r,cp*Hf(0)/U(0),rs*eH(a)-d,r*eH(a)-d,Dr[0],abs(Dr).max(),dD[0],D(a),(ww-d).min(),(ww-d).max(),(wi-d).min(),(wi-d).max(),F0))

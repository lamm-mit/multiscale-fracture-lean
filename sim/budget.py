"""Float survey for the non-circular budget (window plan): for crossing positions a around the crack,
true phi, wake strain range on [a-1,a], window strain range, crude tent bound, error of phi from the unknown wake strain."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
from scipy.optimize import brentq
fp.K1=0.25; kap=0.75; kp=0.1; k1=0.25; d=1.0
for w in map(float,sys.argv[1:]):
    b=w*w
    def phi(a):
        s=fp.solve(a,w=w,nsub=40); return np.interp(a+1,s['eta'],s['U'])-np.interp(a,s['eta'],s['U'])-d
    # crack: root of phi nearest tip with phi>0 behind
    grid=np.arange(-5.0,-1.0,0.1); ph=[phi(a) for a in grid]
    roots=[brentq(phi,grid[i],grid[i+1]) for i in range(len(grid)-1) if ph[i]>0>ph[i+1]]
    ac=roots[-1]
    print('w',w,'crack',ac, 'all down-crossings',roots)
    for off in [-0.6,-0.4,-0.3,-0.2,0.0,0.2,0.3,0.4]:
        a=ac+off
        s=fp.solve(a,w=w,nsub=40); eta,U=s['eta'],s['U']
        e=lambda x: np.interp(x+1,eta,U)-np.interp(x,eta,U)
        xs=np.linspace(a-1,a,201); ws=e(xs)
        xw=np.linspace(a,a+1,201); ew=e(xw)
        far=e(np.linspace(-25,-20,50)).mean()
        allw=e(np.linspace(-20,a,2001))
        W=abs(ew-d).max()
        crude=kap/b*0.5*W/(1-k1/b)
        print('  a=crack%+.1f=%.3f phi %+.4f r %.4f eps %.4f | wake[a-1,a] min %.4f max %.4f | whole wake min %.4f max %.4f | window e-d min %+.3f max %+.3f | crude |e-eps|<=%.3f | phi err from wake range(true) %.4f, (crude) %.4f'%(off,a,e(a)-d,-np.interp(0,eta,U),far,ws.min(),ws.max(),allw.min(),allw.max(),(ew-d).min(),(ew-d).max(),crude,k1/(2*b)*(ws.max()-ws.min())/2,k1/(2*b)*crude))

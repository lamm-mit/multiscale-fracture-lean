import numpy as np, sys, time
sys.path.insert(0,'/root/work/num')
import fp, range_study as rs
from hres import setup, kp
from scipy.optimize import brentq
rs.setup(5/3); fp.K1=0.25
k1=0.25
def run(w):
    b,L,dL,xi,ze,al,Kt=setup(w)
    def phi(etas):
        s=fp.solve(etas,w=w,nsub=20); return s['e_switch']-1
    ets=np.arange(-4.0,-0.4,0.15); ph=[phi(e) for e in ets]
    # crack root: phi>0 to the left, <0 to the right, nearest to the tip
    root=None
    for i in range(len(ets)-1,0,-1):
        if ph[i-1]>0 and ph[i]<0:
            root=brentq(phi,ets[i-1],ets[i],xtol=1e-6); break
    s=fp.solve(root,w=w,nsub=20); eta,U=s['eta'],s['U']
    Ui=lambda q: np.interp(q,eta,U)
    r=-Ui(0.0)
    q=np.arange(root+0.02,6,0.01); e=Ui(q+1)-Ui(q)
    qb=np.arange(-15,root-0.02,0.01); eb=Ui(qb+1)-Ui(qb)
    h=1e-2; sl=((Ui(root+1+h)-Ui(root+h))-(Ui(root+1-h)-Ui(root-h)))/(2*h)
    # second local max of e ahead of etas (beyond first 0.3)
    m2=e[q>root+0.5].max()
    print('w %.3f period %.2f etas* %.3f r %.4f wake %.4f slope %.3f max e beyond +0.5: %.4f min behind %.4f maxphi %.3f at %.2f, phi(-1) %.3f'%(w,2*np.pi/xi,root,r,Ui(-21)-Ui(-22),sl,m2,eb.min(),max(ph),ets[int(np.argmax(ph))],phi(-1.0)))
for w in map(float,sys.argv[1:]): 
    t=time.time(); run(w)

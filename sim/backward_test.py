"""Backward window ODE test: delta = U - cH on [a, a+4], pieces of delta(a), slope budget."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
from scipy.optimize import brentq
fp.K1=0.25; kap=0.75; kp=0.1
def sol(etas,w):
    s=fp.solve(etas,w=w,nsub=40); return s['eta'],s['U'],s['e_switch']
def run(w):
    b=w*w
    eta,UH,_=sol(-28.0,w); H=lambda q: np.interp(q,eta,UH)
    phi=lambda e: sol(e,w)[2]-1
    ets=np.arange(-4.5,-0.9,0.1); ph=[phi(e) for e in ets]
    for i in range(len(ets)-1,0,-1):
        if ph[i-1]>0 and ph[i]<0: root=brentq(phi,ets[i-1],ets[i],xtol=1e-8); break
    print('w %.3f crack %.4f'%(w,root))
    for name,a in [('crack',root),('crack-0.6',root-0.6),('crack-0.3',root-0.3),('crack+0.2',root+0.2),('-2',-2.0)]:
        eta2,U2,es=sol(a,w); U=lambda x: np.interp(x,eta2,U2)
        c=U(0.0)/H(0.0)
        dl=lambda x: U(x)-c*H(x)
        x1=np.linspace(a,a+1,801); x2=np.linspace(a+1,a+4,2401)
        s=np.linspace(a,a+1,2001); h=1e-3
        dp=(dl(a+1+h)-dl(a+1-h))/(2*h)
        eU=U(s)-U(s-1); eH=H(s)-H(s-1)
        tr=lambda f: np.sum((f[1:]+f[:-1])/2)*(s[1]-s[0])
        A=-(1/b)*tr((s-a)*(fp.K1*eU+kap-c*eH))
        B=(1/b)*tr((s-a)*(dl(s+1)-dl(s)))
        Alo=-(1/b)*tr((s-a)*(fp.K1*1.0+kap-c*eH)); 
        eps=U(-21)-U(-22)
        xs=np.linspace(a+1,a+2,401); eHp=(H(xs+1+h)-H(xs+h)-H(xs+1-h)+H(xs-h))/(2*h)
        print('  %-9s a %.3f phi %+.4f c %.4f eps %.4f | sup|d| win %.4f right %.5f | d(a) %+.5f = d(a+1) %+.5f - d\'(a+1) %+.5f + A %+.5f + B %+.5f | A(e=1) %+.5f spread %.5f | max c eH\' %.4f need %.4f | wake e in [%.4f,%.4f]'%(
            name,a,es-1,c,eps,abs(dl(x1)).max(),abs(dl(x2)).max(),dl(a),dl(a+1),dp,A,B,Alo,abs(A-Alo),(c*eHp).max(),(4+kp)/b*max(abs(dl(x1)).max(),abs(dl(x2)).max()),eU.min(),eU.max()))
for w in map(float,sys.argv[1:]): run(w)

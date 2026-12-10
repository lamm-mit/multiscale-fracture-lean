import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
fp.K1=0.25; kap=0.75; kp=0.1; k1=0.25; d=1.0; k=1.0
w=float(sys.argv[1]); rs=float(sys.argv[2]); b=w*w; om=np.sqrt(k/b)
s0=fp.solve(-28.0,w=w,nsub=80); eta=s0['eta']; H=s0['U']
Hf=lambda x: np.interp(x,eta,H)
x=np.linspace(0,1,2001); K=np.sin(om*x)+np.tan(om)*(1-np.cos(om*x)); IK=np.trapezoid(K,x)
eH=lambda t: (Hf(t+1)-Hf(t))/(-Hf(0))
Gt=lambda a: eH(a)-om*np.trapezoid(K*eH(a-1+x),x)
print('w',w,'1-om*IK',1-om*IK,'q',om*k1/k*IK)
for a in np.arange(-6.0,-0.99,0.2):
    q=fp.solve(a,w=w,nsub=40); U=lambda t: np.interp(t,q['eta'],q['U'])
    e=lambda t: U(t+1)-U(t); g=e(a-1+x)-d
    print('a %.1f  r*Gt %.4f  r*Gt-(1-omIK) %+.4f | true phi %+.4f r %.4f wake g [%+.3f,%+.3f] wake term %+.4f'%(a,rs*Gt(a),rs*Gt(a)-(1-om*IK),e(a)-d,-U(0),g.min(),g.max(),om*k1/k*np.trapezoid(K*g,x)))

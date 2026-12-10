"""Form 2 (no elimination of D1): phi >= r*Gh(a) - d cos(om) + D(a+1)(1-cos om) + D1(a+1) sin(om)/om + (om k1/k) int sin(om x) g(a-1+x) - k-term(D ahead)."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
fp.K1=0.25; kap=0.75; kp=0.1; k1=0.25; d=1.0; k=1.0
w=float(sys.argv[1]); rs=float(sys.argv[2]); b=w*w; om=np.sqrt(k/b)
s0=fp.solve(-28.0,w=w,nsub=80); eta=s0['eta']; H=s0['U']; HV=-s0['V']/w
Hf=lambda x: np.interp(x,eta,H); H1f=lambda x: np.interp(x,eta,HV)
x=np.linspace(0,1,2001); S=np.sin(om*x)
eH=lambda t: (Hf(t+1)-Hf(t))/(-Hf(0))
Gh=lambda a: eH(a)-om*np.trapezoid(S*eH(a-1+x),x)
print('w',w,'cos om',np.cos(om),'1-cos',1-np.cos(om),'sin/om',np.sin(om)/om)
for a in np.arange(-5.0,-0.99,0.25):
    q=fp.solve(a,w=w,nsub=80); U=lambda t: np.interp(t,q['eta'],q['U']); U1=lambda t: np.interp(t,q['eta'],-q['V']/w)
    r=-U(0); c=U(0)/Hf(0)
    D=lambda t: U(t)-c*Hf(t); D1=lambda t: U1(t)-c*H1f(t)
    e=lambda t: U(t+1)-U(t); g=e(a-1+x)-d
    wt=om*k1/k*np.trapezoid(S*g,x); ah=om*np.trapezoid(S*D(a+1+x),x)
    pred=r*Gh(a)-d*np.cos(om)+D(a+1)*(1-np.cos(om))+D1(a+1)*np.sin(om)/om+wt-ah
    print('a %.2f r*Gh-d cos %+.4f | phi %+.4f pred %+.4f | r %.3f D(a+1) %+.1e D1(a+1) %+.2e max|D| ahead %.1e wake term %+.4f g[%+.3f,%+.3f]'%(a,rs*Gh(a)-d*np.cos(om),e(a)-d,pred,r,D(a+1),D1(a+1),abs(D(a+1+x)).max(),wt,g.min(),g.max()))

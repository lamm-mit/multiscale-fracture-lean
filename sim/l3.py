"""Third relation: the window moment  int K3(x) S(a+x) dx = small,  S = k1 g + k d - k r eH(.-1).
K3 from P_J + (1 - sin om/om) P_I / cos om,  P(t) = (om/k) int_t^{a+1} sin(om(s-t)) S(s) ds."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
fp.K1=0.25; kap=0.75; kp=0.1; k1=0.25; d=1.0; k=1.0
w=float(sys.argv[1]); b=w*w; om=np.sqrt(k/b)
s0=fp.solve(-28.0,w=w,nsub=80); eta=s0['eta']; H=s0['U']
Hf=lambda x: np.interp(x,eta,H); H0=Hf(0.0)
eH=lambda t: -(Hf(t+1)-Hf(t))/H0
N=2001; x=np.linspace(0,1,N)
# P(tau-coordinate): for window point s0 = a + y: P = (om/k) int_y^1 sin(om (x - y)) S(x) dx.
# P_I = int_0^1 P dy = (1/k) int (1-cos(om x)) S(x) dx ;  P_J = int_0^1 y P(y) dy  [weight (s-a)]
# int_0^x y sin(om(x-y)) dy = x/om - sin(om x)/om^2
KI=(1-np.cos(om*x))/k
KJ=(om/k)*(x/om-np.sin(om*x)/om**2)
K3=KJ+(1-np.sin(om)/om)*KI/np.cos(om)
print('w',w,'K3 mass',np.trapezoid(K3,x),'om^2*mass',om**2*np.trapezoid(K3,x),'K3 min',K3.min())
for a in np.arange(-4.5,-0.99,0.25):
    q=fp.solve(a,w=w,nsub=80); U=lambda t: np.interp(t,q['eta'],q['U'])
    g=U(a+x)-U(a-1+x)-d
    den=np.trapezoid(K3*eH(a-1+x),x); m=np.trapezoid(K3,x)
    r3=(d*m+(k1/k)*np.trapezoid(K3*g,x))/den; r30=d*m/den
    print('a %.2f true r %.4f | L3 with true wake %.4f | with g=0 %.4f | g range [%+.3f,%+.3f] phi %+.4f'%(a,-U(0),r3,r30,g.min(),g.max(),U(a+1)-U(a)-d))

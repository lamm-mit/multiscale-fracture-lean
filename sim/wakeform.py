"""Check: b g(eta) = (k-b) d + kp m + k1 tent(g 1_{s<=a})(eta) + k tent(h 1_{s>a})(eta) for eta <= a,
g = h = e - d, e(s)=U(s+1)-U(s), m = int_0^inf U; and the size of each piece on [a-1,a]."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
fp.K1=0.25; kp=0.1; k1=0.25; d=1.0; k=1.0
w=float(sys.argv[1]); b=w*w
for a in [float(z) for z in sys.argv[2:]]:
    q=fp.solve(a,w=w,nsub=80); et=q['eta']; Uv=q['U']
    U=lambda t: np.interp(t,et,Uv)
    m=np.trapezoid(Uv[et>=0],et[et>=0])
    e=lambda s: U(s+1)-U(s)
    def tent(f,eta,n=400):
        # triangle kernel on [eta-1, eta+1]
        s=np.linspace(eta-1,eta+1,2*n+1); wgt=1-abs(s-eta)
        return np.trapezoid(wgt*f(s),s)
    print('w',w,'a',a,'r',-U(0),'kp m',kp*m,'(k-b)d+kp m',(k-b)*d+kp*m,'phi',e(a)-d)
    for eta in np.linspace(a-1,a,6):
        lhs=b*(e(eta)-d)
        t1=k1*tent(lambda s:(e(s)-d)*(s<=a),eta); t2=k*tent(lambda s:(e(s)-d)*(s>a),eta)
        print('   eta %.2f g %.4f  b g %.4f = %.4f  [const %.4f wake %.4f window %.4f]'%(eta,e(eta)-d,lhs,(k-b)*d+kp*m+t1+t2,(k-b)*d+kp*m,t1,t2))
    ss=np.linspace(a,a+1,11); print('   h on window:',np.round(e(ss)-d,3))

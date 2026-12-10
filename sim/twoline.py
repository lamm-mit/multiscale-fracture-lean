"""Near-field prediction of (r, phi) from two linear relations (window oscillator at a; tent identity for the strain at a),
with wake strain replaced by eps(r) (momentum balance) and D right of the window dropped."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
fp.K1=0.25; kap=0.75; kp=0.1; k1=0.25; d=1.0; k=1.0
w=float(sys.argv[1]); b=w*w; om=np.sqrt(k/b)
s0=fp.solve(-28.0,w=w,nsub=80); eta=s0['eta']; H=s0['U']
Hf=lambda x: np.interp(x,eta,H); H0=Hf(0.0)
m=(eta>=0)&(eta<=60); print('int H',np.trapezoid(H[m],eta[m]),'H0',H0)
mh=np.trapezoid(H[m],eta[m])/H0
eH=lambda t: -(Hf(t+1)-Hf(t))/H0      # strain per unit r  (U = -(r/H0) H)
eps=lambda r: (kap*d-kp*mh*r)/(b-k1)
N=801; x=np.linspace(0,1,N)
def pred(a,r):
    t=a+x                               # window points
    S=k1*(eps(r)-d)+k*(d-r*eH(t-1))
    I=-(1/k)*np.trapezoid((1-np.cos(om*x))*S,x)/np.cos(om)
    D1=-(k/b)*I
    Dw=np.empty(N)
    for i in range(N):
        tt=x[i:]; Dw[i]=-D1*np.sin(om*(1-x[i]))/om-(om/k)*np.trapezoid(np.sin(om*(tt-x[i]))*S[i:],tt)
    ew=r*eH(t)-Dw
    p1=ew[0]-d
    p2=(k/b)*np.trapezoid((1-x)*ew,x)+(k1*eps(r)+kap*d)/(2*b)-d
    return p1,p2
print('w',w)
for a in np.arange(-4.5,-0.99,0.25):
    A0=pred(a,0.0); A1=pred(a,1.0)
    # p1(r)=A0[0]+r*(A1[0]-A0[0]); p2 similarly; equal ->
    s1=A1[0]-A0[0]; s2=A1[1]-A0[1]
    rp=(A0[1]-A0[0])/(s1-s2); pp=A0[0]+rp*s1
    q=fp.solve(a,w=w,nsub=40); U=lambda t: np.interp(t,q['eta'],q['U'])
    print('a %.2f  predicted r %.4f phi %+.4f | true r %.4f phi %+.4f | slopes L1 %.3f L2 %.3f'%(a,rp,pp,-U(0),U(a+1)-U(a)-d,s1,s2))

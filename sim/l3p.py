"""L3 with polynomial test functions psi0=(1-x/L)^2, psi1=x(1-x/L)^2 on [a+1, a+1+L] (x=t-a-1): local, no cutoff, no D1 at the far end."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
fp.K1=0.25; kap=0.75; kp=0.1; k1=0.25; d=1.0; k=1.0
w=float(sys.argv[1]); L=float(sys.argv[2]); b=w*w; om=np.sqrt(k/b)
s0=fp.solve(-28.0,w=w,nsub=80); eta=s0['eta']; H=s0['U']
Hf=lambda x: np.interp(x,eta,H); H0=Hf(0.0)
eH=lambda t: -(Hf(t+1)-Hf(t))/H0
N=4001; x=np.linspace(0,1,N); h=x[1]-x[0]
p0=lambda y:(1-y/L)**2; p1=lambda y:y*(1-y/L)**2
def vsol(p):   # v''+om^2 v = p(x+... ) weight on window is psi(s+1): x_window in [0,1] -> psi argument y = x (since s+1-a-1 = s-a)
    v=np.array([np.trapezoid(np.sin(om*(xx-x[:i+1]))/om*p(x[:i+1]),x[:i+1]) if i>0 else 0.0 for i,xx in enumerate(x)])
    v1=np.array([np.trapezoid(np.cos(om*(xx-x[:i+1]))*p(x[:i+1]),x[:i+1]) if i>0 else 0.0 for i,xx in enumerate(x)])
    return v,v1
v0,v0d=vsol(p0); v1,v1d=vsol(p1)
K3=k*v1[-1]*v0+(b-k*v0[-1])*v1
mass=np.trapezoid(K3,x)
print('w',w,'L',L,'om^2*mass',om**2*mass,'b-k v0(1)',b-k*v0[-1],'k v1(1)',k*v1[-1],'K3min',K3.min())
cA=k*v1[-1]*(2*b/L+k*v0d[-1])+(b-k*v0[-1])*(k*v1d[-1]-b)
print(' coefficient of A0 on the right:',cA,' of R0:',k*v1[-1],' of R1:',b-k*v0[-1],' -> relative to om^2*mass:',cA/(om**2*mass),k*v1[-1]/(om**2*mass),(b-k*v0[-1])/(om**2*mass))
# weights of D right of the window in R0,R1 (for the bound): s in [a+1, a+2]: k(psi(y+1)-2psi(y)) - b psi''(y), y=s-a-1 ; interior (k-b)psi''
y=np.linspace(0,L+1,int(1000*(L+1))+1)
def wR(p,pdd):
    P=lambda z: np.where((z>=0)&(z<=L),p(z),0.0)
    W=k*(P(y+1)-2*P(y)+np.where(y>=1,P(y-1),0.0))-b*np.where(y<=L,pdd(y),0.0)
    return W
W0=wR(p0,lambda z:2/L**2+0*z); W1=wR(p1,lambda z:-4/L+6*z/L**2)
for nm,W in (('R0',W0),('R1',W1)):
    print(' ',nm,'int |W| e^{-3y} =',np.trapezoid(abs(W)*np.exp(-3*y),y),' int|W| =',np.trapezoid(abs(W),y))
bnd=(abs(cA)+k*v1[-1]*np.trapezoid(abs(W0)*np.exp(-3*y),y)+(b-k*v0[-1])*np.trapezoid(abs(W1)*np.exp(-3*y),y))/(om**2*mass)
bndu=(k*v1[-1]*np.trapezoid(abs(W0),y)+(b-k*v0[-1])*np.trapezoid(abs(W1),y))/(om**2*mass)
print(' relative error of r per unit F0 (decaying part):',bnd,' per unit uniform delta\':',bndu)
for a in np.arange(-4.0,-0.99,0.5):
    q=fp.solve(a,w=w,nsub=80); U=lambda t: np.interp(t,q['eta'],q['U'])
    g=U(a+x)-U(a-1+x)-d
    den=np.trapezoid(K3*eH(a-1+x),x)
    r3=(d*mass+(k1/k)*np.trapezoid(K3*g,x))/den; r30=d*mass/den
    print('  a %.2f true r %.4f | L3\' true wake %.4f | g=0 %.4f'%(a,-U(0),r3,r30))

"""Float prototype at a general speed (switching bond n0): contraction constants and sign-window margins."""
import numpy as np, math, sys, scipy.linalg as sl, scipy.optimize as so
import fp
from range_study import setup, norm32
w=float(sys.argv[1]) if len(sys.argv)>1 else 0.9341185
guess=float(sys.argv[2]) if len(sys.argv)>2 else -1.873
NA_,NB_=int(sys.argv[3]) if len(sys.argv)>3 else 16, int(sys.argv[4]) if len(sys.argv)>4 else 3
setup(5/3)
from fp import *
f=lambda e: fp.solve(e,w=w)['e_switch']-1
r=so.brentq(f,guess-0.05,guess+0.05,xtol=1e-14)
s=fp.solve(r,w=w); x=s['x']; xs=s['xs']; tau=s['tau']; T=s['T']; n0=s['n0']
SIZE=fp.SIZE; P=fp.P; OM=fp.OM
print('etas %.10f n0 %d tau %.10f T %.10f slope de/dtau %.5f'%(r,n0,tau,T,(f(r-1e-6)-f(r+1e-6))/2e-6*w))
nn=norm32(s['M']); print('norms 2^k:',['%.3f'%v for v in nn])
g=1.0
for v in nn[:5]: g*=(1+v)
print('geom32 bound',g,' apost const',g/(1-nn[5]))
g64=g*(1+nn[5]); print('geom64 bound',g64,' apost const',g64/(1-nn[6]))
A1,c1=fp.gen(n0); A2,c2=fp.gen(n0+1)
def Aaff(A,c):
    B=np.zeros((SIZE+1,SIZE+1)); B[:SIZE,:SIZE]=A; B[:SIZE,SIZE]=c; return B
B1=Aaff(A1,c1); B2=Aaff(A2,c2)
ext=lambda v: np.append(v,1.0)
J=5; EPS=float(sys.argv[5]) if len(sys.argv)>5 else 2e-4; ALPHA=4.37
def fun(coefs):
    l=np.zeros(SIZE+1)
    for n,c,wt in coefs: l[P(n,c)]+=wt/OM**n
    return l,sum(abs(wt)/OM**n for n,c,wt in coefs)
e=lambda n: fun([(n+1,0,1),(n,0,-1)])
de=lambda n: fun([(n+1,1,1),(n,1,-1)])
dd=lambda n: fun([(n+1,0,1),(n,0,-2),(n-1,0,1)])
worst={}; maxnorm=0
def interval(Bm,y,D,phase,i):
    global maxnorm
    cs=[y]
    for j in range(1,J+1): cs.append(Bm@cs[-1]/j)
    ny=abs(y[:SIZE]).max(); maxnorm=max(maxnorm,ny*math.exp(ALPHA*D))
    tail=(ALPHA*D)**(J+1)/math.factorial(J+1)*math.exp(ALPHA*D)*ny
    def rng(lf):
        l,nrm=lf; p=[l@c for c in cs]
        var=sum(abs(p[j])*D**j for j in range(1,J+1))+nrm*(math.exp(ALPHA*D)*EPS+tail)
        return p[0]-var,p[0]+var
    chk=[]
    for n in range(n0+1,n0+8):
        lo,hi=rng(e(n)); chk.append(('e%+d<=1'%(n-n0),1-hi))
    lo,hi=rng(de(n0)); chk.append(('de0>0',lo))
    lo,hi=rng(e(n0-1)); chk.append(('e-1-1',lo-1))
    for n in (n0-2,n0-1):
        lo,hi=rng(dd(n)); chk.append(('|dd%+d|'%(n-n0),max(abs(lo),abs(hi))))
    for k,v in chk:
        if k not in worst or (v<worst[k][0] if not k.startswith('|') else v>worst[k][0]): worst[k]=(v,phase,i)
D1=tau/NA_; D2=(T-tau)/NB_
print('substeps',D1,D2,'alpha*D',ALPHA*D1,ALPHA*D2)
y=ext(x); F1=sl.expm(B1*D1); F2=sl.expm(B2*D2)
for i in range(NA_): interval(B1,y,D1+1e-9,'A',i); y=F1@y
print('switch strain',e(n0)[0]@y)
for i in range(NB_): interval(B2,y,D2+1e-9,'B',i); y=F2@y
for k,v in worst.items(): print(k,v)
print('max norm',maxnorm,'||x||',abs(x).max())
u=lambda x_,n: x_[P(n,0)]/OM**n
print('r = -U(0) = -u_1 at end of period = -u_0 at start:', -u(x,0))
q=0.25/w**2; print('q',q,'q*5/3',q*5/3,'q*25/9',q*25/9)
# deeper bonds: exact (EPS-free) ranges over the period by dense sampling
ts=np.linspace(0,T,400,endpoint=False)
res={}
for t in ts:
    if t<=tau: yy=sl.expm(B1*t)@ext(x)
    else: yy=sl.expm(B2*(t-tau))@ext(xs)
    for k in range(1,9):
        ev=e(n0-k)[0]@yy; dv=dd(n0-k)[0]@yy
        a=res.setdefault(k,[9,-9,0]); a[0]=min(a[0],ev); a[1]=max(a[1],ev); a[2]=max(a[2],abs(dv))
for k,a in res.items(): print('bond n0-%d: e in [%.5f, %.5f]  max|dd(n0-%d)| %.5f'%(k,a[0],a[1],k,a[2]))

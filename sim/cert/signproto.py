import numpy as np, math
from fp import *
r=-2.2118927564; s=solve(r); x=s['x']; xs=s['xs']; tau=s['tau']; T=s['T']
A1,c1=gen(-2); A2,c2=gen(-1)
def Aaff(A,c):
    B=np.zeros((SIZE+1,SIZE+1)); B[:SIZE,:SIZE]=A; B[:SIZE,SIZE]=c; return B
B1=Aaff(A1,c1); B2=Aaff(A2,c2)
ext=lambda v: np.append(v,1.0)
J=5; EPS=2e-4; ALPHA=4.37
def fun(coefs):  # list of (n,c,weight)
    l=np.zeros(SIZE+1)
    for n,c,wt in coefs: l[P(n,c)]+=wt/OM**n
    nrm=sum(abs(wt)/OM**n for n,c,wt in coefs)
    return l,nrm
e=lambda n: fun([(n+1,0,1),(n,0,-1)])
de=lambda n: fun([(n+1,1,1),(n,1,-1)])
dd=lambda n: fun([(n+1,0,1),(n,0,-2),(n-1,0,1)])
worst={}
maxnorm=0
def interval(Bm,y,D,phase,i):
    global maxnorm
    cs=[y]; 
    for j in range(1,J+1): cs.append(Bm@cs[-1]/j)
    ny=abs(y[:SIZE]).max(); maxnorm=max(maxnorm,ny*math.exp(ALPHA*D))
    tail=(ALPHA*D)**(J+1)/math.factorial(J+1)*math.exp(ALPHA*D)*ny
    def rng(lf):
        l,nrm=lf
        p=[l@c for c in cs]
        if True: p[0]-=0  # constant
        var=sum(abs(p[j])*D**j for j in range(1,J+1))+nrm*(math.exp(ALPHA*D)*EPS+tail)
        return p[0]-var,p[0]+var
    chk=[]
    for n in (-1,0,1,2,3):
        lo,hi=rng(e(n)); chk.append(('e%d<=1'%n,1-hi))
    lo,hi=rng(de(-2)); chk.append(('de-2>0',lo))
    lo,hi=rng(e(-3)); chk.append(('e-3>=1.01',lo-1.01))
    for n in (-4,-3):
        lo,hi=rng(dd(n)); chk.append(('|dd%d|<=.01'%n,0.01-max(abs(lo),abs(hi))))
    for k,v in chk:
        if k not in worst or v<worst[k][0]: worst[k]=(v,phase,i)
D1=tau/4; D2=(T-tau)/16
y=ext(x)
import scipy.linalg as sl
F1=sl.expm(B1*D1); F2=sl.expm(B2*D2)
for i in range(4): interval(B1,y,D1+1e-9,'A',i); y=F1@y
print('switch strain',e(-2)[0]@y)
for i in range(16): interval(B2,y,D2+1e-9,'B',i); y=F2@y
for k,v in worst.items(): print(k,v)
print('max norm',maxnorm, 'need K*1.6*om^-4 <1:',maxnorm*1.6/OM**4)

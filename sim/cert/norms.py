import numpy as np, scipy.linalg as sl
from fp import *
r=-2.2118927564; s=solve(r); tau=s['tau']; T=s['T']
A1,c1=gen(-2); A2,c2=gen(-1)
D1=tau/4; D2=(T-tau)/16
def nrm(M):
    m=SIZE//2
    return abs(M).sum(axis=1)[m-40:m+40].max()
for nm,A,D,N in (('A',A1,D1,4),('B',A2,D2,16)):
    print(nm,[round(nrm(sl.expm(A*D*i)),3) for i in range(1,N+1)])

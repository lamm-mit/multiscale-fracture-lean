import numpy as np, math
from numpy.polynomial import polynomial as P
T=4.5
def tail_int(coefs):  # coefs[j] multiplies u^j, integrate over t in (T,inf)
    return sum(c/((j-1)*T**(j-1)) for j,c in enumerate(coefs) if c!=0)
def near_int(coefs):  # poly in t on (0,T)
    return sum(c*T**(j+1)/(j+1) for j,c in enumerate(coefs))
Tbar=np.zeros(7); Tbar[2]=7.7; Tbar[4]=50.8+7.7*76.5; Tbar[6]=50.8*76.5
br=np.zeros(5); br[0]=15.013+2*7.7; br[1]=171; br[2]=2*(50.8+7.7*76.5); br[4]=2*50.8*76.5
T1bar=P.polymul(br,[0,0,0,0,1,0,76.5])
def run(N,half=True,ctheta=15/16,verbose=False):
    kap=1/N; eta=1/(1-2.41*kap)
    # ell
    A1=2*eta*(1.185*T+tail_int(Tbar))
    lp_near=[0,2*0.1912]            # |ell'|<= eta*kap*(0.3824 t)
    lp_tail=2*np.concatenate(([0],T1bar))[:]  # 2 t T1bar: t=1/u shifts down
    lp_tail=2*T1bar[1:]             # divide by u
    A2=2*eta**2*(near_int(P.polymul(lp_near,lp_near))+tail_int(P.polymul(lp_tail,lp_tail)))
    m_near=[0,1.185]; m_tail=Tbar[1:]
    B1=2*eta**2*(near_int(P.polymul(m_near,m_near))+tail_int(P.polymul(m_tail,m_tail)))
    d_near=[1.185,0,0.3824]; d_tail=P.polyadd(Tbar,2*T1bar[2:])
    B2=2*eta**2*(near_int(P.polymul(d_near,d_near))+tail_int(P.polymul(d_tail,d_tail)))
    f=0.5 if half else 1.0
    n=math.sqrt(f*B1/(2*math.pi)); q=math.sqrt(f*B2/(2*math.pi))
    C=A1/(2*math.pi)+2*math.sqrt(n*q)
    b2max=math.sqrt(12*kap); beta2=kap/(0.75+0.5*b2max)
    lhs=C*kap*1.01; rhs=ctheta*math.sqrt(beta2)
    if verbose: print(N,'A1',A1,'A2',A2,'B1',B1,'B2',B2,'n',n,'q',q,'C',C,'lhs/rhs',lhs/rhs)
    return lhs/rhs
for N in [400,600,800,1000,1500,2000,3000]:
    print(N, run(N,True), run(N,False))
run(1000,True,verbose=True)

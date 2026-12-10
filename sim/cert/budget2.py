import numpy as np
from budget import sqint_pow,sqint_tail,l1_tail,add
c0,c1=1.185,0.3824; T1=4.5; wf=1.006
ell={2:7.693,4:249.9496,6:1381.76}
tl1={2:54.364,3:157.56,4:3554.166,5:4285.632,6:32716.5952,8:150335.488}
A1=2*T1*c0+2*l1_tail(ell,T1)
A2=2*sqint_pow([0,c1],T1)+2*sqint_tail({n+1:c for n,c in tl1.items()},T1)
B1=2*sqint_pow([0,c0],T1)+2*sqint_tail({n-1:c for n,c in ell.items()},T1)
B2=2*sqint_pow([c0,0,c1],T1)+2*sqint_tail(add(ell,tl1),T1)
print("A1 %.3f A2 %.2f B1 %.2f B2 %.2f"%(A1,A2,B1,B2))
lam0=wf*A1/(2*np.pi)
N=np.sqrt((1.01*wf**2*B1+101*7.32**2*8/3e6)/(4*np.pi)); Q=np.sqrt((1.01*wf**2*B2+101*7.32**2*8/3e18)/(4*np.pi))
print("lam0 %.4f N %.4f Q %.4f"%(lam0,N,Q))
for S in [1,1.5,2,2.25,4]:
    tot=lam0+np.sqrt(S)*N+Q/np.sqrt(S)+0.002
    print(S,"tot %.3f"%tot, "need <= %.3f (15/16), %.3f (3/4)"%(15/16*np.sqrt(200/0.875),0.75*np.sqrt(200/0.875)))
print("lap_le: lam0+2*sqrt? P %.3f, Q2=sqrt(wf^2 A2/2pi)=%.3f"%(lam0,wf*np.sqrt(A2/(2*np.pi))))

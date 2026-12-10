# inertialess chain, viscous bonds (Kelvin-Voigt): g*Lap(udot) + k*Lap(u) - kp*u*intact = 0
# end atom 0 pulled at speed V; pinning on atoms >=1 snaps irreversibly at u>=r
import numpy as np
def run(k=1.0,kp=0.1,g=1.0,V=0.05,r=1.0,N=200,T=3000,dt=0.05):
    u=np.zeros(N+1); intact=np.ones(N+1,bool); intact[0]=False
    M=g*(np.diag(-2*np.ones(N-1))+np.diag(np.ones(N-2),1)+np.diag(np.ones(N-2),-1)); Mi=np.linalg.inv(M)
    tips=[];ts=[]
    t=0
    for step in range(int(T/dt)):
        lap=u[2:]-2*u[1:-1]+u[:-2]
        rhs=-k*lap+kp*u[1:-1]*intact[1:-1]
        rhs[0]-=g*V
        ud=Mi@rhs
        u[1:-1]+=dt*ud; u[0]+=dt*V; t+=dt
        intact&=~(u>=r)
        if step%500==0:
            tip=np.argmax(intact[1:])+1
            tips.append(tip); ts.append(t)
            if tip>N-20: break
    return np.array(ts),np.array(tips),u,intact
for V in [0.02,0.05,0.2]:
  for g in [0.3,1.0,3.0]:
    ts,tips,u,intact=run(V=V,g=g)
    n=len(ts); 
    sp=[(tips[i]-tips[i-n//5])/(ts[i]-ts[i-n//5]) for i in (2*n//5,3*n//5,4*n//5,n-1)]
    lam=np.sqrt(0.1/1.0)
    print(f"V={V} g={g} tipspeeds(4 windows)={np.round(sp,4)}  V/(r*lam)={V/lam:.4f} final tip={tips[-1]}")

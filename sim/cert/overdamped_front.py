# overdamped chain, drag g on each atom, uniform load F, pinning kp snapping irreversibly at r
# g*udot_n = k*(u_{n+1}-2u_n+u_{n-1}) - kp*u_n*intact_n + F ; start: bonded equilibrium F/kp, first 3 atoms snapped
import numpy as np
def run(k=1.0,kp=0.1,g=1.0,F=0.08,r=1.0,N=600,T=3000,dt=0.05):
    u=np.full(N,F/kp); intact=np.ones(N,bool); intact[:3]=False
    ts=[];tips=[]
    for step in range(int(T/dt)):
        up=np.empty(N+2); up[1:-1]=u; up[0]=u[0]; up[-1]=u[-1]
        u=u+dt/g*(k*(up[2:]-2*u+up[:-2])-kp*u*intact+F)
        intact&=~(u>=r)
        if step%200==0:
            tip=int(np.argmax(intact)); ts.append(step*dt); tips.append(tip)
            if tip>N-30: break
    return np.array(ts),np.array(tips)
for F in [0.05,0.08,0.095]:
    for g in [0.5,2.0]:
        ts,tips=run(F=F,g=g); n=len(ts)
        sp=[(tips[i]-tips[i-n//6])/(ts[i]-ts[i-n//6]) for i in (n//3,n//2,2*n//3,5*n//6,n-1)]
        print(f"F/kp r={F/0.1:.2f} g={g}: tip speed in 5 successive windows {np.round(sp,4)}, final tip {tips[-1]}, T={ts[-1]:.0f}")

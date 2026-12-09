# Bond stretch along the steady harmonic crack: is the largest stretch near the tip or in the wake?
# Linear problem with the tip moved at prescribed speed w (pinning acts on atoms n > n0 + w t).
import numpy as np, sys
def run(kp,v,N=6000,n0=4000,k=1.0,m=1.0,dt=0.02):
    w=v*np.sqrt(k/m)
    n=np.arange(N)
    # initial static state: end force F=1 at atom 0, pinned for n>=n0
    kap=kp/k; lam=(2+kap-np.sqrt(kap*kap+4*kap))/2
    F=1.0; utip=F/(k*(1-lam))
    u=np.where(n>=n0, utip*lam**np.clip(n-n0,0,None), utip+(n0-n)*F/k)
    vel=np.zeros(N)
    T=(n0-1500)/w*0+ 1200/w
    steps=int(T/dt); rec=[]
    t=0.0
    for s in range(steps):
        tip=n0+w*t
        f=np.zeros(N)
        f[1:-1]=k*(u[2:]-2*u[1:-1]+u[:-2]); f[0]=k*(u[1]-u[0])-F; f[-1]=k*(u[-2]-u[-1])
        f-=kp*u*(n>tip)
        vel+=dt*f/m; u+=dt*vel; t+=dt
        if s>steps-int(40/w/dt) and s%5==0:
            tip=n0+w*t
            i0=int(tip)
            idx=np.arange(i0-150,i0+40)
            rec.append((idx-tip, u[idx+1]-u[idx]))
    eta=np.concatenate([r[0] for r in rec]); S=np.concatenate([r[1] for r in rec])
    o=np.argsort(eta); eta=eta[o]; S=S[o]
    wake=np.max(np.abs(S[(eta<-60)&(eta>-140)])); near=np.max(np.abs(S[eta>-8])); ahead=np.max(np.abs(S[eta>0]))
    return near/wake, ahead/wake
for kp in [0.01,0.1,1.0,10.0]:
    for v in [0.5,0.6,0.7,0.8,0.9]:
        a,b=run(kp,v)
        print(f"kp/k={kp:<5} v/c={v}: max stretch near tip / wake max = {a:.3f}; ahead of tip / wake max = {b:.3f}",flush=True)

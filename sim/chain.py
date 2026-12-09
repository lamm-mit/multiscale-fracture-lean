import numpy as np, sys
def run(kp, G0_over_Gam, k1=1.0, don=1e9, r=1.0, NF=3000, NB=3000, dt=0.02, verbose=False):
    k0=1.0; m=1.0
    Gam = kp*r*r/2
    # far-field strain e0 from G0 = W(e0) (static energy density of the free segment)
    G0 = G0_over_Gam*Gam
    def force(d):
        return np.where(d<=don, k0*d, k0*don + k1*(d-don))
    def W(d):
        return np.where(d<=don, k0/2*d*d, k0/2*don**2 + k0*don*(d-don) + k1/2*(d-don)**2)
    # solve W(e0)=G0 by bisection
    lo,hi=0.0,1e3
    for _ in range(200):
        mid=(lo+hi)/2
        if W(mid)<G0: lo=mid
        else: hi=mid
    e0=lo
    N=NF+NB
    u=np.zeros(N); vel=np.zeros(N)
    # free atoms 0..NF-1, bonded NF..N-1. start: bonded at rest u=0 except relaxed statically (damped) first
    pinned=np.zeros(N,bool); pinned[NF:]=True
    u[:NF] = -e0*(NF-np.arange(NF))
    # static relaxation with intact bonds (no snapping) by damped dynamics
    def acc(u,pinned):
        d = -(u[:-1]-u[1:])  # stretch of bond i,(i+1): u[i+1]-u[i]
        d = u[1:]-u[:-1]
        f = force(d)
        a = np.zeros(N)
        a[:-1]+=f; a[1:]-=f
        a -= kp*u*pinned
        a[0]=0; a[-1]=0
        return a/m
    # relax
    for it in range(40000):
        a=acc(u,pinned); vel=(vel+a*dt)*0.98; vel[0]=0; u+=vel*dt
    vel[:]=0
    tip_u = u[NF]
    # dynamics with snapping
    t=0; times=[]; 
    a=acc(u,pinned); tip=NF
    T = 0.9*NF/np.sqrt(max(k0,k1))  # until unloading wave hits the left grip (fast speed)
    nsteps=int(T/dt)
    for it in range(nsteps):
        vel+=0.5*dt*a; u+=vel*dt
        snap = pinned & (np.abs(u)>=r)
        if snap.any():
            idx=np.where(snap)[0]
            for i in idx: times.append((t,i-NF))
            pinned[idx]=False
        a=acc(u,pinned); vel+=0.5*dt*a; t+=dt
    times=np.array(times)
    return e0, tip_u, times
if __name__=="__main__":
    kp=float(sys.argv[1]); 
    for g in [float(x) for x in sys.argv[2:]]:
        e0,tipu,times=run(kp,g)
        if len(times)<20: print(kp,g,"no propagation, static tip u",tipu, len(times)); continue
        n=len(times); seg=times[n//2:]
        v=np.polyfit(seg[:,0],seg[:,1],1)[0]
        alpha=v; pred=(g-1)/(g+1)
        R=g*(1-alpha)/(1+alpha)
        print(f"kp={kp} G0/Gam={g} v/c={alpha:.4f} pred={pred:.4f} R/Gam={R:.4f} nbroken={n}")

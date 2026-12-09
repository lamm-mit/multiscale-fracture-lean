import numpy as np, sys
def brentq(f,a,b):
    fa=f(a)
    if fa*f(b)>0: raise ValueError
    for _ in range(200):
        m=(a+b)/2
        if f(m)*fa>0: a=m
        else: b=m
    return (a+b)/2
def run(kp, e0, k1, don, r=1.0, NF=3000, NB=3000, dt=0.01):
    k0=1.0; N=NF+NB
    def force(d): return np.where(d<=don, k0*d, k0*don + k1*(d-don))
    u=np.zeros(N); vel=np.zeros(N)
    pinned=np.zeros(N,bool); pinned[NF:]=True
    u[:NF] = -e0*(NF-np.arange(NF))
    def acc(u,pinned):
        f = force(u[1:]-u[:-1]); a=np.zeros(N); a[:-1]+=f; a[1:]-=f
        a -= kp*u*pinned; a[0]=0; a[-1]=0; return a
    for it in range(60000):
        a=acc(u,pinned); vel=(vel+a*dt)*0.98; vel[0]=0; u+=vel*dt
    vel[:]=0; t=0; times=[]; a=acc(u,pinned)
    T=0.9*NF/np.sqrt(max(k0,k1))
    for it in range(int(T/dt)):
        vel+=0.5*dt*a; u+=vel*dt
        snap = pinned & (np.abs(u)>=r)
        if snap.any():
            for i in np.where(snap)[0]: times.append((t,i-NF))
            pinned[snap]=False
        a=acc(u,pinned); vel+=0.5*dt*a; t+=dt
    return np.array(times)
kp=float(sys.argv[1]); k1=float(sys.argv[2]); don=float(sys.argv[3])
E0=1.0;E1=k1;c1=np.sqrt(k1);Gam=kp/2
for e0 in [float(x) for x in sys.argv[4:]]:
    H=E1*e0**2/2
    old=lambda v: H*(c1-v)/(c1+v)-Gam-(E1-E0)*don**2/2
    new=lambda v: H*(c1-v)/(c1+v)-Gam-((E1-E0)*don**2/2 if v<=1 else (E1-E0)**2*don**2/(2*(E1-v*v)))
    try: vo=brentq(old,0,c1-1e-9)
    except Exception: vo=float('nan')
    try: vn=brentq(new,0,c1-1e-9)
    except Exception: vn=float('nan')
    times=run(kp,e0,k1,don)
    if len(times)<20: print(e0,"no propagation"); continue
    seg=times[len(times)//2:]; v=np.polyfit(seg[:,0],seg[:,1],1)[0]
    print(f"kp={kp} k1={k1} eon={don} e0={e0}: v_lattice={v:.4f}  v_shock_theory={vn:.4f}  v_old(G=Gamma)={vo:.4f}  (c0=1, c1={c1})",flush=True)

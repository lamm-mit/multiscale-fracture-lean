import numpy as np
from adm import run, U_of_eta
from modes import beta
k=1.0
for v in [0.5,0.6,0.7,0.8,0.9,0.97]:
    b=v*v
    for kp in [0.1,0.5,1.0]:
        x,Up,x1,z1=run(k,kp,b,L=4000.0,n=2**22)
        et=np.linspace(0,8,1601); U=U_of_eta(x,Up,et); U=U/U[0]
        B=beta(kp,b)
        # c0 from eta in [4,6]
        m=(et>4)&(et<6); c0=np.mean(U[m]*np.exp(B*et[m]))
        R=U-c0*np.exp(-B*et)
        dU=np.gradient(U,et); dR=np.gradient(R,et)
        ratio=dR[2:800]/(c0*B*np.exp(-B*et[2:800]))
        print(f"v={v} kp={kp} beta={B:.3f} c0={c0:.4f} R(0)={R[0]:+.4f} min R={R[:800].min():+.4f} max R={R[:800].max():+.4f} tipslope={-dU[2]:.3f} c0*beta={c0*B:.3f} max R'/(c0 b e^-b eta)={ratio.max():.3f} max U'={dU[2:].max():+.2e}")

import numpy as np
from adm import run, U_of_eta
k=1.0
for v in [0.5,0.7,0.9]:
    b=v*v
    for kp in [0.1,0.03,0.01,0.003]:
        r=run(k,kp,b,L=2000.0,n=2**21)
        x,Up,x1,z1=r
        etas=np.linspace(0,40,2001)
        U=U_of_eta(x,Up,etas); U=U/U[0]
        beta0=np.sqrt(kp/(k-b))
        # fitted slope at tip
        sl=-(U[5]-U[0])/(etas[5]-etas[0])
        dev=np.max(np.abs(U-np.exp(-beta0*etas)))
        # margin: min over eta>0 of (1-U)/(1-exp(-beta0*eta))
        m=(1-U[1:])/(1-np.exp(-beta0*etas[1:]))
        print(f"v={v} kp={kp:<6} beta0={beta0:.4f} tip slope={sl:.4f} sup|U-exp(-beta0 eta)|={dev:.4f} dev/kp={dev/kp:.3f} min (1-U)/(1-e^-b0eta)={m.min():.3f}")

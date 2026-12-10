import numpy as np
from adm import run, U_of_eta
k=1.0
for v in [0.5,0.7,0.9]:
    for kp in [10.,100.,1000.]:
        r=run(k,kp,v*v,L=4000.0,n=2**22)
        if r is None: print(v,kp,"none"); continue
        x,Up,x1,z1=r
        et=np.linspace(0,3,601); U=U_of_eta(x,Up,et); U=U/U[0]
        i1=np.argmax(np.abs(U[1:]-0)>-1) 
        print(f"v={v} kp={kp} z1={z1:.2f} U(.05,.1,.25,.5,.75,1,1.5,2)=",np.round(U[[10,20,50,100,150,200,300,400]],4),
              "max|U| on (0.02,3]=%.4f"%np.abs(U[4:]).max(),"min=%.4f"%U.min(), "tipslope*sqrt(b/kp)=%.3f"%((U[1]-U[0])/et[1]*v/np.sqrt(kp)))

import sys, numpy as np
sys.path.insert(0,'/root/work/LatticeFracture/sim')
from visc_explore import run
a0=2**(1/6); eon=1.124/a0-1
print("eps_on",eon, "limit Mach", 2*np.sqrt(1-0.1*(0.001/(eon*a0))**2))
for nu in (0.0,0.05,0.3):
    o=run(k1f=0.25,eps_on=eon,kp_over_k=0.1,r_break=0.001,eps0=0.00836,nu=nu,NF=2000,NB=3000)
    if o is None: print(nu,"no propagation"); continue
    print(nu, "Mach(c1)",2*o['alpha'], o, flush=True)

import sys, numpy as np
sys.path.insert(0,'/root/work/LatticeFracture/sim')
from visc_explore import run
a0=2**(1/6); eon=1.124/a0-1
for e0 in (0.004,0.006,0.012):
    o=run(k1f=0.25,eps_on=eon,kp_over_k=0.1,r_break=0.001,eps0=e0,nu=0.0,NF=2000,NB=3000)
    if o is None: print(e0,"no propagation"); continue
    print(e0, "Mach",2*o['alpha'], "wake",o['far_mean'],o['far_amp'],"ncross",o['ncross'],o['cross'], flush=True)

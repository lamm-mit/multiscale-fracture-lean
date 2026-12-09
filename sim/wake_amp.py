import sys; sys.path.insert(0,'.')
import numpy as np
from md_explore import run
k=28.5732; kpk=0.003
for k1f,eon in ((0.25,8e-4),(0.25,5e-4)):
    for e0 in (1.2e-3,1.6e-3,2.4e-3,4e-3):
        o=run(k1=k1f*k,eps_on=eon,kp_over_k=kpk,eps0=e0)
        if 'alpha' not in o: print(k1f,eon,e0,'no prop'); continue
        al=o['alpha']; d=o['eps_amp']
        corr=(al**2+3)*d**2/((1-al**2)*eon**2)
        print(f"k1/k {k1f} eon {eon} eps0 {o['eps0']:.2e} v/c0 {al:.4f} wake strain/eon {o['eps_e']/eon:.4f} ripple/eon {d/eon:.4f} smax_wake/eon {o['smax_wake']/eon:.4f} corr/limit {corr:.4f}",flush=True)

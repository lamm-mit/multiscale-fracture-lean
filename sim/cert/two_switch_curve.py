import numpy as np
from two_switch4 import report
N=20
def consistent(b, lo=-4.0, hi=-0.5):
    # find grid points where e_s - 1 changes sign going from hi downwards (first crossing behind the tip)
    prev=None
    for js in range(int(hi*N), int(lo*N)-1, -1):
        d=report(b, js/N, N=N, mu=0.15)
        if prev is not None and (prev['e_s']-1)*(d['e_s']-1) <= 0:
            t=(1-prev['e_s'])/(d['e_s']-prev['e_s'])
            return {k: prev[k]+t*(d[k]-prev[k]) for k in d}
        prev=d
    return None
print(' Mach   w/c0   eta_s    r/d_on   wake/d_on  max_ahead  min_behind')
for mach in (1.2,1.4,1.6,1.7,1.75,1.79,1.83,1.867,1.9,1.92,1.95,1.98):
    w=mach/2; s=consistent(w*w)
    if s is None: print(f'{mach:5.3f} no crossing'); continue
    print(f"{mach:5.3f} {w:6.4f} {s['etas']:7.3f} {s['r']:8.4f} {s['wake']:8.4f} {s['max_ahead']:9.4f} {s['min_behind']:9.4f}")

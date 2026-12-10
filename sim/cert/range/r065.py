import numpy as np, scipy.optimize as so
import fp, range_study as rs
rs.setup(5/3, lo=-90, hi=150)
def sol(w, guess=-1.86):
    f = lambda e: fp.solve(e, w=w)['e_switch']-1
    r = so.brentq(f, guess-0.2, guess+0.2, xtol=1e-13)
    s = fp.solve(r, w=w)
    # U(0) = u_0(0) = x[P(0,0)]
    return r, -s['x'][fp.P(0,0)], s['tau']
for w in (0.9330, 0.9335, 0.9340, 0.9345, 0.9350):
    print(w, sol(w))
g = lambda w: sol(w)[1]-0.65
ws = so.brentq(g, 0.9335, 0.9350, xtol=1e-12); print('w for r=0.65', repr(ws), sol(ws), 'Mach', 2*ws)
h=1e-5; print('dr/dw', (sol(ws+h)[1]-sol(ws-h)[1])/2/h, 'detas/dw', (sol(ws+h)[0]-sol(ws-h)[0])/2/h, 'dtau/dw', (sol(ws+h)[2]-sol(ws-h)[2])/2/h)

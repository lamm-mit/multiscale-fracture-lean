import numpy as np, scipy.optimize as so, fp, range_study as rs
w=0.934; rs.setup(5/3)
def sol(k1, guess):
    fp.K1=k1
    f=lambda e: fp.solve(e,w=w)['e_switch']-1
    for d in (0.05,0.1,0.2,0.4):
        if f(guess-d)*f(guess+d)<0: break
    r=so.brentq(f,guess-d,guess+d,xtol=1e-11)
    s=fp.solve(r,w=w,nsub=40)
    return r, s['eta'], s['U']
g=np.linspace(-3,6,901)
base=None
for k1,gu in ((0.25,-1.87),(0.22,-1.87),(0.28,-1.87),(0.15,-1.9)):
    try:
        r,eta,U=sol(k1,gu); P=np.interp(g,eta,U); P=P/np.interp(0.0,eta,U)
        print('k1 %.2f etas %.4f U(0) %.5f wake strain %.4f'%(k1,r,np.interp(0.0,eta,U),np.interp(-20,eta,U)-np.interp(-21,eta,U)))
        if base is None: base=P
        else:
            for lo in (-1.4,-1.0,-0.5,0.0,1.0):
                m=g>=lo; print('   max |U/U(0) - base| on eta>=%.1f : %.2e'%(lo,abs(P-base)[m].max()))
    except Exception as ex: print('fail',k1,ex)

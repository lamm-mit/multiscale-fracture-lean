# complex zeros of hC = 2k(1-cos xi) - b xi^2 in the lower half plane, and line constants for deeper lines
import numpy as np
from scipy.optimize import fsolve
k=1.0
for w in [0.9,0.934,0.95,0.99]:
    b=w*w
    f=lambda z: 2*k*(1-np.cos(z))-b*z*z
    roots=set()
    for xr in np.linspace(0,25,51):
        for yi in np.linspace(-0.3,-8,24):
            def F(v):
                z=f(v[0]+1j*v[1]); return [z.real,z.imag]
            s,info,ier,msg=fsolve(F,[xr,yi],full_output=True)
            if ier==1 and s[1]<-0.05 and abs(f(s[0]+1j*s[1]))<1e-9:
                roots.add((round(abs(s[0]),4),round(s[1],4)))
    rs=sorted(roots,key=lambda t:-t[1])[:5]
    print('w',w,'lower roots (|Re|,Im):',rs)
    x=np.linspace(-400,400,800001)
    for y in [3.0,3.5,4.0,4.5]:
        xi=x-1j*y; I1=np.trapezoid(1/abs(f(xi)),x)/(2*np.pi)
        # box source on window of length 1 ending at distance 0: response bound per unit sup: I1 * (1-e^{-y})/y
        print('   y %.1f  (1/2pi) int 1/|hC| = %.4f   box coefficient %.4f   min|hC| %.3f'%(y,I1,I1*(1-np.exp(-y))/y,abs(f(xi)).min()))

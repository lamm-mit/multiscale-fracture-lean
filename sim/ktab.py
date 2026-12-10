"""Reduced kernel Ktilde over the speed range at kp = 0.1: sup |log|, L1, L2, derivative norms, roots."""
import numpy as np, hres
print(' w     Mach   b      a=xi1^2 c=ze1^2 beta^2  min logK    max logK   L1      L2      sup|l\'|  L1(l\')  L2(l\')   argmax')
for w in np.linspace(0.80,0.97,18):
    b,L,dL,xi,ze,al,Kt=hres.setup(w)
    t,v=hres.logKt_grid(Kt,xi,ze,T=600.0,n=1200001)
    dv=np.gradient(v,t)
    # mask near removable singularities
    m=(abs(abs(t)-xi)>2e-3)&(abs(abs(t)-ze)>2e-3)&(abs(t)>2e-3)
    i=np.argmax(abs(v))
    print('%.3f %.3f %.4f %.4f %.4f %.4f %+.2e %+.2e %.4f %.4f %.2e %.4f %.4f %.2f'%(w,w/0.5,b,xi*xi,ze*ze,al*al,v.min(),v.max(),np.trapezoid(abs(v),t),np.sqrt(np.trapezoid(v*v,t)),abs(dv[m]).max(),np.trapezoid(abs(dv[m]),t[m]),np.sqrt(np.trapezoid(dv[m]**2,t[m])),t[i]))

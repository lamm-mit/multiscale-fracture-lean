import numpy as np
from scipy.optimize import brentq
k=1.0; kp=0.1
for w in [0.9745,0.975,0.9755,0.934,0.90]:
    b=w*w
    S=lambda x: 2*k*(1-np.cos(x))-b*x*x
    xi=brentq(S,0.3,3); ze=brentq(lambda x:S(x)+kp,0.3,3)
    be=brentq(lambda y:2*k*(np.cosh(y)-1)+b*y*y*0-(-b*y*y)*0 - (b*y*y - 0) - kp if False else 2*k*(1-np.cosh(y))+b*y*y+kp,0.01,3)
    x=np.linspace(1e-4,400,4000001)
    x=x[(abs(x-xi)>1e-3)&(abs(x-ze)>1e-3)]
    E=(S(x)+kp)/S(x)*x*x*(x*x-xi*xi)/((x*x-ze*ze)*(x*x+be*be))
    l=np.log(E)
    dx=x[1]-x[0]
    dl=np.gradient(l,x)
    print(w,'xi',xi,'zeta',ze,'beta',be,'max|l|',abs(l).max(),'at',x[abs(l).argmax()],'int|l| (both sides)',2*np.sum(abs(l))*dx,'int l\'^2',2*np.sum(dl[np.isfinite(dl)&(abs(dl)<10)]**2)*dx, 'l(0)',l[0], 'l(10),l(30)',l[np.searchsorted(x,10)],l[np.searchsorted(x,30)])

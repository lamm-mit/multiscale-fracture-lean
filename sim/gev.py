# evanescent response of the stiff chain right of a source: free(eta) = (1/2pi) int_{Im=-y} F e^{-i xi eta}/hC
import numpy as np
k=1.0
for w in (0.934,0.95,0.975):
    b=w*w
    y=1.5
    x=np.arange(-4000,4000,0.002); xi=x-1j*y
    hC=2*k*(1-np.cos(xi))-b*xi**2
    out=[]
    for name,F in (('box[-1,0]',(1-np.exp(-1j*xi))/(1j*xi)), ('ramp(1+t)',None), ('ramp(-t)',None),('delta@0',np.ones_like(xi)), ('halfline(-inf,-1]', np.exp(-1j*xi)/(1j*xi))):
        if name=='ramp(1+t)':  # f(t)=1+t on [-1,0]
            F=(1/(1j*xi)) - (1-np.exp(-1j*xi))/(1j*xi)**2
        if name=='ramp(-t)':
            F=(1-np.exp(-1j*xi))/(1j*xi) - ((1/(1j*xi)) - (1-np.exp(-1j*xi))/(1j*xi)**2)
        res=[]
        for eta in (0.0,0.25,0.5,1.0):
            v=np.trapezoid(F*np.exp(-1j*xi*eta)/hC,x)/(2*np.pi)
            dv=np.trapezoid(-1j*xi*F*np.exp(-1j*xi*eta)/hC,x)/(2*np.pi)
            res.append('%+.2e/%+.2e'%(v.real,dv.real))
        print('w',w,name,'value/deriv at eta=0,.25,.5,1:',' '.join(res))

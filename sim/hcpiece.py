# piecewise majorant of 1/|hC(x - i y)|, uniform in 0.81<=b<=0.98: constants on [0,X1],[X1,X2], tail B x^2 beyond X2
import numpy as np
x=np.linspace(0,400,400001)
for y in [3.0,3.5,4.0]:
    m=np.full_like(x,1e9)
    for b in np.linspace(0.81,0.98,35):
        xi=x-1j*y; m=np.minimum(m,abs(2*(1-np.cos(xi))-b*xi*xi))
    ratio=m/np.maximum(x,1e-9)**2
    # suffix min of ratio
    suf=np.minimum.accumulate(ratio[::-1])[::-1]
    pre=np.minimum.accumulate(m)
    best=None
    for X2 in np.arange(4,30,0.5):
        i2=int(X2*1000)
        tail=2/(suf[i2]*X2)
        # one constant
        c1=2*X2/pre[i2]+tail
        if best is None or c1<best[0]: best=(c1,'1pc',X2,pre[i2],suf[i2])
        for X1 in np.arange(1,X2,0.5):
            i1=int(X1*1000)
            c2=2*X1/pre[i1]+2*(X2-X1)/m[i1:i2+1].min()+tail
            if c2<best[0]: best=(c2,'2pc X1=%.1f m1=%.2f m2=%.2f'%(X1,pre[i1],m[i1:i2+1].min()),X2,pre[i2],suf[i2])
    c=best[0]/(2*np.pi)
    print('y',y,'I1 <=',round(c,4),'box coeff',round(c*(1-np.exp(-y))/y,4),best[1:],' true env',round(np.trapezoid(1/m,x)/np.pi,4))

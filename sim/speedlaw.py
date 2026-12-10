import numpy as np, scipy.optimize as so
def law(w,k1=0.25,kp=0.1):
    b=w*w
    xi=so.brentq(lambda x: -b*x*x+2*(1-np.cos(x)),1e-3,3.1)
    ze=so.brentq(lambda x: -b*x*x+2*(1-np.cos(x))+kp,1e-3,3.1)
    rho=(ze/xi)**2
    # [(1-k1)-(b-k1)X]^2 = rho(1-b)[(1-k1)-(b-k1)X^2]
    c=1-k1; q=b-k1; g=rho*(1-b)
    A=q*q+g*q; B=-2*c*q; C=c*c-g*c
    X=np.roots([A,B,C]); out=[]
    for x in X:
        r2=(c-q*x*x)/kp
        if r2>0 and x.imag==0: out.append((x.real,np.sqrt(r2),(c-q*x.real)/(1-b)))
    return xi,ze,out
data={0.814:(1.49236,1.1305),0.854:(1.25545,1.1117),0.894:(0.97871,1.0914),0.904:(0.90197,1.0857),0.934:(0.65106,1.0663),0.954:(0.46598,1.0504),0.964:(0.36847,1.0412)}
for w,(r,ew) in data.items():
    xi,ze,out=law(w)
    print('w %.3f Mach %.3f  solver r %.5f wake %.4f | law:'%(w,2*w,r,ew),['wake %.5f r %.5f eps_s %.5f'%o for o in out])

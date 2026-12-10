import numpy as np
def G(x):
    x=np.asarray(x,dtype=float); out=np.empty_like(x)
    p=x>1e-9; n=x<-1e-9; z=~(p|n)
    out[p]=2*(1-np.cos(np.sqrt(x[p])))/x[p]; out[n]=2*(1-np.cosh(np.sqrt(-x[n])))/x[n]; out[z]=1-x[z]/12
    return out
x=np.linspace(-0.25,49,49251); h=x[1]-x[0]
g=G(x)
res=[]
for a in [0.1,0.5,1,2,4,6,8,10,12,13,14,14.37]:
    b=G(np.array([a]))[0]
    with np.errstate(divide='ignore',invalid='ignore'):
        Psi=(x-a)/(b-g)
    i=np.argmin(abs(x-a)); 
    for j in range(i-3,i+4): Psi[j]=np.nan
    # fill by interpolation
    m=np.isnan(Psi); Psi[m]=np.interp(x[m],x[~m],Psi[~m])
    P1=np.gradient(Psi,h); P2=np.gradient(P1,h); P3=np.gradient(P2,h)
    def sup(arr,lo,hi):
        mm=(x>=lo)&(x<=hi); return np.nanmax(np.abs(arr[mm][5:-5]))
    print("a %5.2f b %.3f | Psi''/2 sup: [<=16] %.4f [<=20.25] %.4f [<=30] %.4f [<=36] %.4f [<=49] %.4f | Psi'''/6: %.5f %.5f %.5f %.5f %.5f | Psi' sup<=49 %.3f Phi0min(20) %.4f"%(a,b,*[sup(P2,-0.25,u)/2 for u in (16,20.25,30,36,49)],*[sup(P3,-0.25,u)/6 for u in (16,20.25,30,36,49)],sup(P1,-.25,49),1/np.nanmax(Psi[(x<=20.25)])))

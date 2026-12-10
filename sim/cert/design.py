import numpy as np
from modes import beta
k=1.0
def brent(f,a,b):
    fa=f(a)
    for _ in range(200):
        m=.5*(a+b); fm=f(m)
        if fa*fm<=0: b=m
        else: a=m; fa=fm
    return .5*(a+b)
def ell(kp,b,L=800.,n=2**20):
    h=lambda x: 2*k*(1-np.cos(x))-b*x*x
    xs=np.linspace(1e-3,12,1200001); hv=h(xs); i=np.where(hv[:-1]*hv[1:]<0)[0][0]; gv=hv+kp; j=np.where(gv[:-1]*gv[1:]<0)[0][0]
    x1=brent(h,xs[i],xs[i+1]); z1=brent(lambda x:h(x)+kp,xs[j],xs[j+1]); B=beta(kp,b)
    t=(np.arange(n)-n//2)*(2*L/n)+L/n
    with np.errstate(all='ignore'):
        E=(h(t)+kp)/h(t)*t*t*(t*t-x1*x1)/((t*t-z1*z1)*(t*t+B*B))
    bad=~np.isfinite(E)|(E<=0)|(np.abs(np.abs(t)-x1)<3e-3)|(np.abs(np.abs(t)-z1)<3e-3)|(np.abs(t)<3e-3)
    E[bad]=np.interp(t[bad],t[~bad],E[~bad])
    return t,np.log(E),x1,z1,B
print("v kp | beta | sup|l| l(0) | gamma=(c-a-b2-kp/b) | lam0=(1/2pi)int l | sup|Im l+| | sup|x Im l+| | need<= beta")
for v in [0.5,0.6,0.75,0.9,0.98]:
    b=v*v
    for kp in [0.25,1.0]:
        t,l,x1,z1,B=ell(kp,b)
        dt=t[1]-t[0]; n=len(t)
        Fh=np.fft.fft(np.fft.ifftshift(l)); w=np.zeros(n); w[0]=.5; w[1:n//2]=1; w[n//2]=.5
        lp=np.fft.fftshift(np.fft.ifft(Fh*w))
        im=lp.imag; m=np.abs(t)<200
        print(f"{v} {kp} | {B:.3f} | {np.abs(l).max():.4f} {l[n//2]:+.4f} | {z1**2-x1**2-B*B-kp/b:+.4f} | {l.sum()*dt/(2*np.pi):+.4f} | {np.abs(im[m]).max():.4f} | {np.abs(t[m]*im[m]).max():.4f} | {B:.3f}",flush=True)

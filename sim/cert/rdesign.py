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
def setup(kp,b,L=800.,n=2**21):
    h=lambda x: 2*k*(1-np.cos(x))-b*x*x
    xs=np.linspace(1e-3,12,1200001); hv=h(xs); i=np.where(hv[:-1]*hv[1:]<0)[0][0]; gv=hv+kp; j=np.where(gv[:-1]*gv[1:]<0)[0][0]
    x1=brent(h,xs[i],xs[i+1]); z1=brent(lambda x:h(x)+kp,xs[j],xs[j+1]); B=beta(kp,b)
    t=(np.arange(n)-n//2)*(2*L/n)+L/n
    with np.errstate(all='ignore'):
        E=(h(t)+kp)/h(t)*t*t*(t*t-x1*x1)/((t*t-z1*z1)*(t*t+B*B))
    bad=~np.isfinite(E)|(E<=0)|(np.abs(np.abs(t)-x1)<3e-3)|(np.abs(np.abs(t)-z1)<3e-3)|(np.abs(t)<3e-3)
    E[bad]=np.interp(t[bad],t[~bad],E[~bad])
    l=np.log(E)
    Fh=np.fft.fft(np.fft.ifftshift(l)); w=np.zeros(n); w[0]=.5; w[1:n//2]=1; w[n//2]=.5
    lpA=np.fft.fftshift(np.fft.ifft(Fh*w))
    return t,l,lpA,x1,z1,B,h
def analyse(kp,b,conj=False,verbose=False):
    t,l,lp,x1,z1,B,h=setup(kp,b)
    if conj: lp=np.conj(lp)
    dt=t[1]-t[0]; n=len(t)
    lp0=np.interp(0.0,t,lp.real)
    Up=1j*B*np.exp(lp0-lp)/(t+1j*B)
    # causality check: inverse transform at eta=-1 should vanish, at +1 not
    chk=[abs((Up*np.exp(-1j*t*e)).sum()*dt/(2*np.pi)) for e in (-1.0,1.0)]
    H=h(t)/(t*t*(x1*x1-t*t))
    bad=(np.abs(np.abs(t)-x1)<3e-3)|(np.abs(t)<3e-3)
    H[bad]=np.interp(t[bad],t[~bad],H[~bad])
    M=kp*(np.exp(-1j*t)-1)*Up/(t*H)
    Mat=lambda p: np.interp(p,t,M.real)+1j*np.interp(p,t,M.imag)
    S=M/(t*(x1*x1-t*t))
    c0=1/x1**2; c1=-1/(2*x1**2)
    R=S-c0*Mat(0.0)*(1j*B/(t+1j*B))/t-c1*Mat(x1)*(1j/(t-x1+1j))/(t-x1)-c1*Mat(-x1)*(1j/(t+x1+1j))/(t+x1)
    bad2=(np.abs(np.abs(t)-x1)<1e-2)|(np.abs(t)<1e-2)
    Rm=R.copy(); Rm[bad2]=np.interp(t[bad2],t[~bad2],R[~bad2].real)+1j*np.interp(t[bad2],t[~bad2],R[~bad2].imag)
    eps=kp/(k-b)
    I=np.abs(Rm).sum()*dt/(2*np.pi)
    wave=abs(c1*Mat(x1))+abs(c1*Mat(-x1))
    z=lambda a,bb: np.abs(Rm[(np.abs(t)>=a)&(np.abs(t)<bb)]).sum()*dt/(2*np.pi)/eps
    return dict(beta=B,x1=x1,chk=chk,eps0=abs(c0*Mat(0.0))/eps,wave=wave/eps,I=I/eps,
                zones=(z(0,0.5),z(0.5,x1-0.5),z(x1-0.5,x1+0.5),z(x1+0.5,20),z(20,1e9)),Hmin=H[np.abs(t)<20].min())
if __name__=="__main__":
    o=analyse(0.001,0.36); print("causality check (eta=-1, +1):",o['chk'])
    o2=analyse(0.001,0.36,conj=True); print("conj choice:",o2['chk'])
    cj = o['chk'][0] > o2['chk'][0]
    print("v kp | beta xi1 | |c0 M(0)|/eps | wave/eps | (1/2pi)|R|_1/eps | zones [0,.5) [.5,x1-.5) x1+-.5 (x1+.5,20) >20 | Hmin")
    for v in [0.5,0.6,0.75,0.9,0.97]:
        for kp in [0.001,0.01,0.1]:
            o=analyse(kp,v*v,conj=cj)
            print(f"{v} {kp} | {o['beta']:.4f} {o['x1']:.3f} | {o['eps0']:.4f} | {o['wave']:.4f} | {o['I']:.4f} | "+" ".join(f"{z:.4f}" for z in o['zones'])+f" | {o['Hmin']:.4f}",flush=True)

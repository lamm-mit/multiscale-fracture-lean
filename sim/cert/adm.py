import numpy as np, sys
def brentq(f,a,b):
    fa=f(a)
    for _ in range(200):
        m=0.5*(a+b); fm=f(m)
        if fa*fm<=0: b=m
        else: a=m; fa=fm
    return 0.5*(a+b)
def run(k,kp,b,L=4000.0,n=2**21,verbose=False):
    h=lambda x: 2*k*(1-np.cos(x))-b*x*x
    g=lambda x: kp+h(x)
    # roots
    xs=np.linspace(1e-3,60,600001)
    hv=h(xs); i=np.where(hv[:-1]*hv[1:]<0)[0]
    gv=g(xs); j=np.where(gv[:-1]*gv[1:]<0)[0]
    if len(i)!=1 or len(j)!=1: return None
    x1=brentq(h,xs[i[0]],xs[i[0]+1]); z1=brentq(g,xs[j[0]],xs[j[0]+1])
    x=(np.arange(n)-n//2)*(2*L/n)+ (L/n)   # avoid 0 exactly
    # M = g/h * x^2 (x^2-x1^2)/((x^2-z1^2)(x^2+1)), handle removable pts numerically
    with np.errstate(all='ignore'):
        M=g(x)/h(x)*x*x*(x*x-x1*x1)/((x*x-z1*z1)*(x*x+1))
    bad=~np.isfinite(M)|(M<=0)
    if bad.any():
        M[bad]=np.interp(x[bad],x[~bad],M[~bad])
    f=np.log(M)
    # Lambda_plus on real axis = f/2 + (i/2) Hilb, with Lambda_+ = int_0^inf lam(s) e^{i x s} ds
    F=np.fft.fft(np.fft.ifftshift(f))   # sum f(x) e^{-i x s}
    # lam(s) = (1/2pi) int f e^{-ixs} dx ; Lambda_+(x) = int_{s>0} lam(s) e^{ixs} ds => keep positive s (freq index positive), half weight at 0
    w=np.zeros(n); w[0]=0.5; w[1:n//2]=1.0; w[n//2]=0.5
    Lp=np.fft.fftshift(np.fft.ifft(F*w))
    # shift-correction for half-sample offset ignored (use fft on offset grid: phases)
    Mp=np.exp(Lp)
    Mp0=np.interp(0.0,x,Mp.real)+1j*np.interp(0.0,x,Mp.imag)
    Up=1j*Mp0/((x+1j)*Mp)
    return x,Up,x1,z1
def U_of_eta(x,Up,etas):
    dx=x[1]-x[0]
    re=Up.real
    return np.array([np.sum(re*np.cos(x*e))*dx/np.pi for e in etas])
if __name__=="__main__":
    k=1.0
    for kp in [0.01,0.1,1.0,10.0]:
        for v in [0.5,0.6,0.7,0.8,0.9,0.99]:
            b=v*v
            r=run(k,kp,b)
            if r is None: print(kp,v,"roots?"); continue
            x,Up,x1,z1=r
            etas=np.linspace(0,30,3001)
            U=U_of_eta(x,Up,etas)
            m=np.abs(x)<200
            print(f"kp={kp} v={v} xi1={x1:.4f} zeta1={z1:.4f} U0={U[0]:.5f} max|U|/|U0| (eta>0.01)={np.max(np.abs(U[1:]))/abs(U[0]):.5f} minU/U0={np.min(U/U[0]):.4f} ReUp range=[{Up.real[m].min():.4e},{Up.real[m].max():.4e}]")

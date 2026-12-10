import numpy as np
def root(f,a,b):
    fa=f(a)
    for _ in range(200):
        c=(a+b)/2; fc=f(c)
        if (fc>0)==(fa>0): a,fa=c,fc
        else: b=c
    return (a+b)/2
k=1.0
t=np.concatenate([np.linspace(1e-3,20,400001),np.linspace(20,400,400001)])
print("normalised margin N = Phi (1+t) / ((t-xi)(t-zeta) kp t), min over t>0 (excluding 5e-3 neighbourhoods of the roots)")
kps=[1e-3,1e-2,0.1,0.3,0.6,1.0]
print("  b    "+" ".join(f"{x:>9}" for x in kps))
for b in [0.5,0.55,0.6,0.7,0.8,0.9,0.95,0.99,0.999]:
    row=[]
    for kp in kps:
        h=lambda x:2*k*(1-np.cos(x))-b*x*x
        g=lambda x:kp+h(x)
        hp=lambda x:2*k*np.sin(x)-2*b*x
        xs=np.linspace(1e-4,2*np.pi,400001); hs=h(xs); i=np.argmax(hs<0); x1=root(h,xs[i-1],xs[i])
        xs2=np.linspace(1e-4,40,4000001); gs=g(xs2); j=np.argmax(gs<0); z1=root(g,xs2[j-1],xs2[j])
        m=(np.abs(t-x1)>5e-3)&(np.abs(t-z1)>5e-3)
        tt=t[m]
        P=-h(tt)/(tt*tt-x1*x1); Q=-g(tt)/(tt*tt-z1*z1)
        Phi=2*tt*(z1*z1-x1*x1)*P*Q+kp*hp(tt)
        Nn=Phi*(1+tt)/((tt-x1)*(tt-z1)*kp*tt)
        row.append(f"{Nn.min():9.4f}")
    print(f"{b:6.3f} "+" ".join(row))

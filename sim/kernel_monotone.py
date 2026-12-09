import numpy as np
def root(f,a,b):
    fa=f(a)
    for _ in range(200):
        c=(a+b)/2; fc=f(c)
        if (fc>0)==(fa>0): a,fa=c,fc
        else: b=c
    return (a+b)/2
k=1.0
t=np.linspace(1e-3,60,600001)
print("rows b/k (=v^2/c^2), cols kp/k ; D = K/t^2 decreasing, I = K increasing")
kps=[0.001,0.01,0.1,0.3,1,3,10,100]
print("      "+" ".join(f"{x:>6}" for x in kps))
for b in [0.25,0.3,0.4,0.5,0.6,0.64,0.7,0.8,0.9,0.95,0.99]:
    row=[]
    for kp in kps:
        h=lambda x:2*k*(1-np.cos(x))-b*x*x
        g=lambda x:kp+h(x)
        x1=root(h,1e-6+ (0.5 if b<0.999 else 0),2*np.pi) if True else 0
        # first positive root of h: h>0 small x, find sign change
        xs=np.linspace(1e-4,2*np.pi,200001); hs=h(xs); i=np.argmax(hs<0); x1=root(h,xs[i-1],xs[i])
        gs=g(xs2:=np.linspace(1e-4,40,2000001)); j=np.argmax(gs<0); z1=root(g,xs2[j-1],xs2[j])
        K=g(t)*t*t*(t*t-x1*x1)/(h(t)*(t*t-z1*z1))
        m=(np.abs(t-x1)>2e-3)&(np.abs(t-z1)>2e-3)
        Kt=K[m]; tt=t[m]
        R=Kt/tt**2
        D=np.all(np.diff(R)<=1e-9*np.abs(R[:-1])); I=np.all(np.diff(Kt)>=-1e-9*np.abs(Kt[:-1]))
        row.append(("D" if D else "-")+("I" if I else "-"))
    print(f"{b:5.2f} "+" ".join(f"{x:>6}" for x in row))

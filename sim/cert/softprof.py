import numpy as np
exec(open('/root/work/num/softnorms.py').read().split("for kap in")[0])
def prof(b,kap):
    k=1.0;kp=kap
    I=lambda s: b*s-F(np.array([s]))[0]
    ss=np.linspace(1e-6,4*np.pi**2,200001); v=b*ss-F(ss)
    i=np.where(v[:-1]*v[1:]<0)[0][0]; a=bis(I,ss[i],ss[i+1])
    v2=v-kp; i=np.where(v2[:-1]*v2[1:]<0)[0][0]; c=bis(lambda s:I(s)-kp,ss[i],ss[i+1])
    be2=bis(lambda q:I(-q)-kp,1e-12,50.0)
    t=np.linspace(1e-3,60,600001); s=t*t
    E=dd2(F,s,c,-be2)/dd2(F,s,0.0,a); l=np.log(E); l1=np.gradient(l,t[1]-t[0])
    return t,np.abs(l)/kap,np.abs(l1)/kap,(c-a-be2)/kap,be2/kap
kap=3e-3
bs=[0.25,0.27,0.3,0.35,0.4,0.5,0.6,0.7,0.8,0.9,0.95,0.99]
L=[];L1=[]
for b in bs:
    t,l,l1,D,be=prof(b,kap); L.append(l);L1.append(l1); print("b",b,"kpD/kap %.3f be2/kap %.3f"%(D,be))
L=np.max(L,axis=0);L1=np.max(L1,axis=0)
for tt in [0.5,1,2,3,3.5,4,4.5,5,5.5,6,6.5,7,8,9,10,12,15,20,30,50]:
    i=np.argmin(abs(t-tt)); print("t %5.1f  sup|l| %.4f  t^2|l| %.3f  sup|l'| %.4f  t^3|l'| %.3f"%(tt,L[i],tt*tt*L[i],L1[i],tt**3*L1[i]))

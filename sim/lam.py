import numpy as np, scipy.optimize as so, fp, range_study as rs
w=0.934; k1=0.25; rs.setup(5/3); fp.K1=k1
r=so.brentq(lambda e: fp.solve(e,w=w)['e_switch']-1,-1.9,-1.84,xtol=1e-12)
s=fp.solve(r,w=w,nsub=200); eta,U=s['eta'],s['U']
h=0.005; g=np.arange(-40,3+h/2,h); Ug=np.interp(g,eta,U); N=int(round(1/h))
e=np.interp(g+1,eta,U)-Ug
F=lambda e: np.where(e<=1,e,k1*e+(1-k1))
lam=np.maximum(1-abs(np.arange(-N,N+1)*h),0)*h
conv=lambda f: np.convolve(f,lam,mode='same')
a=w*w*e-conv(F(e))
m=(g>-30)&(g<-1.02)
print('etas',r,'a: mean %.6f spread %.2e ; predicted %.6f'%(a[m].mean(),a[m].max()-a[m].min(),(w*w-k1)*1.0663-(1-k1)))
a0=a[m].mean()
# wake iteration: unknown e on g<etas, data e on g>=etas, start from e=1
soft=g<r; x=e.copy(); x[soft]=1.0
for it in range(60):
    xn=(conv(np.where(soft,k1*x+(1-k1),F(e)))+a0)/(w*w)   # soft region assumed soft
    d=abs(xn[soft&(g>-30)]-x[soft&(g>-30)]).max(); x[soft]=xn[soft]
    if it<6 or it%10==0: print(it,'change %.2e  err vs true %.2e'%(d,abs(x-e)[soft&(g>-30)].max()))
print('true strain monotone on grid:',np.all(np.diff(e[(g>-30)])<1e-9),' min e-1 in wake region %.4f'%(e[soft&(g>-30)]-1).min())

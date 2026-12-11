import numpy as np
xi,rho,chi,beta,H0=0.7775,0.757,0.7065,0.911,0.45
E=1.0; p=2.025
def Hb(e): return H0-e-(rho/(2*np.sin(xi/2)))*(np.sin(chi-xi*e)-np.sin(chi))
def Htrue(e): return np.where(e<=0,Hb(np.minimum(e,0)),H0*np.exp(-beta*np.maximum(e,0)))
def Hup(e): return np.where(e<=0,Hb(np.minimum(e,0)),H0)
def Hlo(e):
    lo=np.maximum(-H0,(E*np.exp(-0.079)*beta*np.exp(-beta*np.maximum(e,0))-E*np.exp(0.079)*(0.3108+0.0853*beta))/p)
    return np.where(e<=0,Hb(np.minimum(e,0)),lo)
def integ(f,a,b,n=400):
    x=np.linspace(a,b,n+1); y=f(x); return (b-a)*(y.sum()-0.5*(y[0]+y[-1]))/n
def ew(t): return 1-rho*np.cos(chi-xi*(t+0.5))
for psi in [2.38,2.45,2.55,2.65,2.75]:
    a=(chi-psi)/xi-0.5
    for r in [0.52,0.6,0.68]:
        res=[]
        for s in np.linspace(max(a+1,-1),a+2,7):
            out=[]
            for hL,HU,HL in [(None,Htrue,Htrue),(-0.3,Hup,Hlo),(-0.1,Hup,Hlo)]:
                # bonds t in [s-1,s]: window part t<a+1, wave part
                def e(t):
                    w=r*ew(t) if HU is Htrue else r*ew(t)-0.01
                    if hL is None: return np.where(t<a+1,1+(r*ew(a+1)-1)*(t-a),w)   # model: linear window
                    return np.where(t<a+1,1+hL,w)
                I1=integ(e,s-1,s)
                rhs=r*integ(HU,s,s+1)-r*integ(HL,s+1,s+2)+0.1*r*integ(HU,0,s+1)
                out.append(round(I1-rhs,3))
            res.append(out)
        print(psi,round(a,3),r,res)

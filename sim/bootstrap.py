"""A-priori bound system for (r, wake g, window h) at a trial switch position a; delta = sup|D| right of the window (parameter).
Relations: L3' (r from g), window oscillator (h from r, g), wake tent formula (g from r, h).  True H numerical."""
import numpy as np, sys
sys.path.insert(0,'/root/work/num')
import fp
fp.K1=0.25; kp=0.1; k1=0.25; d=1.0; k=1.0
w=float(sys.argv[1]); b=w*w; om=np.sqrt(k/b); L=3.0
s0=fp.solve(-28.0,w=w,nsub=80); eta=s0['eta']; Hh=s0['U']
Hf=lambda x: np.interp(x,eta,Hh); H0=Hf(0.0)
eH=lambda t: -(Hf(t+1)-Hf(t))/H0            # strain of H per unit tip stretch
mu=np.trapezoid(Hh[eta>=0],eta[eta>=0])/H0   # -m/r for the pure multiple: m = -r*mu ... sign fixed below
N=801; x=np.linspace(0,1,N)
def vsol(p):
    return np.array([np.trapezoid(np.sin(om*(xx-x[:i+1]))/om*p(x[:i+1]),x[:i+1]) if i>0 else 0.0 for i,xx in enumerate(x)])
v0=vsol(lambda y:(1-y/L)**2); v1=vsol(lambda y:y*(1-y/L)**2)
K=k*v1[-1]*v0+(b-k*v0[-1])*v1; mass=np.trapezoid(K,x)
AMP=17.0
def run(a,delta,verbose=True):
    q=fp.solve(a,w=w,nsub=80); U=lambda t: np.interp(t,q['eta'],q['U'])
    rt=-U(0); gt=U(a+x)-U(a-1+x)-d; ht=U(a+1+x)-U(a+x)-d
    mt=np.trapezoid(q['U'][q['eta']>=0],q['eta'][q['eta']>=0])
    eb=eH(a-1+x); ew=eH(a+x)
    meanE=np.trapezoid(K*eb,x)/mass
    # h coefficients
    Ah=np.array([ew[i]-om*np.trapezoid(np.sin(om*(x[i:]-x[i]))*eb[i:],x[i:]) for i in range(N)])
    Cw=1-np.cos(om*(1-x))
    rL,rU,GL,GU=0.2,3.0,-1.0,1.0
    for it in range(200):
        # h bounds
        hL=np.minimum(rL*Ah,rU*Ah)-d*np.cos(om*(1-x))+(k1/k)*Cw*GL-4*delta
        hU=np.maximum(rL*Ah,rU*Ah)-d*np.cos(om*(1-x))+(k1/k)*Cw*GU+4*delta
        # const: (k-b) d + kp m, m = mt/rt * r approx => use ratio from pure multiple: m = -mu*r  (check sign with mt)
        cL=(k-b)*d+kp*min(-mu*rL,-mu*rU)-kp*2*delta; cU=(k-b)*d+kp*max(-mu*rL,-mu*rU)+kp*2*delta
        gl=[];gu=[]
        for j in range(0,N,20):
            y=x[j]
            tl=k*np.trapezoid((y-x[:j+1])*hL[:j+1],x[:j+1]) if j>0 else 0.0
            tu=k*np.trapezoid((y-x[:j+1])*hU[:j+1],x[:j+1]) if j>0 else 0.0
            gl.append((cL+k1*(1-y*y/2)*GL+tl)/b); gu.append((cU+k1*(1-y*y/2)*GU+tu)/b)
        GLn=min(gl); GUn=max(gu)
        rLn=(d+(k1/k)*GLn-AMP*delta)/meanE; rUn=(d+(k1/k)*GUn+AMP*delta)/meanE
        if max(abs(GLn-GL),abs(GUn-GU),abs(rLn-rL),abs(rUn-rU))<1e-10: break
        rL,rU,GL,GU=rLn,rUn,GLn,GUn
    if verbose:
        print('a %.3f delta %.4f it %d | r true %.4f in [%.4f, %.4f] | g true [%.3f, %.3f] in [%.3f, %.3f] | phi true %.4f in [%.4f, %.4f] | mu %.4f m/r true %.4f meanE %.4f'%(a,delta,it,rt,rL,rU,gt.min(),gt.max(),GL,GU,ht[0],hL[0],hU[0],mu,mt/rt,meanE))
    return hL[0],hU[0]
for a in [float(z) for z in sys.argv[2:]]:
    for delta in [0.0,0.003,0.006,0.01]:
        run(a,delta)

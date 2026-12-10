# crude-bound amplification of L3' as proved in Lean (window_elim + greenRem_abs_le)
import numpy as np, sys
from scipy.integrate import solve_ivp, quad
k=1.0; kp=0.1
for w in [0.92,0.934,0.95,0.975]:
  b=w*w; om=np.sqrt(k/b)
  for L in [2.0,3.0,4.0,5.0]:
    psi=[lambda y:(1-y/L)**2, lambda y:y*(1-y/L)**2]
    dpsi0=[-2/L,1.0]; psi0=[1.0,0.0]
    M0=[1.0,4*L/27]; M2=[2/L**2,4/L]
    v=[];v1=[]
    xs=np.linspace(0,1,2001)
    sols=[]
    for i in range(2):
        f=lambda x,Y,i=i:[Y[1],psi[i](x)-om**2*Y[0]]
        s=solve_ivp(f,[0,1],[0,0],t_eval=xs,rtol=1e-11,atol=1e-13)
        sols.append(s.y[0]); v.append(s.y[0][-1]); v1.append(s.y[1][-1])
    # Lean normalisation: b v2 + k v = b psi  -> same v
    beta=[k*v[i]-b*psi0[i] for i in range(2)]
    K=beta[1]*sols[0]-beta[0]*sols[1]
    mass=np.trapezoid(K,xs)
    # RHS/k^2 bound per unit delta
    R=[ (L)*(b*M2[i]+(4*k+kp)*M0[i]) for i in range(2)]
    cA=[abs(b*(b*dpsi0[i]-k*v1[i])) for i in range(2)]
    rhs=abs(beta[1])*(cA[0]+b*R[0])+abs(beta[0])*(cA[1]+b*R[1])
    amp=(mass+rhs/k**2)/mass
    print(w,L,"Kmin %.2e mass %.4f beta %.3f %.3f amp per unit delta %.1f"%(K.min(),mass,beta[0],beta[1],amp))

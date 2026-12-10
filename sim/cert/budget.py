import numpy as np
from fractions import Fraction as Fr
def sqint_pow(p,T):   # ∫_0^T (Σ p_i t^i)^2
    return sum(p[i]*p[j]*T**(i+j+1)/(i+j+1) for i in range(len(p)) for j in range(len(p)))
def sqint_tail(c,T,T2=None): # c: dict power->coef for Σ c/t^n ; ∫_T^∞ or ∫_T^{T2}
    tot=0
    for n1,c1 in c.items():
        for n2,c2 in c.items():
            n=n1+n2
            v=c1*c2/((n-1)*T**(n-1))
            if T2: v-=c1*c2/((n-1)*T2**(n-1))
            tot+=v
    return tot
def l1_tail(c,T,T2=None):
    tot=0
    for n,cc in c.items():
        v=cc/((n-1)*T**(n-1))
        if T2: v-=cc/((n-1)*T2**(n-1))
        tot+=v
    return tot
def total(A1,B1,B2,wf,S=None):
    lam0=wf*A1/(2*np.pi); N=wf*np.sqrt(1.01*B1/(4*np.pi)); Q=wf*np.sqrt(1.01*B2/(4*np.pi))
    return lam0+2*np.sqrt(N*Q)+0.002, lam0,N,Q
def thr(tot,theta=0.75): return 0.875*tot**2/theta**2
c0,c1=1.185,0.3824
T1=4.5; T2=39**0.5
# near
A1n=2*T1*c0; B1n=2*sqint_pow([0,c0],T1); B2n=2*sqint_pow([c0,0,c1],T1)
# option 1: common tail
ell={2:7.693,4:249.9,6:1381.8}
tl1={2:54.364,3:157.56,4:3531,5:4285.6,6:32716,8:150340}
def add(a,b):
    r=dict(a)
    for n,c in b.items(): r[n]=r.get(n,0)+c
    return r
m={n-1:c for n,c in ell.items()}
g=add(ell,tl1)
A1=A1n+2*l1_tail(ell,T1); B1=B1n+2*sqint_tail(m,T1); B2=B2n+2*sqint_tail(g,T1)
for wf in [1.0025,1.005]:
    t=total(A1,B1,B2,wf); print("opt1 wf",wf,"A1 %.2f B1 %.1f B2 %.1f tot %.2f (lam0 %.2f N %.2f Q %.2f) k/kp>= %.0f (th .75) %.0f (th .9)"%(A1,B1,B2,*t,thr(t[0]),thr(t[0],0.9)))
# option 2: three zones
ellM={2:7.693}; tl1M={2:46.158,4:3531.1}
ellF={2:7.32,4:249.9,6:1381.8}; tl1F={2:54.364,3:157.56,4:2478.4,5:4285.6,6:32716,8:150340}
A1=A1n+2*(l1_tail(ellM,T1,T2)+l1_tail(ellF,T2))
B1=B1n+2*(sqint_tail({n-1:c for n,c in ellM.items()},T1,T2)+sqint_tail({n-1:c for n,c in ellF.items()},T2))
B2=B2n+2*(sqint_tail(add(ellM,tl1M),T1,T2)+sqint_tail(add(ellF,tl1F),T2))
for wf in [1.0025,1.005]:
    t=total(A1,B1,B2,wf); print("opt2 wf",wf,"A1 %.2f B1 %.1f B2 %.1f tot %.2f (lam0 %.2f N %.2f Q %.2f) k/kp>= %.0f (th .75) %.0f (th .9)"%(A1,B1,B2,*t,thr(t[0]),thr(t[0],0.9)))
print("near parts",A1n,B1n,B2n)
print("--- near-zone improvements (opt2 tails) ---")
for c0,c1 in [(1.185,0.3824),(0.84,0.25),(0.6,0.2),(0.42,0.13),(0.3,0.08),(0.1,0.02)]:
    A1n=2*T1*c0; B1n=2*sqint_pow([0,c0],T1); B2n=2*sqint_pow([c0,0,c1],T1)
    A1=A1n+2*(l1_tail(ellM,T1,T2)+l1_tail(ellF,T2))
    B1=B1n+2*(sqint_tail({n-1:c for n,c in ellM.items()},T1,T2)+sqint_tail({n-1:c for n,c in ellF.items()},T2))
    B2=B2n+2*(sqint_tail(add(ellM,tl1M),T1,T2)+sqint_tail(add(ellF,tl1F),T2))
    t=total(A1,B1,B2,1.006); print("c0 %.3f c1 %.3f: A1 %.2f B1 %.1f B2 %.1f tot %.2f  k/kp>= %.0f (.75) %.0f (.9)"%(c0,c1,A1,B1,B2,t[0],thr(t[0]),thr(t[0],0.9)))
print("tail-only parts: A1 %.2f B1 %.1f B2 %.1f"%(2*(l1_tail(ellM,T1,T2)+l1_tail(ellF,T2)),2*(sqint_tail({n-1:c for n,c in ellM.items()},T1,T2)+sqint_tail({n-1:c for n,c in ellF.items()},T2)),2*(sqint_tail(add(ellM,tl1M),T1,T2)+sqint_tail(add(ellF,tl1F),T2))))

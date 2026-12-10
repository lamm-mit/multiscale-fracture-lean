"""Check of the tip representation WITH SOURCE (Liouville with source), K+ ~ 1:
ahead of the tip  U(eta) = U(0) H(eta) + dU(eta),
dU(eta) = -i [ e^{-al eta} P2(-i al) + sum_z e^{-i z eta} r_z / ((z^2 - ze^2)(z + i al)) ],
r_z = -S^(z) z^2 (z^2 - xi^2) / (L'(z) (z - i al)),  S^(z) = D^(z)(1 - e^{iz}),  z = lower roots of L,
P(x) = sum_z r_z/(x - z),  P2(x) = (P(x) - linear interpolant of P at +-ze)/(x^2 - ze^2).
Test: difference of U/U(0) ahead between two wake stiffnesses k1 (direct solver) vs the formula."""
import numpy as np, fp, range_study as rs, sys
from hres import setup, kp
import junction2 as J
rs.setup(5/3)
def lower_roots(L,dL,n):
    out=[]
    for j in range(1,n+1):
        z=complex(2*np.pi*j+2.2, 3.5+2*np.log(j+1))
        for it in range(200):
            dz=L(z)/dL(z); z=z-dz
            if abs(dz)<1e-14: break
        assert abs(L(z))<1e-8*abs(z)**2 and z.imag>3 and abs(z.real-2*np.pi*j-2.5)<1.5,(j,z)
        out+= [np.conj(z), -z]
    return out
def run(w,gu,k1,nroots=40):
    J.k1=k1; fp.K1=k1
    etas,eta,U=J.direct(w,gu)
    b,L,dL,xi,ze,al,Kt=setup(w)
    U0=np.interp(0.0,eta,U)
    h=1e-3; g=np.arange(-40,etas,h)+h/2*0
    g=np.linspace(-40,etas,int((etas+40)/h)+1)
    e=np.interp(g+1,eta,U)-np.interp(g,eta,U)
    D=(1-k1)*(e-1); Dw=D[:200].mean()
    def Dhat(z):
        f=(D-Dw)*np.exp(1j*z*g)
        return np.trapezoid(f,g)+Dw*np.exp(1j*z*etas)/(1j*z)
    zs=lower_roots(L,dL,nroots)
    rz=[-(Dhat(z)*(1-np.exp(1j*z)))*z**2*(z**2-xi**2)/(dL(z)*(z-1j*al)) for z in zs]
    P=lambda x: sum(r/(x-z) for r,z in zip(rz,zs))
    Pp,Pm=P(ze),P(-ze)
    lin=lambda x: (Pp*(x+ze)-Pm*(x-ze))/(2*ze)
    P2=lambda x: (P(x)-lin(x))/(x**2-ze**2)
    def dU(x):
        return (-1j*(np.exp(-al*x)*P2(-1j*al)+sum(np.exp(-1j*z*x)*r/((z**2-ze**2)*(z+1j*al)) for r,z in zip(rz,zs))))
    x=np.linspace(-0.85,3,78)
    dUp=lambda q: P2(q)/(q+1j*al)
    ups=[np.conj(z) for z in zs]   # upper roots
    assert all(u.imag>0 for u in ups)
    hh=1e-4; d0=(dUp(hh)-dUp(-hh))/(2*hh)
    def dB(t):   # behind the tip, right of all sources
        A=-1j*kp*(sum(np.exp(-1j*z*t)*dUp(z)/dL(z) for z in [xi,-xi]+ups)+(-1j*t*dUp(0)+d0)/(1-b))
        B=1j*sum(np.exp(-1j*z*t)*Dhat(z)*(1-np.exp(1j*z))/dL(z) for z in zs)
        return A+B,A,B
    pred=np.array([dU(t) if t>=0 else dB(t)[0] for t in x])
    parts=[(0,0) if t>=0 else dB(t)[1:] for t in x]
    return etas,U0,np.interp(x,eta,U)/U0,pred/U0,x,max(abs(np.array(rz))),e[-1],parts
w,gu=0.934,-1.87
A=run(w,gu,0.25); B=run(w,gu,0.15)
print('etas',A[0],B[0],'U0',A[1],B[1],'max|r_z|',A[5],B[5],'e(etas)',A[6],B[6])
ds=A[2]-B[2]; dp=A[3]-B[3]
print('max |imag| of prediction',abs(dp.imag).max(),' dU(0) pred',abs(A[3][0]),abs(B[3][0]))
for i in range(0,78,4): print('eta %.1f solver diff %+.3e  formula diff %+.3e   (single dU/U0 %+.3e)'%(A[4][i],ds[i],dp[i].real,A[3][i].real))
